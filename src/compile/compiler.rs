// Licensed to Julian Hyde under one or more contributor license
// agreements.  See the NOTICE file distributed with this work
// for additional information regarding copyright ownership.
// Julian Hyde licenses this file to you under the Apache
// License, Version 2.0 (the "License"); you may not use this
// file except in compliance with the License.  You may obtain a
// copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing,
// software distributed under the License is distributed on an
// "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
// either express or implied.  See the License for the specific
// language governing permissions and limitations under the
// License.

use crate::compile::core;
use crate::compile::core::{
    DatatypeBind, Decl, Expr, Match, ORDINAL_SLOT, Pat, PatField, Step,
    StepEnv, StepKind, TypeBind, ValBind,
};
use crate::compile::folder;
use crate::compile::library::{self, BuiltInExn, BuiltInFunction, name_to_rec};
use crate::compile::postfix::peel_type;
use crate::compile::pretty::Pretty;
use crate::compile::rel_translator::unaliased;
use crate::compile::span::Span;
use crate::compile::type_env::{Binding, Id};
use crate::compile::type_resolver::TypeMap;
use crate::compile::types::{Checks, Label, PrimitiveType, Type};
use crate::compile::var_collector::VarCollector;
use crate::eval::code::{
    self, CmpRef, Code, Effect, ElemSet, EvalEnv, EvalMode, Frame, Impl,
};
use crate::eval::comparator::{self, comparator_for};
use crate::eval::discrete::discrete_for_with;
use crate::eval::frame::FrameDef;
use crate::eval::link_table::LinkTable;
use crate::eval::row_sink::{RowSink, RowSinkFactory};
use crate::eval::session::Session;
use crate::eval::val::Val;
use crate::shell::Kernel;
use crate::shell::config::Config as ShellConfig;
use crate::shell::kernel::{Environment, MorelError};
use crate::shell::prop::Prop;
use crate::syntax::ast::JoinType;
use library::BuiltInDatatype;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use strum::IntoEnumIterator;

/// Compiles a declaration to code that can be evaluated.
///
/// `link_table` is the shell-wide, persistent table of recursive
/// `Code` references. The compiler reserves and fills slots in
/// it; the slots remain valid forever, so functions defined in
/// this statement can resolve their self-references when invoked
/// from later statements. See [`LinkTable`] for the rationale.
/// `consts`, if given, is the session and the shell in which the compiler
/// evaluates an expression made of constants, once, at compile time.
///
/// `query` says whether the user wrote the statement's expression as a
/// query. `scott.depts` prints as `<relation>`, but `from d in
/// scott.depts` prints its rows, though the two may compile to the same
/// code; so the value of a query is made a list, as in morel-java.
pub fn compile_statement<'a>(
    type_map: &'a TypeMap,
    env: &Environment,
    decl: &Decl,
    link_table: &'a mut LinkTable,
    consts: Option<(&'a Session, &'a Kernel)>,
    query: bool,
) -> Box<dyn CompiledStatement> {
    let mut compiler = Compiler::new(type_map, link_table, consts);
    compiler.query = query;
    compiler.compile_statement(env, decl, None, &HashSet::new())
}

mod rel_compiler;

pub(crate) use rel_compiler::compilable;

struct Compiler<'a> {
    type_map: &'a TypeMap,
    /// The shell-wide link table. Recursive function bodies
    /// reserve a slot in this table while compiling their
    /// pattern, then fill it once the body is compiled. Slots
    /// are absolute indices into this table — they remain valid
    /// across statement boundaries, allowing recursive functions
    /// to be invoked from a later statement.
    link_table: &'a mut LinkTable,
    /// The session and shell in which to evaluate, at compile time, an
    /// expression made of constants; see [`Compiler::folded`].
    consts: Option<(&'a Session, &'a Kernel)>,
    /// Whether the user wrote the statement's expression as a query; see
    /// [`compile_statement`].
    query: bool,
}

const UNIT_TYPE: Type = Type::Primitive(PrimitiveType::Unit);

impl<'a> Compiler<'a> {
    thread_local! {
        static ORDINAL_CODE: RefCell<Vec<i32>> = RefCell::new(vec![0]);
    }

    fn new(
        type_map: &'a TypeMap,
        link_table: &'a mut LinkTable,
        consts: Option<(&'a Session, &'a Kernel)>,
    ) -> Self {
        Self {
            type_map,
            link_table,
            consts,
            query: false,
        }
    }

    /// Returns the code for an expression made of constants, such as
    /// `[SOME 1, SOME 3]`, as the constant it evaluates to, so that it is
    /// evaluated once rather than each time the code runs. If evaluating
    /// it raises, the code is left to raise at run time.
    fn folded(&self, expr: &Expr, code: Code) -> Code {
        if matches!(code, Code::Constant(..)) {
            return code;
        }
        let Some((session, kernel)) = self.consts else {
            return code;
        };
        let mut effects = Vec::new();
        let mut r = EvalEnv::new(session, kernel, &mut effects);
        let mut vals: Vec<Val> = Vec::new();
        let mut f = Frame {
            vals: &mut vals,
            frame_def: None,
        };
        match code.eval_f0(&mut r, &mut f) {
            Ok(v) if effects.is_empty() => Code::new_constant(&expr.type_(), v),
            _ => code,
        }
    }

    /// Looks up the runtime tag a constructor stores in
    /// `Val::Constructor`. For user-declared datatypes this is the
    /// 0-based position within the datatype's constructor list; for
    /// built-in datatypes (`weekday`, `month`, `range`, `exn`, …)
    /// it's the matching `BuiltInFunction`'s enum discriminant, which
    /// is unique across all built-in constructors. Returns `None`
    /// for unknown types.
    fn constructor_tag(&self, type_: &Type, name: &str) -> Option<usize> {
        if let Type::Data(datatype_name, _) = type_ {
            if BuiltInDatatype::from_name(datatype_name).is_some() {
                return BuiltInFunction::iter().find_map(|f| {
                    (f.datatype() == Some(datatype_name.as_str())
                        && f.name() == name)
                        .then(|| f.runtime_tag())
                });
            }
            if let Some(constructors) =
                self.type_map.datatype_constructors.get(datatype_name)
            {
                return constructors.iter().position(|c| c == name);
            }
        }
        None
    }

    #[allow(clippy::mutable_key_type)] // HashSet<Expr> never holds RecCell
    fn compile_statement(
        &mut self,
        env: &Environment,
        decl: &Decl,
        skip_pat: Option<Id>,
        queries_to_wrap: &HashSet<Expr>,
    ) -> Box<dyn CompiledStatement> {
        let mut match_codes = Vec::new();
        let mut bindings = Vec::new();
        let mut actions = Vec::new();
        let cx = Context::new(env.clone());

        let decl2 = Self::lift_decl(decl);
        let decl = &decl2;

        let mut collector = VarCollector::new(&cx.env);
        match decl {
            Decl::NonRecVal(val_bind) => {
                val_bind.pat.collect_vars(&mut collector);
            }
            Decl::RecVal(val_binds) => {
                for val_bind in val_binds {
                    val_bind.pat.collect_vars(&mut collector);
                }
            }
            Decl::Over(_) => {}
            Decl::Type(_) => {}
            Decl::Datatype(_) => {}
        };
        let cx1 = cx.with_frame(Arc::new(collector.into_frame_def()));

        self.compile_decl(
            &cx1,
            decl,
            skip_pat,
            queries_to_wrap,
            &mut match_codes,
            &mut bindings,
            Some(&mut actions),
        );

        Box::new(CompiledStatementImpl { actions })
    }

    #[allow(clippy::mutable_key_type)] // HashSet<Expr> never holds RecCell
    fn compile_decl(
        &mut self,
        cx: &Context,
        decl: &Decl,
        skip_pat: Option<Id>,
        queries_to_wrap: &HashSet<Expr>,
        match_codes: &mut Vec<Code>,
        bindings: &mut Vec<Binding>,
        actions: Option<&mut Vec<Box<dyn Action>>>,
    ) {
        match decl {
            Decl::NonRecVal(_) | Decl::RecVal(_) => {
                self.compile_val_decl(
                    cx,
                    decl,
                    skip_pat,
                    queries_to_wrap,
                    match_codes,
                    bindings,
                    actions,
                );
            }

            Decl::Over(name) => {
                self.compile_over_decl(name.as_str(), bindings, actions)
            }

            Decl::Type(type_binds) => {
                self.compile_type_decl(type_binds, bindings, actions)
            }

            Decl::Datatype(datatype_binds) => {
                self.compile_datatype_decl(datatype_binds, bindings, actions)
            }
        }
    }

    #[allow(clippy::mutable_key_type)] // HashSet<Expr> never holds RecCell
    fn compile_val_decl(
        &mut self,
        cx: &Context,
        decl: &Decl,
        _skip_pat: Option<Id>,
        _queries_to_wrap: &HashSet<Expr>,
        match_codes: &mut Vec<Code>,
        bindings: &mut Vec<Binding>,
        actions: Option<&mut Vec<Box<dyn Action>>>,
    ) {
        // Top-level RecVal uses the shell-wide link table, so that
        // recursive references go through `Code::Constant(Val::Code(
        // Link))` and resolve at runtime. Inner-let RecVal cannot use
        // the same mechanism: a `Code::CreateClosure` linked into the
        // table would be evaluated in whatever frame happened to be
        // current, not in the let-binder's frame, and its bind_codes
        // would read the wrong slots. For inner-let RecVal, omit the
        // env binding so that `VarCollector::bound_vars` does not
        // filter out the recursive name; deeper closures then capture
        // it lexically through the normal slot/bound_vars path.
        let is_top_level = actions.is_some();
        let mut link_code_ordinal = self.link_table.len();

        // Collect the names defined by this `Decl::RecVal` so we can
        // replace self-references in their compiled `Code::CreateClosure`
        // bind_codes with `Code::SelfRef` placeholders. The runtime
        // detects those placeholders and uses `Arc::new_cyclic` to build
        // a cyclic closure (the self-slot points back at the closure
        // itself via `Val::ClosureWeak`).
        let mut rec_names: HashSet<String> = HashSet::new();
        if !is_top_level && matches!(decl, Decl::RecVal(_)) {
            decl.for_each_binding(&mut |pat, _, _, _| {
                pat.for_each_id_pat(&mut |(_, name)| {
                    rec_names.insert(name.to_string());
                })
            });
        }

        if let Decl::RecVal(_) = decl {
            decl.for_each_binding(&mut |pat, _, _, _| {
                pat.for_each_id_pat(&mut |(_, name)| {
                    if is_top_level {
                        let link_code = self.create_link(name);
                        bindings.push(Binding::of_name_value(
                            name,
                            &Some(Val::Code(Arc::new(link_code))),
                        ));
                    } else {
                        bindings.push(Binding::of_name(name));
                    }
                })
            });
        }

        let cx1 = cx.bind_all(bindings);

        // Collect all bindings first to avoid borrowing issues
        let mut collected_actions = Vec::new();
        // For inner-let `Decl::RecVal`, accumulate the closure-shaped
        // bindings here and emit a single `Code::RecValBindings` after
        // the loop. The runtime allocates a `Val::RecCell` per slot
        // before evaluating any closure, so cross-references between
        // sibling closures resolve correctly regardless of the order
        // they are created.
        let inner_rec_cells = !is_top_level && matches!(decl, Decl::RecVal(_));
        let mut rec_cell_items: Vec<(usize, Code, Option<Span>)> = Vec::new();

        decl.for_each_binding(
            &mut |pat: &Pat,
                  expr: &Expr,
                  overload_pat: &Option<Box<Id>>,
                  span: &Option<Span>| {
                let pat_code = self.compile_pat(&cx1, pat);
                let mut expr_code_inner = self.compile_expr(&cx1, None, expr);
                // For inner-let `Decl::RecVal`, replace any bind_code in
                // the resulting `Code::CreateClosure` whose corresponding
                // bound variable refers to *this* binding's own name with
                // a `Code::SelfRef` placeholder. The runtime substitutes
                // a cyclic `Val::ClosureWeak` for it. References to *other*
                // names in the same RecVal group stay as ordinary captures
                // (`Code::Get`) — at evaluation time the slot will hold a
                // `Val::RecCell` that the new closure captures, and the
                // cell is filled with the sibling's value once that
                // sibling's closure has been built (see Code::RecValBindings).
                let own_name: Option<&str> = match pat {
                    Pat::Identifier(_, n) => Some(n.as_str()),
                    _ => None,
                };
                if !rec_names.is_empty()
                    && let Some(own) = own_name
                    && let Code::CreateClosure(
                        ref frame_def,
                        _,
                        ref mut bind_codes,
                        _,
                    ) = expr_code_inner
                {
                    for (i, binding) in frame_def.bound_vars.iter().enumerate()
                    {
                        if binding.id.name == own {
                            bind_codes[i] = Code::SelfRef;
                        }
                    }
                }
                let is_rec_closure = inner_rec_cells
                    && matches!(expr_code_inner, Code::CreateClosure(..))
                    && own_name.is_some();
                let expr_code = Arc::new(expr_code_inner);
                if is_rec_closure {
                    let name = own_name.unwrap();
                    let slot = cx1.frame_def.try_var_index(name).expect(
                        "rec name must have a slot in the let-binder's frame",
                    );
                    rec_cell_items.push((
                        slot,
                        (*expr_code).clone(),
                        span.clone(),
                    ));
                } else {
                    match_codes.push(Code::new_bind_with_span(
                        &pat_code,
                        &expr_code,
                        span.clone(),
                    ));
                }

                // Special treatment for top-level `val id =` so that
                // `fun` declarations can be inlined. The shortcut is
                // safe at top level because the Val::Code is a
                // `Code::Link(slot)` resolved via the shell-wide
                // LinkTable; the link frame is independent of any
                // enclosing-let frame layout.
                //
                // Skipped for inner-let bindings entirely. An
                // inner-let `val foo = expr` whose `expr_code`
                // contains `Code::GetLocal(outer_let_frame, slot)`
                // references the OUTER let's frame layout. If the env
                // shortcut substituted that code into a deeper
                // closure body, the GetLocal would resolve against
                // the closure's frame instead and panic with "bad
                // frame in GetLocal". Inner-let bindings are looked
                // up via the normal capture-into-bound_vars path —
                // VarCollector sees the bare name and the closure
                // captures it through a frame slot.
                let skip_inline_binding = !is_top_level;
                if let Pat::Identifier(_, name) = pat
                    && !skip_inline_binding
                {
                    bindings.push(Binding::of_name_value(
                        name,
                        &Some(Val::Code(expr_code.clone())),
                    ))
                } else {
                    pat.for_each_id_pat(&mut |(_, name)| {
                        bindings.push(Binding::of_name(name))
                    });
                }

                // Populate links for recursive functions. We assume that
                // patterns will be traversed in the same order as before, and
                // therefore that links will be resolved in the same order that
                // they were created.
                if let Decl::RecVal(_) = decl
                    && is_top_level
                {
                    // Strip the unit-arg wrapper that `lift_decl`
                    // applies to the val expression. The wrapper
                    // has the shape
                    //   Code::Fn(_, [(BindLiteral(Unit), inner)], _)
                    // and exists only so that ValDeclAction can
                    // call eval_f1(unit) to obtain the value.
                    // Recursive references resolve through the
                    // LinkTable and must see the *inner* function
                    // (the actual user-defined fn), not the
                    // wrapper, otherwise calling the function
                    // recursively would re-pass the recursive
                    // argument through the unit-pattern and raise
                    // a Match exception.
                    let inner_code: Arc<Code> = match expr_code.as_ref() {
                        Code::Fn(_, matches, _)
                            if matches.len() == 1
                                && matches!(
                                    matches[0].0,
                                    Code::BindLiteral(Val::Unit)
                                ) =>
                        {
                            Arc::new(matches[0].1.clone())
                        }
                        _ => expr_code.clone(),
                    };
                    pat.for_each_id_pat(&mut |(_, _)| {
                        self.link_table
                            .fill(link_code_ordinal, inner_code.clone());
                        link_code_ordinal += 1;
                    })
                }

                collected_actions.push(ValDeclAction {
                    code: expr_code.clone(),
                    pat: pat.clone(),
                    inst_name: overload_pat.as_ref().map(|id| id.name.clone()),
                    span: span.clone(),
                    wrap: self.query
                        && is_top_level
                        && matches!(decl, Decl::NonRecVal(_)),
                    constructor_arg_types: self
                        .type_map
                        .constructor_arg_types
                        .clone(),
                    datatype_constructors: self
                        .type_map
                        .datatype_constructors
                        .clone(),
                });
            },
        );

        // For inner-let `Decl::RecVal`, emit a single
        // `Code::RecValBindings` covering all closure-shaped bindings.
        // Non-closure bindings in the same group (e.g. a tuple binding
        // `val rec (x, y) = (1, 2) and f = ...`) were already pushed
        // as regular `Code::Bind`s above.
        if !rec_cell_items.is_empty() {
            match_codes.push(Code::RecValBindings(rec_cell_items));
        }

        // Add collected actions to the action vector.
        if let Some(actions) = actions {
            for action in collected_actions {
                actions.push(Box::new(action));
            }
        }
    }

    fn compile_over_decl(
        &self,
        name: &str,
        _bindings: &mut [Binding],
        actions: Option<&mut Vec<Box<dyn Action>>>,
    ) {
        if let Some(actions) = actions {
            actions.push(Box::new(OverDeclAction {
                name: name.to_string(),
            }));
        }
    }

    fn compile_type_decl(
        &self,
        type_binds: &[TypeBind],
        _bindings: &mut [Binding],
        actions: Option<&mut Vec<Box<dyn Action>>>,
    ) {
        // For each 'type name = body' binding, emit one line of the form
        // 'type name = body'. Multiple type bindings join with '\n'.
        if let Some(actions) = actions {
            for tb in type_binds {
                actions.push(Box::new(TypeDeclAction {
                    type_vars: tb.type_vars.clone(),
                    name: tb.name.clone(),
                    type_: tb.type_.clone(),
                    checks: tb.checks.clone(),
                }));
            }
        }
    }

    fn compile_datatype_decl(
        &self,
        datatype_binds: &[DatatypeBind],
        bindings: &mut Vec<Binding>,
        actions: Option<&mut Vec<Box<dyn Action>>>,
    ) {
        if let Some(actions) = actions {
            for db in datatype_binds {
                actions.push(Box::new(DatatypeDeclAction {
                    datatype_bind: db.clone(),
                }));
            }
        } else {
            // A datatype declared in a `let`: its constructors are in
            // scope for the declarations and body that follow, as the
            // values that a top-level declaration binds at run time.
            for db in datatype_binds {
                for (tag, con) in db.constructors.iter().enumerate() {
                    bindings.push(Binding::of_name_value(
                        &con.name,
                        &Some(constructor_val(tag, con.type_.is_some())),
                    ));
                }
            }
        }
    }

    /// Creates a context.
    /// Compiles a pattern. Returns a code that returns whether the pattern
    /// matched, and if it matched, makes assignments to the current frame.
    #[allow(clippy::only_used_in_recursion)]
    pub fn compile_pat(&self, cx: &Context, pat: &Pat) -> Code {
        match pat {
            // lint: sort until '#}' where '##Pat::'
            Pat::As(_, name, inner) => {
                // 'p as inner_pat' binds 'p' to the value AND recurses
                // into 'inner_pat'. Both apply to the same value, so
                // emit a BindAnd that runs both pattern codes.
                let slot = cx.frame_def.var_index(name);
                let outer_code = Code::new_bind_slot(&cx.frame_def, slot);
                let inner_code = self.compile_pat(cx, inner);
                Code::BindAnd(vec![outer_code, inner_code])
            }
            Pat::Cons(_, head, tail) => {
                let head_code = self.compile_pat(cx, head);
                let tail_code = self.compile_pat(cx, tail);
                Code::new_bind_cons(&head_code, &tail_code)
            }
            Pat::Constructor(type_, name, p) => {
                let code = p.clone().map(|p2| self.compile_pat(cx, &p2));
                let tag = self.constructor_tag(type_, name);
                Code::new_bind_constructor(type_, name, tag, &code)
            }
            Pat::Identifier(_, name) => {
                let slot = cx.frame_def.var_index(name);
                Code::new_bind_slot(&cx.frame_def, slot)
            }
            Pat::List(_, pats) => {
                let codes = pats
                    .iter()
                    .map(|p| self.compile_pat(cx, p))
                    .collect::<Vec<Code>>();
                Code::new_bind_list(&codes)
            }
            Pat::Literal(_, val) => Code::new_bind_literal(val),
            Pat::Record(_, fields, _) if fields.is_empty() => {
                // Empty record pattern {} matches unit (); trivially succeeds.
                Code::BindWildcard
            }
            Pat::Record(type_, fields, _has_ellipsis) => {
                // Build a name→sub-pat map from the pattern fields.
                let mut field_map: BTreeMap<String, &Pat> = BTreeMap::new();
                for f in fields {
                    match f {
                        PatField::Labeled(name, sub_pat) => {
                            field_map.insert(name.clone(), sub_pat);
                        }
                        PatField::Anonymous(sub_pat) => {
                            if let Some(name) = sub_pat.name() {
                                field_map.insert(name, sub_pat);
                            }
                        }
                    }
                }
                // For each field in the record type (alphabetical order),
                // emit the sub-pattern code or Wildcard if not mentioned.
                // A tuple is a record whose labels are the ordinals
                // `1`, `2`, ..., so a record pattern matches one.
                // The type may be written under a name -- `val {i, j}: pp
                // = ...` -- and a name is not a shape, so it is peeled to
                // find the fields to match.
                let labels: Vec<Label> = match peel_type(type_) {
                    Type::Record(_, type_fields) => {
                        type_fields.keys().cloned().collect()
                    }
                    Type::Tuple(types) => {
                        (1..=types.len()).map(Label::Ordinal).collect()
                    }
                    _ => vec![],
                };
                let codes: Vec<Code> = {
                    labels
                        .iter()
                        .map(|label| {
                            // A tuple's labels are ordinals, and a
                            // record pattern may name them: `{1=a}`
                            // matches the first field of a pair.
                            let name = match label {
                                Label::String(s) => s.clone(),
                                Label::Ordinal(i) => i.to_string(),
                            };
                            match field_map.get(&name) {
                                Some(sub_pat) => self.compile_pat(cx, sub_pat),
                                None => Code::BindWildcard,
                            }
                        })
                        .collect()
                };
                Code::new_bind_tuple(&codes)
            }
            Pat::Tuple(_, pats) => {
                let codes = pats
                    .iter()
                    .map(|p| self.compile_pat(cx, p))
                    .collect::<Vec<Code>>();
                Code::new_bind_tuple(&codes)
            }
            Pat::Wildcard(_) => {
                // no variables to bind;
                // trivially succeeds
                Code::BindWildcard
            }
        }
    }

    /// Compiles the argument to "apply".
    /// Returns a comparator for the keys that a `maxBy` or `minBy` key
    /// function yields. `key_fn` has type `element -> key`, and it is the
    /// keys that are compared, so a `DESC` key reverses as it does in an
    /// `order`.
    fn key_comparator(&self, key_fn: &Expr) -> CmpRef {
        let type_ = key_fn.type_();
        let key_type = match type_.as_ref() {
            Type::Fn(_, key) => key.as_ref(),
            t => t,
        };
        CmpRef(comparator::comparator_for_with(
            key_type,
            &self.type_map.datatype_constructors,
            &self.type_map.constructor_arg_types,
        ))
    }

    pub fn compile_arg(&mut self, cx: &Context, expr: &Expr) -> Code {
        self.compile_expr(cx, None, expr)
    }

    /// Compiles the argument to a call, producing a list with N elements if the
    /// argument is an N-tuple.
    pub fn compile_args(&mut self, cx: &Context, expr: &Expr) -> Vec<Code> {
        match expr {
            Expr::Tuple(_, args) => self.compile_arg_list(cx, args),
            _ => vec![self.compile_expr(cx, None, expr)],
        }
    }

    /// As [Compiler::compile_args], but returns a list of `Box<Code>`.
    #[allow(clippy::vec_box)]
    fn compile_args_boxed(
        &mut self,
        cx: &Context,
        expr: &Expr,
    ) -> Vec<Box<Code>> {
        self.compile_args(cx, expr)
            .into_iter()
            .map(Box::new)
            .collect()
    }

    /// Compiles the tuple arguments to "apply".
    pub fn compile_arg_list(
        &mut self,
        cx: &Context,
        args: &[Expr],
    ) -> Vec<Code> {
        args.iter()
            .map(|e| self.compile_expr(cx, None, e))
            .collect()
    }

    /// Compiles an expression that is evaluated once per row.
    pub fn compile_row(&mut self, cx: &Context, expression: &Expr) -> Code {
        let mut ordinal_slots = vec![0];

        Self::ORDINAL_CODE.with(|oc| {
            let old_slots = oc.replace(ordinal_slots.clone());
            let code = self.compile_expr(cx, None, expression);
            ordinal_slots = oc.replace(old_slots);

            if ordinal_slots[0] == 0 {
                code
            } else {
                // The ordinal was used in at least one place.
                // Create a wrapper that will increment the ordinal each time.
                ordinal_slots[0] = -1;
                // TODO: Implement ordinal_inc
                code
            }
        })
    }

    /// Compiles a collection of expressions that are evaluated once per row.
    ///
    /// If one or more of those expressions references `ordinal`, add a
    /// wrapper around the first expression that increments the ordinal,
    /// similar to how `compile_row` does it.
    fn compile_row_map(
        &mut self,
        cx: &Context,
        name_exps: &[(String, Expr)],
    ) -> BTreeMap<String, Code> {
        let mut ordinal_slots = vec![0];

        Self::ORDINAL_CODE.with(|oc| {
            let old_slots = oc.replace(ordinal_slots.clone());
            let mut map_codes = BTreeMap::new();

            for (name, exp) in name_exps {
                let code = self.compile_expr(cx, None, exp);
                map_codes.insert(name.clone(), code);
            }

            ordinal_slots = oc.replace(old_slots);

            if ordinal_slots[0] > 0 {
                // The ordinal was used in at least one place.
                // Create a wrapper that will increment the ordinal each time.
                ordinal_slots[0] = -1;
                // TODO: Apply ordinal increment wrapper to first code
            }

            map_codes
        })
    }

    /// Compiles an expression that occurs in tail position. Function
    /// applications are rewritten into [`Code::TailApply`] so the
    /// trampoline in [`Val::apply_f1`] can execute tail-recursive
    /// calls in O(1) Rust stack space. Recurses into [`Expr::Case`]
    /// arm bodies, since they too are in tail position relative to
    /// the enclosing expression.
    pub fn compile_tail_expr(
        &mut self,
        cx: &Context,
        pcx: Option<&Context>,
        expr: &Expr,
    ) -> Code {
        match expr {
            Expr::Case(_, scrut, matches, span) => {
                let scrut_code = self.compile_expr(cx, pcx, scrut);
                let mut codes = vec![scrut_code];
                for m in matches {
                    let pat_code = self.compile_pat(cx, &m.pat);
                    let body_code = self.compile_tail_expr(cx, pcx, &m.expr);
                    codes.push(pat_code);
                    codes.push(body_code);
                }
                Code::new_match(&codes, Some(span.clone()))
            }
            Expr::Let(_, decl_list, body) => {
                let mut bindings = Vec::new();
                let mut match_codes = Vec::new();
                for d in decl_list {
                    self.compile_decl(
                        cx,
                        d,
                        None,
                        &HashSet::new(),
                        &mut match_codes,
                        bindings.as_mut(),
                        None,
                    );
                }
                let cx1 = cx.bind_all(&bindings);
                // Body is in tail position relative to the enclosing
                // expression.
                let body_code = self.compile_tail_expr(&cx1, Some(cx), body);
                Code::new_let(&match_codes, body_code)
            }
            _ => {
                // Compile normally, then convert any top-level Apply-like
                // Code variant into TailApply.
                let code = self.compile_expr(cx, pcx, expr);
                Self::tailify(code)
            }
        }
    }

    /// If `code` is an Apply-like Code variant, returns a [`Code::TailApply`]
    /// that wraps the same fn/arg pair; otherwise returns `code` unchanged.
    /// Used by [`Self::compile_tail_expr`] to lift tail-position function
    /// applications into trampoline-aware sentinels.
    fn tailify(code: Code) -> Code {
        match code {
            Code::Apply(f, a) => Code::TailApply(f, a),
            Code::ApplyConstant(f, a) => Code::TailApply(f, a),
            Code::ApplyClosure(f, a, _) => Code::TailApply(f, a),
            other => other,
        }
    }

    /// Compiles an expression.
    pub fn compile_expr(
        &mut self,
        cx: &Context,
        pcx: Option<&Context>,
        expr: &Expr,
    ) -> Code {
        if matches!(expr, Expr::Tuple(..) | Expr::Apply(..) | Expr::List(..))
            && folder::is_constant(expr)
        {
            let code = self.compile_expr2(cx, pcx, expr);
            return self.folded(expr, code);
        }
        self.compile_expr2(cx, pcx, expr)
    }

    fn compile_expr2(
        &mut self,
        cx: &Context,
        _pcx: Option<&Context>,
        expr: &Expr,
    ) -> Code {
        match expr {
            // lint: sort until '#}' where '##Expr::'
            Expr::Aggregate(_, f, e, span) => {
                // `f over e`: apply f to a mapped elements list.
                let elements_slot = cx.frame_def.var_index("elements");
                let elements_code =
                    Box::new(Code::new_get_local(&cx.frame_def, elements_slot));

                // Compile the `over` expression and determine whether it
                // needs per-element mapping. If `e` is a trivial read of
                // the sole scan slot (single-binding identity), elements
                // already contain the right values.
                let e_code = self.compile_expr(cx, None, e);
                let mapped_code = if cx.compute_scan_slots.len() == 1
                    && matches!(
                        &e_code,
                        Code::GetLocal(_, s)
                            if *s == cx.compute_scan_slots[0]
                    ) {
                    elements_code
                } else {
                    Box::new(Code::MapElements(
                        elements_code,
                        Box::new(e_code),
                        cx.compute_scan_slots.clone(),
                    ))
                };

                if let Expr::Literal(_t, Val::Fn(func)) = f.as_ref() {
                    let impl_ = func.get_impl();
                    Code::new_native(impl_, &[mapped_code], span)
                } else {
                    let fn_code = self.compile_expr(cx, None, f);
                    Code::new_apply(&fn_code, &mapped_code, &[])
                }
            }
            Expr::Apply(result_type, f, a, span) => match f.as_ref() {
                Expr::Literal(_t, Val::Fn(f)) => {
                    // `x elem [1, 2, 3]` looks up `x` in a set.
                    if matches!(
                        f,
                        BuiltInFunction::ListElem
                            | BuiltInFunction::ListNotElem
                    ) && let Expr::Tuple(_, args) = a.as_ref()
                        && args.len() == 2
                        && folder::is_constant(&args[1])
                        && let Code::Constant(_, Val::List(items)) =
                            self.compile_expr(cx, None, &args[1])
                    {
                        let code = self.compile_expr(cx, None, &args[0]);
                        return Code::ElemSet(
                            Box::new(code),
                            Rc::new(ElemSet::new(&items)),
                            *f == BuiltInFunction::ListNotElem,
                        );
                    }
                    let impl_ = f.get_impl();
                    // `$check` needs the value's type, to quote it in the
                    // message if the condition does not hold, so it is
                    // compiled rather than applied. Its argument is
                    // always a quadruple: the condition, the value, the
                    // name of the checked type, and what the value is of.
                    if let Some(kind) = check_kind(*f)
                        && let Expr::Tuple(_, args) = a.as_ref()
                        && args.len() == 4
                        && let Expr::Literal(_, Val::String(name)) = &args[2]
                        && let Expr::Literal(_, Val::String(blame)) = &args[3]
                    {
                        return Code::Check(Box::new(code::CheckCode {
                            condition: self.compile_arg(cx, &args[0]),
                            value: self.compile_arg(cx, &args[1]),
                            type_: args[1].type_(),
                            name: name.to_string(),
                            blame: blame.to_string(),
                            span: span.clone(),
                            kind,
                            constructor_arg_types: Rc::new(
                                self.type_map.constructor_arg_types.clone(),
                            ),
                            datatype_constructors: Rc::new(
                                self.type_map.datatype_constructors.clone(),
                            ),
                        }));
                    }
                    // For 1-arg functions (E1, EF1), always compile the
                    // argument as a single Code — even if it's a tuple
                    // expression. The function takes one argument; a
                    // source-level tuple IS that argument.
                    if matches!(impl_, Impl::E1(_) | Impl::EF1(_)) {
                        // Intercept Relational.max/min to use
                        // type-directed comparators.
                        if *f == BuiltInFunction::RelationalMax
                            || *f == BuiltInFunction::RelationalMin
                        {
                            let elem_type = match a.type_().as_ref() {
                                Type::List(e) | Type::Bag(e) => (**e).clone(),
                                _ => (*a.type_()).clone(),
                            };
                            let cmp = CmpRef(comparator::comparator_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            ));
                            let arg = self.compile_arg(cx, a);
                            return if *f == BuiltInFunction::RelationalMax {
                                Code::Max(cmp, Box::new(arg), span.clone())
                            } else {
                                Code::Min(cmp, Box::new(arg), span.clone())
                            };
                        }
                        // Intercept Range.toList / Range.toBag to build
                        // type-directed helpers from the element type
                        // inside `'a discrete_set`.
                        if *f == BuiltInFunction::RangeToList
                            || *f == BuiltInFunction::RangeToBag
                        {
                            let elem_type = match a.type_().as_ref() {
                                Type::Data(name, args)
                                    if name == "discrete_set"
                                        && !args.is_empty() =>
                                {
                                    (*args[0]).clone()
                                }
                                _ => (*a.type_()).clone(),
                            };
                            let cmp = CmpRef(comparator::comparator_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            ));
                            if let Ok(discrete) = discrete_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            ) {
                                let arg = self.compile_arg(cx, a);
                                return Code::RangeEnumerate(
                                    cmp,
                                    code::DiscreteRef(discrete),
                                    Box::new(arg),
                                );
                            }
                            // Element type is not discrete: fall
                            // through. The Eager1 fallback will panic
                            // — this path is unreachable when the
                            // input came from `Range.discreteSetOf`,
                            // which itself would have rejected a
                            // non-discrete type.
                        }
                        // Intercept Range.flatten to build type-directed
                        // helpers from the element type inside `'a range
                        // list`. Unlike toList/toBag, a non-discrete
                        // element type is allowed: only non-POINT ranges
                        // then raise `Size` at runtime.
                        if *f == BuiltInFunction::RangeFlatten {
                            let elem_type = match a.type_().as_ref() {
                                Type::List(r) => match r.as_ref() {
                                    Type::Data(name, args)
                                        if name == "range"
                                            && !args.is_empty() =>
                                    {
                                        (*args[0]).clone()
                                    }
                                    _ => (*a.type_()).clone(),
                                },
                                _ => (*a.type_()).clone(),
                            };
                            let cmp = CmpRef(comparator::comparator_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            ));
                            let discrete = discrete_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            )
                            .ok()
                            .map(code::DiscreteRef);
                            let arg = self.compile_arg(cx, a);
                            return Code::RangeFlatten(
                                cmp,
                                discrete,
                                Box::new(arg),
                                span.clone(),
                            );
                        }
                        // Intercept Range.complement on a discrete_set:
                        // use the Discrete-aware complement. The
                        // continuous-set variant is handled by the
                        // Eager1 fallback for RangeCsComplement.
                        if *f == BuiltInFunction::RangeDsComplement
                            && let Type::Data(name, args) = a.type_().as_ref()
                            && name == "discrete_set"
                            && !args.is_empty()
                        {
                            let elem_type = args[0].clone();
                            if let Ok(discrete) = discrete_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            ) {
                                let arg = self.compile_arg(cx, a);
                                return Code::RangeDsComplement(
                                    code::DiscreteRef(discrete),
                                    Box::new(arg),
                                );
                            }
                        }
                        // Intercept Range.continuousSetOf /
                        // Range.discreteSetOf to build type-directed
                        // helpers from the element type inside `'a
                        // range list`.
                        if *f == BuiltInFunction::RangeCsOf
                            || *f == BuiltInFunction::RangeDsOf
                        {
                            let elem_type = match a.type_().as_ref() {
                                Type::List(r) => match r.as_ref() {
                                    Type::Data(name, args)
                                        if name == "range"
                                            && !args.is_empty() =>
                                    {
                                        (*args[0]).clone()
                                    }
                                    _ => (*a.type_()).clone(),
                                },
                                _ => (*a.type_()).clone(),
                            };
                            let cmp = CmpRef(comparator::comparator_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            ));
                            let arg = self.compile_arg(cx, a);
                            if *f == BuiltInFunction::RangeCsOf {
                                return Code::RangeCsOf(cmp, Box::new(arg));
                            }
                            // discreteSetOf: also build a Discrete.
                            // If the element type is not discrete, bake a
                            // compile-style error carrying the message
                            // morel-java raises (as a `CompileException`).
                            match discrete_for_with(
                                &elem_type,
                                &self.type_map.datatype_constructors,
                                &self.type_map.constructor_arg_types,
                            ) {
                                Ok(discrete) => {
                                    return Code::RangeDsOf(
                                        cmp,
                                        code::DiscreteRef(discrete),
                                        Box::new(arg),
                                    );
                                }
                                Err(msg) => {
                                    return Code::RaiseCompileError(
                                        msg,
                                        span.clone(),
                                    );
                                }
                            }
                        }
                        let arg = self.compile_arg(cx, a);
                        let codes: Vec<Box<Code>> = vec![Box::new(arg)];
                        return Code::new_native(impl_, &codes, span);
                    }
                    // Detect partial application of a curried 2-arg
                    // built-in (e.g., `List.map f`, `Fn.o (f, g)`): the
                    // call's result type is itself a function type.
                    // Eta-expand into a CreateClosure that captures the
                    // supplied first argument and waits for the second.
                    // Use compile_arg (not compile_args_boxed) because we
                    // want the source argument as a single Code, even if
                    // it happens to be a tuple expression — the function's
                    // first parameter takes the whole tuple.
                    // 1-argument partial application of an EF3 or E3
                    // function (e.g., `Fn.curry f`): build a nested
                    // closure. The outer closure captures `f` and
                    // returns an inner closure capturing `(f, x)` that
                    // takes the third argument.
                    if matches!(impl_, Impl::E3(_) | Impl::EF3(_))
                        && matches!(result_type.as_ref(), Type::Fn(_, _))
                    {
                        let mut cap_code = self.compile_arg(cx, a);
                        if code::validates_partial_arg1(*f) {
                            cap_code = Code::ValidatePartialArg1(
                                *f,
                                Box::new(cap_code),
                                span.clone(),
                            );
                        }
                        let outer_frame = Arc::new(FrameDef::new(
                            &[Binding::of_name("__cap1")],
                            &[Binding::of_name("__arg1")],
                        ));
                        let inner_frame = Arc::new(FrameDef::new(
                            &[
                                Binding::of_name("__cap1"),
                                Binding::of_name("__cap2"),
                            ],
                            &[Binding::of_name("__arg2")],
                        ));
                        let inner_body = match impl_ {
                            Impl::EF3(ef3) => Code::NativeF3(
                                ef3,
                                Box::new(Code::GetLocal(
                                    inner_frame.clone(),
                                    0,
                                )),
                                Box::new(Code::GetLocal(
                                    inner_frame.clone(),
                                    1,
                                )),
                                Box::new(Code::GetLocal(
                                    inner_frame.clone(),
                                    2,
                                )),
                                None,
                            ),
                            Impl::E3(e3) => Code::Native3(
                                e3,
                                Box::new(Code::GetLocal(
                                    inner_frame.clone(),
                                    0,
                                )),
                                Box::new(Code::GetLocal(
                                    inner_frame.clone(),
                                    1,
                                )),
                                Box::new(Code::GetLocal(
                                    inner_frame.clone(),
                                    2,
                                )),
                            ),
                            _ => unreachable!(),
                        };
                        let inner_pat = Code::BindSlot(inner_frame.clone(), 2);
                        let inner_create = Code::CreateClosure(
                            inner_frame,
                            [(inner_pat, inner_body)].into(),
                            vec![
                                Code::GetLocal(outer_frame.clone(), 0),
                                Code::GetLocal(outer_frame.clone(), 1),
                            ],
                            None,
                        );
                        let outer_pat = Code::BindSlot(outer_frame.clone(), 1);
                        return Code::CreateClosure(
                            outer_frame,
                            [(outer_pat, inner_create)].into(),
                            vec![cap_code],
                            None,
                        );
                    }
                    if matches!(result_type.as_ref(), Type::Fn(_, _))
                        && matches!(impl_, Impl::E2(_) | Impl::EF2(_))
                    {
                        let mut single_arg = self.compile_arg(cx, a);
                        if code::validates_partial_arg1(*f) {
                            single_arg = Code::ValidatePartialArg1(
                                *f,
                                Box::new(single_arg),
                                span.clone(),
                            );
                        }
                        let codes: Vec<Box<Code>> = vec![Box::new(single_arg)];
                        let frame_def = Arc::new(FrameDef::new(
                            &[Binding::of_name("__cap")],
                            &[Binding::of_name("__arg")],
                        ));
                        let body = match impl_ {
                            _ if *f == BuiltInFunction::RelationalMaxBy
                                || *f == BuiltInFunction::RelationalMinBy =>
                            {
                                Code::ExtremeBy(
                                    self.key_comparator(a),
                                    *f == BuiltInFunction::RelationalMaxBy,
                                    Box::new(Code::GetLocal(
                                        frame_def.clone(),
                                        0,
                                    )),
                                    Box::new(Code::GetLocal(
                                        frame_def.clone(),
                                        1,
                                    )),
                                    span.clone(),
                                )
                            }
                            Impl::E2(e2) => Code::Native2(
                                e2,
                                Box::new(Code::GetLocal(frame_def.clone(), 0)),
                                Box::new(Code::GetLocal(frame_def.clone(), 1)),
                                false,
                            ),
                            Impl::EF2(ef2) => Code::NativeF2(
                                ef2,
                                Box::new(Code::GetLocal(frame_def.clone(), 0)),
                                Box::new(Code::GetLocal(frame_def.clone(), 1)),
                                // The closure may be called far from here, so
                                // it carries the span of the site that made
                                // it; that is where the blame belongs.
                                ef2.is_throwing().then(|| span.clone()),
                            ),
                            _ => unreachable!(),
                        };
                        let pat = Code::BindSlot(frame_def.clone(), 1);
                        return Code::CreateClosure(
                            frame_def,
                            [(pat, body)].into(),
                            vec![*codes[0].clone()],
                            None,
                        );
                    }
                    // Intercept Relational.compare to use a
                    // type-directed comparator.
                    if *f == BuiltInFunction::RelationalCompare {
                        let args = self.compile_args_boxed(cx, a);
                        let elem_type = match a.type_().as_ref() {
                            Type::Tuple(ts) if !ts.is_empty() => {
                                (*ts[0]).clone()
                            }
                            _ => (*a.type_()).clone(),
                        };
                        let cmp = CmpRef(comparator::comparator_for_with(
                            &elem_type,
                            &self.type_map.datatype_constructors,
                            &self.type_map.constructor_arg_types,
                        ));
                        return Code::Compare(
                            cmp,
                            args[0].clone(),
                            args[1].clone(),
                        );
                    }
                    // For 1-argument impls (E1/EF1), compile the
                    // argument as a single value (not destructured).
                    // E.g. `SOME {a=1,b=true}` passes the whole record.
                    let codes = if matches!(impl_, Impl::E1(_) | Impl::EF1(_)) {
                        vec![Box::new(self.compile_arg(cx, a))]
                    } else {
                        self.compile_args_boxed(cx, a)
                    };
                    Code::new_native(impl_, &codes, span)
                }
                // Handle curried application of EF3 functions like
                // List.foldl. Pattern:
                //   ((List.foldl f) init) list => List.foldl (f, init, list)
                Expr::Apply(_, middle_f, second_arg, _) => {
                    if let Expr::Apply(_, inner_f, first_arg, _) =
                        middle_f.as_ref()
                        && let Expr::Literal(_t, Val::Fn(func)) =
                            inner_f.as_ref()
                        && matches!(func.get_impl(), Impl::EF3(_))
                    {
                        // This is a curried call to an EF3 function.
                        // Gather all three arguments.
                        let arg1_code =
                            Box::new(self.compile_arg(cx, first_arg));
                        let arg2_code =
                            Box::new(self.compile_arg(cx, second_arg));
                        let arg3_code = Box::new(self.compile_arg(cx, a));
                        return Code::new_native(
                            func.get_impl(),
                            &[arg1_code, arg2_code, arg3_code],
                            span,
                        );
                    }

                    // Handle curried application of EF4 functions like
                    // ListPair.foldlEq. Pattern:
                    //   ((ListPair.foldlEq f) init) tuple =>
                    //   ListPair.foldlEq (f, init, tuple)
                    if let Expr::Apply(_, inner_f, first_arg, _) =
                        middle_f.as_ref()
                        && let Expr::Literal(_t, Val::Fn(func)) =
                            inner_f.as_ref()
                        && matches!(func.get_impl(), Impl::EF4(_))
                    {
                        // This is a curried call to an EF4 function.
                        // Gather all three arguments.
                        let arg1_code =
                            Box::new(self.compile_arg(cx, first_arg));
                        let arg2_code =
                            Box::new(self.compile_arg(cx, second_arg));
                        let arg3_code = Box::new(self.compile_arg(cx, a));
                        return Code::new_native(
                            func.get_impl(),
                            &[arg1_code, arg2_code, arg3_code],
                            span,
                        );
                    }

                    // Handle curried application of 2-argument EF3 functions
                    // like ListPair.allEq. Pattern:
                    //   (ListPair.allEq f) tuple => ListPair.allEq (f, tuple)
                    // Only fires when the result is NOT a function type;
                    // otherwise it would shadow partial application of a
                    // truly-3-arg function like Fn.curry.
                    if let Expr::Literal(_t, Val::Fn(func)) = middle_f.as_ref()
                        && matches!(func.get_impl(), Impl::EF3(_))
                        && !matches!(result_type.as_ref(), Type::Fn(_, _))
                    {
                        // This is a curried call to a 2-argument EF3 function.
                        // Gather both arguments.
                        let arg1_code =
                            Box::new(self.compile_arg(cx, second_arg));
                        let arg2_code = Box::new(self.compile_arg(cx, a));
                        return Code::new_native(
                            func.get_impl(),
                            &[arg1_code, arg2_code],
                            span,
                        );
                    }

                    // Intercept `Range.contains r x` (or its set-typed
                    // variants `$csContains` / `$dsContains`) to build a
                    // type-directed comparator from the element type.
                    if let Expr::Literal(_, Val::Fn(f)) = middle_f.as_ref()
                        && matches!(
                            f,
                            BuiltInFunction::RangeContains
                                | BuiltInFunction::RangeCsContains
                                | BuiltInFunction::RangeDsContains
                        )
                    {
                        let elem_type = (*a.type_()).clone();
                        let cmp = CmpRef(comparator::comparator_for_with(
                            &elem_type,
                            &self.type_map.datatype_constructors,
                            &self.type_map.constructor_arg_types,
                        ));
                        let range_code = self.compile_arg(cx, second_arg);
                        let value_code = self.compile_arg(cx, a);
                        return Code::RangeContains(
                            cmp,
                            Box::new(range_code),
                            Box::new(value_code),
                        );
                    }

                    // Handle curried application of EV2 and E2 functions like
                    // String.map and String.isPrefix. Pattern:
                    //   (String.map f) s => String.map (f, s)
                    if let Expr::Literal(_t, Val::Fn(func)) = middle_f.as_ref()
                        && matches!(func.get_impl(), Impl::EF2(_) | Impl::E2(_))
                    {
                        // `maxBy keyFn collection` compares the keys, so
                        // the comparator is made for the key's type --
                        // the result of `keyFn` -- and a `DESC` key
                        // reverses as it does in an `order`.
                        if *func == BuiltInFunction::RelationalMaxBy
                            || *func == BuiltInFunction::RelationalMinBy
                        {
                            return Code::ExtremeBy(
                                self.key_comparator(second_arg),
                                *func == BuiltInFunction::RelationalMaxBy,
                                Box::new(self.compile_arg(cx, second_arg)),
                                Box::new(self.compile_arg(cx, a)),
                                span.clone(),
                            );
                        }
                        // This is a curried call to an EF2 or E2 function.
                        // Gather both arguments.
                        let mut arg1 = self.compile_arg(cx, second_arg);
                        if code::validates_partial_arg1(*func) {
                            arg1 = Code::ValidatePartialArg1(
                                *func,
                                Box::new(arg1),
                                span.clone(),
                            );
                        }
                        let arg1_code = Box::new(arg1);
                        let arg2_code = Box::new(self.compile_arg(cx, a));
                        return Code::new_native(
                            func.get_impl(),
                            &[arg1_code, arg2_code],
                            span,
                        );
                    }

                    // Handle 2-argument partial application of an EF3 or
                    // E3 function (e.g., `Fn.curry f x` returns a closure
                    // expecting one more argument). Eta-expand into a
                    // CreateClosure capturing both arguments.
                    if let Expr::Literal(_, Val::Fn(func)) = middle_f.as_ref()
                        && matches!(func.get_impl(), Impl::EF3(_) | Impl::E3(_))
                        && matches!(result_type.as_ref(), Type::Fn(_, _))
                    {
                        let mut cap1_code = self.compile_arg(cx, second_arg);
                        if code::validates_partial_arg1(*func) {
                            cap1_code = Code::ValidatePartialArg1(
                                *func,
                                Box::new(cap1_code),
                                span.clone(),
                            );
                        }
                        let cap2_code = self.compile_arg(cx, a);
                        let frame_def = Arc::new(FrameDef::new(
                            &[
                                Binding::of_name("__cap1"),
                                Binding::of_name("__cap2"),
                            ],
                            &[Binding::of_name("__arg")],
                        ));
                        let body = match func.get_impl() {
                            Impl::EF3(ef3) => Code::NativeF3(
                                ef3,
                                Box::new(Code::GetLocal(frame_def.clone(), 0)),
                                Box::new(Code::GetLocal(frame_def.clone(), 1)),
                                Box::new(Code::GetLocal(frame_def.clone(), 2)),
                                None,
                            ),
                            Impl::E3(e3) => Code::Native3(
                                e3,
                                Box::new(Code::GetLocal(frame_def.clone(), 0)),
                                Box::new(Code::GetLocal(frame_def.clone(), 1)),
                                Box::new(Code::GetLocal(frame_def.clone(), 2)),
                            ),
                            _ => unreachable!(),
                        };
                        let pat = Code::BindSlot(frame_def.clone(), 2);
                        return Code::CreateClosure(
                            frame_def,
                            [(pat, body)].into(),
                            vec![cap1_code, cap2_code],
                            None,
                        );
                    }
                    // Fall through to default handling
                    let arg_code = self.compile_arg(cx, a);
                    let fn_code = self.compile_arg(cx, f);
                    Code::new_apply(&fn_code, &arg_code, &[])
                }
                Expr::Identifier(type_, name) => {
                    let arg_code = self.compile_arg(cx, a);
                    // The env shortcut to a `Val::Code` constant is
                    // for top-level recursive `fun`s. A closer binding
                    // in `cx.frame_def` (e.g. an inner-let `fun` of
                    // the same name) must shadow it, so check the
                    // frame first.
                    let fn_code = if cx.frame_def.try_var_index(name).is_none()
                        && let Some(Val::Code(code)) = &cx.env.get(name)
                    {
                        Code::new_constant(type_, Val::Code(code.clone()))
                    } else {
                        self.compile_arg(cx, f)
                    };
                    Code::new_apply(
                        &fn_code,
                        &arg_code,
                        &cx.frame_def.bound_vars,
                    )
                }
                _ => {
                    let arg_code = self.compile_arg(cx, a);
                    let fn_code = self.compile_arg(cx, f);
                    Code::new_apply(&fn_code, &arg_code, &[])
                }
            },
            Expr::Case(_, expr, matches, span) => {
                let expr_code = self.compile_expr(cx, None, expr);
                let mut codes = vec![expr_code];

                for m in matches {
                    let pat_code = self.compile_pat(cx, &m.pat);
                    let expr_code = self.compile_expr(cx, None, &m.expr);
                    codes.push(pat_code);
                    codes.push(expr_code);
                }
                Code::new_match(&codes, Some(span.clone()))
            }
            Expr::Current(type_) => {
                // 'current' is the current row element. With multiple
                // named bindings in the frame (e.g. join), construct
                // a record from field slots. Otherwise read the
                // primary slot (first local var).
                if let Type::Record(_, fields) = type_.as_ref()
                    && fields.keys().all(|label| {
                        cx.frame_def.try_var_index(&label.to_string()).is_some()
                    })
                {
                    let codes: Vec<Code> = fields
                        .keys()
                        .map(|label| {
                            let slot =
                                cx.frame_def.var_index(&label.to_string());
                            Code::new_get_local(&cx.frame_def, slot)
                        })
                        .collect();
                    Code::new_tuple(&codes)
                } else {
                    let slot = cx.frame_def.bound_vars.len();
                    Code::new_get_local(&cx.frame_def, slot)
                }
            }
            Expr::Extent(t, ..) => {
                // Reached only when a `from p` (no `in`) survives all
                // earlier passes — i.e. predicate inversion failed
                // to resolve the unbounded variable. Phase 1+ will
                // replace this with a real generator scan; until
                // then, panic with a clear message rather than the
                // anonymous `todo!`.
                panic!(
                    "unbounded variable in `from`: cannot enumerate \
                     all values of type {:?} (predicate inversion \
                     not yet implemented)",
                    t
                );
            }
            Expr::Fn(_, match_list, fn_span) => {
                let mut collector = VarCollector::new(&cx.env);
                for m in match_list {
                    m.collect_vars(&mut collector);
                }
                let frame_def = Arc::new(collector.into_frame_def());

                let cx1 = cx.with_frame(frame_def.clone());
                let mut pat_expr_codes = Vec::new();
                assert!(!match_list.is_empty(), "match list is empty");
                for m in match_list {
                    let pat_code = self.compile_pat(&cx1, &m.pat);
                    // Compile the body in tail position so that tail-
                    // recursive calls become Code::TailApply, allowing
                    // the trampoline in Val::apply_f1 to execute them
                    // in O(1) Rust stack space.
                    let expr_code =
                        self.compile_tail_expr(&cx1, Some(cx), &m.expr);
                    pat_expr_codes.push((pat_code, expr_code));
                }
                if frame_def.bound_vars.is_empty() {
                    Code::new_fn(
                        &cx1.frame_def,
                        &pat_expr_codes,
                        Some(fn_span.clone()),
                    )
                } else {
                    let mut codes = Vec::new();
                    for binding in &frame_def.bound_vars {
                        // Create code to move the closure values into the
                        // closure. We use pcx because it needs to execute in
                        // the caller's environment.
                        // Use a dummy type (until binding has a type).
                        let type_ = Rc::new(UNIT_TYPE);
                        let id = Expr::Identifier(
                            type_,
                            binding.id.name.to_string(),
                        );
                        let code = self.compile_expr(cx, None, &id);
                        codes.push(code);
                    }
                    Code::new_create_closure(
                        &cx1.frame_def,
                        &pat_expr_codes,
                        &codes,
                        Some(fn_span.clone()),
                    )
                }
            }
            Expr::From(collection_type, steps) => {
                // Use row sinks (push-based evaluation) matching the Java
                // implementation.
                let step_env = if steps.is_empty() {
                    StepEnv::empty()
                } else {
                    steps.last().unwrap().env.clone()
                };

                // Assert that the Exists step, if present, only occurs last.
                debug_assert!(
                    !steps
                        .iter()
                        .take(steps.len().saturating_sub(1))
                        .any(|s| matches!(s.kind, StepKind::Exists)),
                    "Exists step must only occur as the last step"
                );

                // Extract element type from the collection type
                // (Type::List(e) or Type::Bag(e)).
                let element_type: &Type = match collection_type.as_ref() {
                    Type::List(e) | Type::Bag(e) => e,
                    _ => collection_type,
                };

                let factory = self.create_row_sink_factory(
                    cx,
                    &step_env,
                    steps,
                    element_type,
                );
                Code::FromRowSink(factory)
            }
            Expr::Identifier(type_, name) => {
                if let Some(slot) = cx.frame_def.try_var_index(name) {
                    Code::new_get_local(&cx.frame_def, slot)
                } else if let Some(val) = cx.env.get(name) {
                    // For let-bound names whose value is a `Val::Code(c)`
                    // wrapper (set by `compile_val_decl` so that `fun`
                    // bodies can be inlined into Apply positions), emit
                    // the underlying code directly instead of wrapping
                    // it in a `Code::Constant`. The constant form
                    // evaluates to the wrapper itself, which the apply
                    // path unwraps but list/tuple/elem consumers do
                    // not — so identifier references to a let-bound
                    // list literal would surface as `Val::Code(Tuple)`
                    // and panic when consumed as a list.
                    if let Val::Code(c) = val {
                        (**c).clone()
                    } else {
                        Code::new_constant(type_, val.clone())
                    }
                } else if let Some(rec) = name_to_rec(name) {
                    let val = code::LIBRARY.with(|lib| {
                        lib.structure_val(rec)
                            .expect("structure not in library")
                            .clone()
                    });
                    Code::new_constant(type_, val)
                } else {
                    cx.frame_def.var_index(name);
                    unreachable!()
                }
            }
            Expr::Let(_, decl_list, expr) => {
                let mut match_codes = Vec::new();
                // Declarations are sequential: each is compiled in the
                // scope of those before it, so that in
                // `let val x = 1 fun g y = x + y in g 5 end` the body of
                // `g` can see `x`.
                let mut cx1 = cx.clone();
                for d in decl_list {
                    let mut bindings = Vec::new();
                    self.compile_decl(
                        &cx1,
                        d,
                        None,
                        &HashSet::new(),
                        &mut match_codes,
                        bindings.as_mut(),
                        None,
                    );
                    cx1 = cx1.bind_all(&bindings);
                }
                let code = self.compile_expr(&cx1, Some(cx), expr);
                Code::new_let(&match_codes, code)
            }
            Expr::List(_, args) => {
                let codes = self.compile_arg_list(cx, args);
                Code::new_list(&codes)
            }
            Expr::Literal(type_, val) => {
                // Constant-fold a bare reference to a zero-argument
                // built-in (a nullary constructor or a constant like
                // `Math.pi`) to the underlying value, by invoking the
                // function's `Eager0` implementation. Non-zero-arg
                // built-ins and other literals pass through unchanged.
                if let Val::Fn(f) = val
                    && let Impl::EF0(ef0) = f.get_impl()
                {
                    // Session-bound zero-arg value (e.g. `Sys.file`).
                    // Evaluate at runtime so it sees the current
                    // session each time, rather than baking in a
                    // build-time placeholder.
                    return Code::NativeF0(ef0);
                }
                let val2 = match val {
                    Val::Fn(f) => match f.get_impl() {
                        Impl::E0(e0) => e0.apply(),
                        _ => val.clone(),
                    },
                    _ => val.clone(),
                };
                Code::new_constant(type_, val2.clone())
            }
            Expr::Ordinal(_) => {
                // 'ordinal' is the row counter written by OrdinalRowSink;
                // the slot was reserved by VarCollector when it saw this.
                let slot = cx.frame_def.var_index(ORDINAL_SLOT);
                Code::new_get_local(&cx.frame_def, slot)
            }
            Expr::Raise(_, e, span) => {
                let e_code = self.compile_expr(cx, None, e);
                Code::Raise(Box::new(e_code), span.clone())
            }
            Expr::RecordSelector(t, slot) => {
                let (record_type, _) = t.expect_fn();
                Code::new_nth(record_type, *slot)
            }
            Expr::Rel(_, _) => self.compile_rel(cx, expr),
            Expr::Tuple(type_, args) => {
                // The empty tuple is unit, and `{}` parses as one. A
                // pattern that matches `()` looks for `Val::Unit`, so an
                // empty tuple value would not match it, though both print
                // as "()".
                if args.is_empty()
                    && matches!(
                        type_.as_ref(),
                        Type::Primitive(PrimitiveType::Unit)
                    )
                {
                    Code::new_constant(
                        &Type::Primitive(PrimitiveType::Unit),
                        Val::Unit,
                    )
                } else {
                    let codes = self.compile_arg_list(cx, args);
                    Code::new_tuple(&codes)
                }
            }
        }
    }

    /// Creates a row sink factory from query steps.
    /// Matches Java's Compiler.createRowSinkFactory method.
    fn create_row_sink_factory(
        &mut self,
        cx: &Context,
        step_env: &StepEnv,
        steps: &[Step],
        element_type: &Type,
    ) -> RowSinkFactory {
        use crate::eval::row_sink::{
            BuildJoinRowSink, CollectRowSink, ComputeRowSink, ExceptRowSink,
            ExistsRowSink, GroupRowSink, IntersectRowSink, OrderRowSink,
            OrdinalFilterRowSink, OrdinalRowSink, ScanRowSink, SkipRowSink,
            TakeRowSink, UnionRowSink, UnorderRowSink, WhereRowSink,
            YieldRowSink,
        };

        if steps.is_empty() {
            // Terminal case: create CollectRowSink.
            let code = self.get_collection_code(cx, step_env, element_type);
            return RowSinkFactory::new(move || {
                Box::new(CollectRowSink::new(code.clone()))
            });
        }

        // Recursive case: process the first step and build the downstream
        // factory.
        let first_step = &steps[0];

        match &first_step.kind {
            // lint: sort until '#}' where '##StepKind::'
            StepKind::Compute(compute_expr) => {
                // Standalone compute step: evaluate expression once over all
                // rows and return a scalar (not a list).
                assert!(steps.len() == 1, "Compute must be the last step");

                let scan_slots: Vec<usize> = step_env
                    .bindings
                    .iter()
                    .filter_map(|b| cx.frame_def.try_var_index(&b.id.name))
                    .collect();

                // Set scan slots so Aggregate/MapElements knows
                // which frame slots to write element values into.
                let mut cx2 = cx.clone();
                cx2.compute_scan_slots = scan_slots.clone();
                let compute_code = self.compile_expr(&cx2, None, compute_expr);
                let elements_slot = cx.frame_def.try_var_index("elements");

                RowSinkFactory::new(move || {
                    Box::new(ComputeRowSink::new(
                        compute_code.clone(),
                        elements_slot,
                        scan_slots.clone(),
                    ))
                })
            }
            StepKind::Distinct => {
                // Distinct is equivalent to `group` on all current
                // bindings with no aggregate.
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );

                // Compute the frame slots for the current bindings.
                // Fall back to positional 0..N when binding names
                // are not in the frame.
                let mut slots: Vec<usize> = step_env
                    .bindings
                    .iter()
                    .filter_map(|b| cx.frame_def.try_var_index(&b.id.name))
                    .collect();
                if slots.is_empty() {
                    let n = step_env.bindings.len();
                    slots = (0..n).collect();
                }

                // Build key_code: read current row from frame slots.
                let key_code = if slots.len() == 1 {
                    Code::new_get_local(&cx.frame_def, slots[0])
                } else {
                    Code::new_tuple(
                        &slots
                            .iter()
                            .map(|&s| Code::new_get_local(&cx.frame_def, s))
                            .collect::<Vec<_>>(),
                    )
                };
                let key_slots = slots.clone();
                let key_is_record = slots.len() > 1;
                let scan_slots = slots;

                RowSinkFactory::new(move || {
                    Box::new(GroupRowSink::new(
                        key_code.clone(),
                        None, // no aggregate
                        None, // no elements slot
                        vec![],
                        false,
                        scan_slots.clone(),
                        key_slots.clone(),
                        key_is_record,
                        next_factory.create(),
                    ))
                })
            }
            StepKind::Except(distinct, exprs) => {
                // `except distinct` deduplicates the input before the
                // difference (`distinct(A) - B`); the sink handles this
                // directly, so no separate `distinct` step is inserted.
                let distinct = *distinct;
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );

                // Compile each except expression into code.
                let codes: Vec<Code> = exprs
                    .iter()
                    .map(|expr| self.compile_expr(cx, None, expr))
                    .collect();
                let op_elem = Self::set_op_element_type(exprs, element_type);
                let (slots, wrap) =
                    self.set_op_row_slots(cx, step_env, op_elem.as_ref());

                RowSinkFactory::new(move || {
                    Box::new(ExceptRowSink::new(
                        slots.clone(),
                        wrap,
                        distinct,
                        codes.clone(),
                        next_factory.create(),
                    ))
                })
            }
            StepKind::Exists => {
                // The Exists step creates an ExistsRowSink for short-circuit.
                assert_eq!(steps.len(), 1, "Exists must be the last step");
                RowSinkFactory::new(|| Box::new(ExistsRowSink::new()))
            }
            StepKind::Group(key_expr, aggregate_expr) => {
                // Group query: accumulate rows by key, evaluate aggregate.
                // Example: "from i in [1,2,3] group i" or
                // "from e in emps group e.deptno compute {c = count over ()}"

                // The next step processes the grouped results.
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );

                // Compile the group key expression.
                let key_code = self.compile_expr(cx, None, key_expr);

                // Determine the frame slots for each key field, and whether
                // the key value needs to be unpacked (record/tuple) or stored
                // directly (scalar).
                //
                // For groups with an aggregate, we need to write each key
                // field to its own named frame slot so that subsequent steps
                // (e.g. yield, order) can reference them by name.  For groups
                // without an aggregate (GROUP alone), the key tuple is stored
                // in slot 0 as a whole, matching the old behaviour.
                // Determine key slots by looking up field names in
                // the frame. Works the same with or without aggregate.
                let (key_slots, key_is_record): (Vec<usize>, bool) =
                    if let Expr::Identifier(_, name) = key_expr.as_ref() {
                        // `group d` where `d` is a single binding (whatever its
                        // type, e.g. a whole record): the key is that one binding,
                        // read and written at its own slot — not split into the
                        // record's fields (which, after a join, are not frame
                        // bindings and would otherwise resolve to the wrong slot).
                        let slot =
                            cx.frame_def.try_var_index(name).unwrap_or(0);
                        (vec![slot], false)
                    } else {
                        match key_expr.type_().as_ref() {
                            Type::Record(_, fields) if fields.is_empty() => {
                                (vec![], false)
                            }
                            Type::Primitive(PrimitiveType::Unit) => {
                                (vec![], false)
                            }
                            Type::Record(_, fields) => {
                                let slots: Vec<usize> = fields
                                    .keys()
                                    .filter_map(|label| {
                                        cx.frame_def
                                            .try_var_index(&label.to_string())
                                    })
                                    .collect();
                                if slots.len() == fields.len() {
                                    (slots, true)
                                } else {
                                    (vec![0], false)
                                }
                            }
                            _ => {
                                // Scalar or anonymous-tuple key: look up its named
                                // slot from the step env's first binding. An
                                // anonymous key — a scalar like `group x + y` or a
                                // tuple like `group (x + y, x - y)`, neither of
                                // which has field names to split into — is bound to
                                // the pseudo-field "current", whose slot is the
                                // primary element slot (as in get_collection_code),
                                // and the whole value is stored there.
                                if let Some(b) = first_step.env.bindings.first()
                                {
                                    let slot = if b.id.name == "current" {
                                        cx.frame_def.bound_vars.len()
                                    } else {
                                        cx.frame_def
                                            .try_var_index(&b.id.name)
                                            .unwrap_or(0)
                                    };
                                    (vec![slot], false)
                                } else {
                                    (vec![0], false)
                                }
                            }
                        }
                    };

                // An `ordinal` in a key or in an aggregate argument is the
                // position of the *input* row, so the counter must advance
                // once per row; wrapping the sink does that. Without it the
                // ordinal would stick at its initial value, collapsing every
                // row into one group.
                let agg_uses_ordinal =
                    aggregate_expr.as_ref().is_some_and(|a| a.uses_ordinal());
                let ordinal_slot =
                    if key_expr.uses_ordinal() || agg_uses_ordinal {
                        cx.frame_def.try_var_index(ORDINAL_SLOT)
                    } else {
                        None
                    };

                // Scan slot indices for row accumulation.
                let mut scan_slots: Vec<usize> = step_env
                    .bindings
                    .iter()
                    .filter_map(|b| cx.frame_def.try_var_index(&b.id.name))
                    .collect();

                // An aggregate argument is evaluated once the rows have been
                // collected into their groups, by which time the input row it
                // came from is no longer current. Accumulating the ordinal
                // alongside the scan variables keeps each row's position
                // available when its argument is finally evaluated.
                if agg_uses_ordinal
                    && let Some(slot) = ordinal_slot
                    && !scan_slots.contains(&slot)
                {
                    scan_slots.push(slot);
                }
                let scan_slots = scan_slots;

                // Compile aggregate expression and determine slot layout.
                let (
                    aggregate_code,
                    elements_slot,
                    agg_output_slots,
                    agg_is_record,
                ) = if let Some(agg_expr) = aggregate_expr {
                    let mut cx2 = cx.clone();
                    cx2.compute_scan_slots = scan_slots.clone();
                    let agg_code = self.compile_expr(&cx2, None, agg_expr);

                    // Slot where rows_val is written before aggregate eval.
                    let els = cx.frame_def.try_var_index("elements");

                    // Slots for aggregate output fields, in field order.
                    let (out_slots, is_record): (Vec<usize>, bool) =
                        if let Type::Record(_, fields) =
                            agg_expr.type_().as_ref()
                        {
                            (
                                fields
                                    .keys()
                                    .map(|label| {
                                        cx.frame_def
                                            .var_index(&label.to_string())
                                    })
                                    .collect(),
                                true,
                            )
                        } else {
                            // Scalar aggregate: look up the
                            // aggregate's implicit label by name.
                            let label = agg_expr
                                .implicit_label()
                                .unwrap_or_else(|| "agg".to_string());
                            let slot =
                                cx.frame_def.try_var_index(&label).unwrap_or(0);
                            (vec![slot], false)
                        };

                    (Some(agg_code), els, out_slots, is_record)
                } else {
                    (None, None, vec![], false)
                };

                RowSinkFactory::new(move || {
                    let group: Box<dyn RowSink> = Box::new(GroupRowSink::new(
                        key_code.clone(),
                        aggregate_code.clone(),
                        elements_slot,
                        agg_output_slots.clone(),
                        agg_is_record,
                        scan_slots.clone(),
                        key_slots.clone(),
                        key_is_record,
                        next_factory.create(),
                    ));
                    if let Some(slot) = ordinal_slot {
                        Box::new(OrdinalRowSink::new(slot, group))
                    } else {
                        group
                    }
                })
            }
            StepKind::Intersect(distinct, exprs) => {
                // `intersect distinct` deduplicates the input before the
                // intersection (`distinct(A) ∩ B`); the sink handles this
                // directly, so no separate `distinct` step is inserted.
                let distinct = *distinct;
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );

                // Compile each "intersect" expression into code.
                let codes: Vec<Code> = exprs
                    .iter()
                    .map(|expr| self.compile_expr(cx, None, expr))
                    .collect();
                let op_elem = Self::set_op_element_type(exprs, element_type);
                let (slots, wrap) =
                    self.set_op_row_slots(cx, step_env, op_elem.as_ref());

                RowSinkFactory::new(move || {
                    Box::new(IntersectRowSink::new(
                        slots.clone(),
                        wrap,
                        distinct,
                        codes.clone(),
                        next_factory.create(),
                    ))
                })
            }
            StepKind::Order(expr) => {
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );

                // Compile the order expression.
                let order_code = self.compile_expr(cx, None, expr);

                // Compute the actual frame slot indices for each active
                // binding. After a 'yield', named fields may occupy slots
                // beyond index 0, so we cannot assume 0..slot_count.
                // "current" is special: it is not a named frame variable,
                // but lives at bound_vars.len() (the first local slot).
                let binding_slots: Vec<usize> = step_env
                    .bindings
                    .iter()
                    .map(|b| {
                        if b.id.name == "current" {
                            cx.frame_def.bound_vars.len()
                        } else {
                            cx.frame_def.var_index(&b.id.name)
                        }
                    })
                    .collect();

                // Create a comparator for the order expression's type.
                let expr_type = expr.type_();
                let comparator = comparator_for(&expr_type);

                RowSinkFactory::new(move || {
                    Box::new(OrderRowSink::new(
                        order_code.clone(),
                        comparator.clone(),
                        binding_slots.clone(),
                        next_factory.create(),
                    ))
                })
            }
            StepKind::Scan(pat, expr, cond) => {
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );
                let pat_code = self.compile_pat(cx, pat);
                // The resolver's post-expander
                // `check_unbounded_extents` catches residual
                // `Scan(_, Expr::Extent, _)` in concrete queries
                // and surfaces them as compile-time errors. It
                // skips function bodies, where Extents may be
                // grounded later by call-site inlining; the
                // runtime fallback below catches the rare case
                // where a function with an ungrounded body Extent
                // is actually invoked.
                let expr_code = if let Expr::Extent(_, span, _) = expr.as_ref()
                {
                    let name = match pat.as_ref() {
                        Pat::Identifier(_, n) => n.clone(),
                        _ => "_".to_string(),
                    };
                    Code::RaiseIllegalArgument(
                        format!("pattern '{}' is not grounded", name),
                        span.clone(),
                    )
                } else {
                    self.compile_expr(cx, None, expr)
                };
                let condition_code = if let Some(condition_expr) = cond {
                    self.compile_expr(cx, None, condition_expr)
                } else {
                    Code::new_constant(
                        &Type::Primitive(PrimitiveType::Bool),
                        Val::Bool(true),
                    )
                };

                // When the scan's collection expression references
                // 'ordinal' (a lateral scan whose source depends on the
                // input row's position, e.g. the lowering of 'yieldAll'),
                // wrap the sink with an OrdinalRowSink so the counter is
                // written into the frame slot before the collection
                // expression is evaluated for each incoming row.
                let ordinal_slot = if expr.uses_ordinal() {
                    cx.frame_def.try_var_index(ORDINAL_SLOT)
                } else {
                    None
                };

                // The frame slots and names this scan's pattern binds (the
                // "source" or "right" fields of a join).
                let mut source_slots: Vec<usize> = Vec::new();
                let mut source_names: HashSet<String> = HashSet::new();
                pat.for_each_id_pat(&mut |(_, name)| {
                    source_names.insert(name.to_string());
                    if let Some(slot) = cx.frame_def.try_var_index(name) {
                        source_slots.push(slot);
                    }
                });

                let join_type = first_step.join_type;
                if join_type == JoinType::Right || join_type == JoinType::Full {
                    // `right`/`full join`: the source is independent of the
                    // input row and is materialized once. The "left" (input)
                    // fields are every binding in scope except this scan's own.
                    let left_slots: Vec<usize> = first_step
                        .env
                        .bindings
                        .iter()
                        .filter(|b| !source_names.contains(&b.id.name))
                        .filter_map(|b| cx.frame_def.try_var_index(&b.id.name))
                        .collect();
                    let optional_source = join_type == JoinType::Full;
                    let full_join = join_type == JoinType::Full;
                    return RowSinkFactory::new(move || {
                        Box::new(BuildJoinRowSink::new(
                            pat_code.clone(),
                            expr_code.clone(),
                            condition_code.clone(),
                            next_factory.create(),
                            left_slots.clone(),
                            source_slots.clone(),
                            optional_source,
                            full_join,
                        ))
                    });
                }

                // For a `left join`, the source fields are wrapped in `SOME` on
                // a match and set to `NONE` when an input row matches nothing.
                let optional_slots: Vec<usize> = if join_type == JoinType::Left
                {
                    source_slots
                } else {
                    Vec::new()
                };

                // An `ordinal` in the condition counts candidate pairs, so
                // the scan supplies it; one in the collection expression
                // counts the rows arriving here, and is supplied above.
                let condition_ordinal_slot = if first_step
                    .kind
                    .condition()
                    .is_some_and(Expr::uses_ordinal)
                {
                    cx.frame_def.try_var_index(ORDINAL_SLOT)
                } else {
                    None
                };

                RowSinkFactory::new(move || {
                    let scan: Box<dyn RowSink> =
                        Box::new(ScanRowSink::new_with_join(
                            pat_code.clone(),
                            expr_code.clone(),
                            condition_code.clone(),
                            next_factory.create(),
                            optional_slots.clone(),
                            condition_ordinal_slot,
                        ));
                    if let Some(slot) = ordinal_slot {
                        Box::new(OrdinalRowSink::new(slot, scan))
                    } else {
                        scan
                    }
                })
            }
            StepKind::Skip(expr) => {
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );
                let skip_code = self.compile_expr(cx, None, expr);
                RowSinkFactory::new(move || {
                    Box::new(SkipRowSink::new(
                        skip_code.clone(),
                        next_factory.create(),
                    ))
                })
            }
            StepKind::Take(expr) => {
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );
                let take_code = self.compile_expr(cx, None, expr);
                RowSinkFactory::new(move || {
                    Box::new(TakeRowSink::new(
                        take_code.clone(),
                        next_factory.create(),
                    ))
                })
            }
            StepKind::Union(distinct, exprs) => {
                // Translate "union-distinct" as if it were ordinary "union"
                // followed by "distinct". (We could also make the inputs
                // distinct.)
                let downstream_steps = if *distinct {
                    // Create a Distinct step and append remaining steps.
                    let mut new_steps = vec![Step::new(
                        StepKind::Distinct,
                        first_step.env.clone(),
                    )];
                    new_steps.extend_from_slice(&steps[1..]);
                    new_steps
                } else {
                    steps[1..].to_vec()
                };

                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &downstream_steps,
                    element_type,
                );

                // Compile each union expression into code.
                let codes: Vec<Code> = exprs
                    .iter()
                    .map(|expr| self.compile_expr(cx, None, expr))
                    .collect();
                let op_elem = Self::set_op_element_type(exprs, element_type);
                let (slots, wrap) =
                    self.set_op_row_slots(cx, step_env, op_elem.as_ref());

                RowSinkFactory::new(move || {
                    Box::new(UnionRowSink::new(
                        slots.clone(),
                        wrap,
                        codes.clone(),
                        next_factory.create(),
                    ))
                })
            }
            StepKind::Unorder => {
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );
                RowSinkFactory::new(move || {
                    Box::new(UnorderRowSink::new(next_factory.create()))
                })
            }
            StepKind::Where(expr) => {
                let next_factory = self.create_row_sink_factory(
                    cx,
                    &first_step.env,
                    &steps[1..],
                    element_type,
                );
                let filter_code = self.compile_expr(cx, None, expr);

                let ordinal_slot = if expr.uses_ordinal() {
                    cx.frame_def.try_var_index(ORDINAL_SLOT)
                } else {
                    None
                };

                // When 'ordinal' is a yielded field (present in step_env
                // bindings), we need to preserve its value across the
                // counter increment so downstream sinks (e.g.
                // CollectRowSink) still see the original field value.
                let ordinal_is_field = ordinal_slot.is_some()
                    && step_env
                        .bindings
                        .iter()
                        .any(|b| b.id.name == ORDINAL_SLOT);

                RowSinkFactory::new(move || {
                    if let Some(slot) = ordinal_slot {
                        Box::new(OrdinalFilterRowSink::new(
                            slot,
                            filter_code.clone(),
                            next_factory.create(),
                            ordinal_is_field,
                        ))
                    } else {
                        Box::new(WhereRowSink::new(
                            filter_code.clone(),
                            next_factory.create(),
                        ))
                    }
                })
            }
            StepKind::Yield(expr) => {
                let yield_code = self.compile_expr(cx, None, expr);
                if steps.len() == 1 {
                    // Terminal yield: collect results, optionally wrapped
                    // with OrdinalRowSink when yield uses 'ordinal'.
                    let ordinal_slot = if expr.uses_ordinal() {
                        cx.frame_def.try_var_index(ORDINAL_SLOT)
                    } else {
                        None
                    };
                    RowSinkFactory::new(move || {
                        let collect: Box<dyn RowSink> =
                            Box::new(CollectRowSink::new(yield_code.clone()));
                        if let Some(slot) = ordinal_slot {
                            Box::new(OrdinalRowSink::new(slot, collect))
                        } else {
                            collect
                        }
                    })
                } else {
                    // Non-terminal yield: bind the yielded value to frame
                    // slots so downstream steps can reference the variables.
                    let next_factory = self.create_row_sink_factory(
                        cx,
                        &first_step.env,
                        &steps[1..],
                        element_type,
                    );
                    let yield_type = expr.type_().clone();

                    // If the yield expression references 'ordinal', wrap with
                    // OrdinalRowSink so the counter is written into the frame
                    // slot before the yield expression captures it.
                    let ordinal_slot = if expr.uses_ordinal() {
                        cx.frame_def.try_var_index(ORDINAL_SLOT)
                    } else {
                        None
                    };

                    // A record yield scatters its fields into their own frame
                    // slots only when the record's fields match the step's
                    // output bindings by name *and* type. A row binder
                    // ('yield r = {..}') produces a single atom binding whose
                    // whole row is written to the binder's slot instead; if
                    // the binder's name equals the record's sole field name,
                    // only the type tells the two apart.
                    let record_scatter = core::Binding::matches_fields(
                        &first_step.env.bindings,
                        yield_type.as_ref(),
                    );

                    let yield_factory = if record_scatter {
                        // Record yield: unpack each field into its own slot.
                        let Type::Record(_, fields) = yield_type.as_ref()
                        else {
                            unreachable!()
                        };
                        let field_slots: Vec<usize> = fields
                            .keys()
                            .filter_map(|label| {
                                if let Label::String(name) = label {
                                    Some(cx.frame_def.var_index(name))
                                } else {
                                    None
                                }
                            })
                            .collect();
                        RowSinkFactory::new(move || {
                            Box::new(YieldRowSink::new_record(
                                yield_code.clone(),
                                field_slots.clone(),
                                next_factory.create(),
                            ))
                        })
                    } else {
                        // Scalar yield, or a row binder over a record: write
                        // the whole value to the current slot (slot 0 past
                        // bound vars) and to the output binding's named slot.
                        // For an atom binding (scalar yield or binder) that is
                        // the binding's name -- e.g. 'yield e.deptno' also
                        // writes the 'deptno' slot for 'where deptno > 10',
                        // and 'yield r = e' writes the 'r' slot; otherwise
                        // fall back to the expression's implicit label.
                        let current_slot = cx.frame_def.bound_vars.len();
                        let label = if first_step.env.bindings.len() == 1
                            && first_step.env.bindings[0].id.name != "current"
                        {
                            Some(first_step.env.bindings[0].id.name.clone())
                        } else {
                            expr.implicit_label()
                        };
                        let label_slot = label
                            .and_then(|l| cx.frame_def.try_var_index(&l))
                            .filter(|s| *s != current_slot);
                        RowSinkFactory::new(move || {
                            Box::new(YieldRowSink::new_scalar(
                                yield_code.clone(),
                                current_slot,
                                label_slot,
                                next_factory.create(),
                            ))
                        })
                    };

                    if let Some(slot) = ordinal_slot {
                        RowSinkFactory::new(move || {
                            Box::new(OrdinalRowSink::new(
                                slot,
                                yield_factory.create(),
                            ))
                        })
                    } else {
                        yield_factory
                    }
                }
            }
        }
    }

    /// The element type a set step (`except`/`intersect`/`union`) operates on:
    /// the element type of its operand collections, which is the type of one
    /// row at this step. This differs from the query's final element type when
    /// the set step is not the last (e.g. `… except … group …`), so it must be
    /// derived from the operand rather than passed down from the query.
    fn set_op_element_type(exprs: &[Expr], fallback: &Type) -> Rc<Type> {
        match exprs.first().map(Expr::type_) {
            Some(t) => match t.as_ref() {
                Type::List(elem) | Type::Bag(elem) => elem.clone(),
                Type::Data(name, args) if name == "bag" && !args.is_empty() => {
                    args[0].clone()
                }
                _ => Rc::new(fallback.clone()),
            },
            None => Rc::new(fallback.clone()),
        }
    }

    /// Gets the code for collecting bound variables.
    /// Returns the frame slots that hold a set-operation step's row, in the
    /// canonical (field-name-sorted) order used to build the collection
    /// element, plus whether those slots' values are wrapped in a single
    /// record/tuple value (`Val::List`).
    ///
    /// A set step (`except`/`intersect`/`union`) compares its row against the
    /// elements of its argument collections, which are whole record/tuple
    /// values in field-name order. The row's bindings may sit at arbitrary
    /// frame slots (e.g. after a `yield` the original scan variable still
    /// occupies slot 0) and in binding order rather than field order, so the
    /// row must be read from — and written back to — these specific slots.
    /// Mirrors [`Self::get_collection_code`].
    fn set_op_row_slots(
        &self,
        cx: &Context,
        step_env: &StepEnv,
        element_type: &Type,
    ) -> (Vec<usize>, bool) {
        let mut field_names: Vec<String> = step_env
            .bindings
            .iter()
            .map(|b| b.id.name.clone())
            .collect();
        field_names.sort();

        // An alias names a type and does not change it: a binding of
        // `int` is the element of a `nat list`.
        if field_names.len() == 1
            && alias_of(&step_env.bindings[0].type_, element_type)
        {
            let name = &field_names[0];
            let slot = if name == "current" {
                cx.frame_def.bound_vars.len()
            } else {
                cx.frame_def.var_index(name)
            };
            (vec![slot], false)
        } else {
            let slots = field_names
                .iter()
                .map(|name| cx.frame_def.var_index(name))
                .collect();
            (slots, true)
        }
    }

    fn get_collection_code(
        &mut self,
        cx: &Context,
        step_env: &StepEnv,
        element_type: &Type,
    ) -> Code {
        if step_env.bindings.is_empty() {
            // No bindings - return unit.
            return Code::new_constant(
                &Type::Primitive(PrimitiveType::Unit),
                Val::Unit,
            );
        }

        // Collect field names sorted alphabetically (like Java).
        let mut field_names: Vec<String> = step_env
            .bindings
            .iter()
            .map(|b| b.id.name.clone())
            .collect();
        field_names.sort();

        // An alias names a type and does not change it: a binding of
        // `int` is the element of a `nat list`.
        if field_names.len() == 1
            && alias_of(&step_env.bindings[0].type_, element_type)
        {
            // Single binding matching the element type - just get that
            // variable.
            let name = &field_names[0];
            // "current" is not a named frame slot; it refers to the primary
            // element at index bound_vars.len() (i.e., the first local var).
            let slot = if name == "current" {
                cx.frame_def.bound_vars.len()
            } else {
                cx.frame_def.var_index(name)
            };
            Code::new_get_local(&cx.frame_def, slot)
        } else {
            // Multiple bindings or type mismatch - create a tuple.
            let codes: Vec<Code> = field_names
                .iter()
                .map(|name| {
                    let slot = cx.frame_def.var_index(name);
                    Code::new_get_local(&cx.frame_def, slot)
                })
                .collect();
            Code::Tuple(codes)
        }
    }

    fn create_link(&mut self, name: &str) -> Code {
        let i = self.link_table.reserve(name);
        Code::new_link(i, name)
    }

    /// Converts a value declaration into a function whose argument is the
    /// evaluation environment.
    ///
    /// For example, the following declaration references `Foo.bar` from the
    /// environment.
    ///
    /// ```sml
    /// val x = Foo.bar + 2;
    /// ```
    ///
    /// It is converted to
    ///
    /// ```sml
    /// val x = fn {bar: int} => bar + 2;
    /// ```
    ///
    /// If an expression reads nothing from the environment, it still becomes
    /// a function, but the argument is `()`, of type `unit`.
    fn lift_decl(decl: &Decl) -> Decl {
        match decl {
            Decl::NonRecVal(val_bind) => {
                // Convert 'val p = e' to 'val p = fn arg => e'.
                let val_bind2 = Self::lift_val_bind(val_bind);
                Decl::NonRecVal(Box::new(val_bind2))
            }
            Decl::RecVal(val_binds) => {
                // Convert 'val p1 = e1 and p2 = e2'
                // to 'val p1 = fn arg => e1 and p2 = fn arg => e2'.
                let mut val_binds2 = Vec::new();
                for val_bind in val_binds {
                    val_binds2.push(Self::lift_val_bind(val_bind));
                }
                Decl::RecVal(val_binds2)
            }
            _ => decl.clone(),
        }
    }

    fn lift_val_bind(val_bind: &ValBind) -> ValBind {
        let pat2 = val_bind.pat.clone();
        let t2 = val_bind.t.clone();
        let param_type = UNIT_TYPE;
        let result_type = val_bind.expr.type_().clone();
        let fn_type = Type::Fn(Rc::new(param_type), result_type);
        let match_ = Match {
            pat: Pat::Literal(Rc::new(UNIT_TYPE), Val::Unit),
            expr: val_bind.expr.clone(),
        };
        // The lift wraps the original expression as 'fn () => expr'.
        // Use the val binding's source span as the synthetic Fn's span,
        // so a Match exception raised at runtime points back to the
        // user's source.
        let synth_span =
            val_bind.span.clone().unwrap_or_else(|| Span::new("stdIn"));
        let expr2 = Expr::Fn(Rc::new(fn_type), vec![match_], synth_span);
        ValBind {
            pat: pat2,
            t: t2,
            expr: expr2,
            overload_pat: val_bind.overload_pat.clone(),
            span: val_bind.span.clone(),
        }
    }
}

/// Something that needs to happen when a declaration is evaluated.
///
/// Usually involves placing a type or value into the bindings that will
/// make up the environment in which the next statement will be executed and
/// printing some text on the screen.
trait Action {
    fn apply(&self, r: &mut EvalEnv, f: &mut Frame);
}

// Simple action implementation
struct ValDeclAction {
    code: Arc<Code>,
    pat: Pat,
    /// For an instance of an overload, the name it is also bound under,
    /// which a call that chose it refers to. It is not printed.
    inst_name: Option<String>,
    /// Source span of the val binding (pattern + expression). Used to
    /// report the location of a 'Bind' exception when the pattern fails
    /// to match the value at run time.
    span: Option<Span>,
    /// Whether the value is that of a query, which is a list even if it
    /// is a relation.
    wrap: bool,
    /// Constructor argument types for the pretty printer.
    constructor_arg_types: HashMap<String, Type>,
    /// Datatype constructor names for the pretty printer.
    datatype_constructors: HashMap<String, Vec<String>>,
}

impl Action for ValDeclAction {
    fn apply(&self, r: &mut EvalEnv, f: &mut Frame) {
        // self.code is a function with unit argument.
        self.code.assert_supports_eval_mode(&EvalMode::EagerV1);
        r.emit_effect(Effect::EmitCode(self.code.clone()));
        match self.code.eval_f1(r, f, &Val::Unit) {
            Err(e) => {
                r.emit_effect(Effect::EmitLine(e.to_string()));
                r.emit_effect(Effect::DeclFailed);
            }
            Ok(o) => {
                let o = match o {
                    Val::Relation(relation) if self.wrap => {
                        Val::List(Rc::clone(relation.rows()))
                    }
                    o => o,
                };
                let config = effective_config(r);
                let pretty = Self::get_pretty(
                    &config,
                    &self.constructor_arg_types,
                    &self.datatype_constructors,
                );
                // Collect bindings into a buffer first; we will only emit
                // them if the pattern matches the value (otherwise we
                // raise the 'Bind' exception).
                let mut emits: Vec<(Box<Pat>, Val)> = Vec::new();
                let matched = self.pat.bind_recurse(&o, &mut |p2, v2| {
                    emits.push((p2, v2.clone()));
                });
                if !matched {
                    // Format identically to MorelError::Runtime so that
                    // every nonexhaustive-pattern failure (whether from
                    // a 'val' decl, a function application, or a 'case'
                    // expression) has the same shape.
                    let loc =
                        self.span.clone().unwrap_or_else(|| Span::new("stdIn"));
                    let err = MorelError::Runtime(BuiltInExn::Bind, loc);
                    r.emit_effect(Effect::EmitLine(err.to_string()));
                    r.emit_effect(Effect::DeclFailed);
                    return;
                }
                for (p2, v2) in emits {
                    // Emit a line 'val <name> = <value> : <type>'. The
                    // pretty-printer ensures that the value is formatted
                    // correctly for its type, and lines are correctly wrapped
                    // and indented per the shell configuration.
                    let mut line = String::new();
                    let id = p2.name().unwrap();
                    let typed_val =
                        Val::new_typed(&id, v2.clone(), &p2.type_());
                    let _ = pretty.pretty(&mut line, &p2.type_(), &typed_val);

                    let binding =
                        Binding::of_name_value(id.as_str(), &Some(v2.clone()));
                    r.emit_effect(Effect::AddBinding(binding));
                    r.emit_effect(Effect::EmitLine(line));
                    if let Some(inst_name) = &self.inst_name {
                        r.emit_effect(Effect::AddBinding(
                            Binding::of_name_value(
                                inst_name,
                                &Some(v2.clone()),
                            ),
                        ));
                    }
                }
            }
        }
    }
}

/// Returns the shell's configuration with the print properties that
/// this statement has set or unset so far, whose effects are applied
/// only after it finishes. As in morel-java, `Sys.set ("printDepth", 0)`
/// prints its own result with the new setting.
fn effective_config(r: &EvalEnv) -> ShellConfig {
    let mut config = r.shell.config.clone();
    for effect in r.pending_effects() {
        let (name, value) = match effect {
            Effect::SetShellProp(name, val, _) => (name, Some(val)),
            Effect::UnsetShellProp(name) => (name, None),
            _ => continue,
        };
        let field = match Prop::lookup(name) {
            Some(Prop::LineWidth) => &mut config.line_width,
            Some(Prop::PrintDepth) => &mut config.print_depth,
            Some(Prop::PrintLength) => &mut config.print_length,
            Some(Prop::RawStrings) => &mut config.raw_strings,
            Some(Prop::StringDepth) => &mut config.string_depth,
            _ => continue,
        };
        *field = match value {
            None => None,
            // NONE means no limit, which these fields write as -1.
            Some(Val::Unit) => Some(-1),
            Some(Val::Some(v)) => v.maybe_int().or(*field),
            Some(v) => v.maybe_int().or(*field),
        };
    }
    config
}

impl ValDeclAction {
    fn get_pretty(
        shell_config: &ShellConfig,
        constructor_arg_types: &HashMap<String, Type>,
        datatype_constructors: &HashMap<String, Vec<String>>,
    ) -> Pretty {
        Pretty::new(
            shell_config
                .line_width
                .unwrap_or_else(|| Prop::LineWidth.default_value().as_int()),
            shell_config
                .output
                .unwrap_or_else(|| Prop::Output.default_value().as_output()),
            shell_config
                .print_length
                .unwrap_or_else(|| Prop::PrintLength.default_value().as_int()),
            shell_config
                .print_depth
                .unwrap_or_else(|| Prop::PrintDepth.default_value().as_int()),
            shell_config
                .string_depth
                .unwrap_or_else(|| Prop::StringDepth.default_value().as_int()),
            // Unset (the default) disables folding; `tabular` treats < 1 as
            // disabled.
            shell_config.string_fold.unwrap_or(0),
            shell_config
                .raw_strings
                .unwrap_or_else(|| Prop::RawStrings.default_value().as_int()),
            constructor_arg_types.clone(),
            datatype_constructors.clone(),
        )
    }
}

/// Action emitted for a `type alias = body` declaration. At evaluation
/// time it just emits the line 'type alias = body' (no value is bound;
/// the alias has already been registered in the type-resolver).
/// Action emitted for an `over` declaration.
struct OverDeclAction {
    name: String,
}

impl Action for OverDeclAction {
    fn apply(&self, r: &mut EvalEnv, _f: &mut Frame) {
        r.emit_effect(Effect::EmitLine(format!("over {}", self.name)));
    }
}

struct TypeDeclAction {
    type_vars: Vec<String>,
    name: String,
    type_: Type,
    checks: Checks,
}

impl Action for TypeDeclAction {
    fn apply(&self, r: &mut EvalEnv, _f: &mut Frame) {
        // An alias with parameters is written with them, as it was
        // declared: `type 'a my_list = 'a list`.
        let head = match self.type_vars.len() {
            0 => self.name.clone(),
            1 => format!("{} {}", self.type_vars[0], self.name),
            _ => format!("({}) {}", self.type_vars.join(", "), self.name),
        };
        r.emit_effect(Effect::EmitLine(format!(
            "type {} = {}{}",
            head, self.type_, self.checks
        )));
    }
}

/// Action emitted for a `datatype` declaration. At evaluation
/// time it emits one line per datatype bind:
/// `datatype 'a tree = Empty | Node of 'a tree * 'a * 'a tree`.
struct DatatypeDeclAction {
    datatype_bind: DatatypeBind,
}

impl Action for DatatypeDeclAction {
    fn apply(&self, r: &mut EvalEnv, _f: &mut Frame) {
        let db = &self.datatype_bind;
        let type_vars = if db.type_vars.is_empty() {
            String::new()
        } else {
            let vars: Vec<String> = (0..db.type_vars.len())
                .map(|i| format!("'{}", (b'a' + i as u8) as char))
                .collect();
            if vars.len() == 1 {
                format!("{} ", vars[0])
            } else {
                format!("({}) ", vars.join(","))
            }
        };
        let cons: Vec<String> = db
            .constructors
            .iter()
            .map(|c| {
                if let Some(t) = &c.type_ {
                    format!("{} of {}", c.name, t)
                } else {
                    c.name.clone()
                }
            })
            .collect();
        let single_line =
            format!("datatype {}{} = {}", type_vars, db.name, cons.join(" | "));
        let line_width = r
            .shell
            .config
            .line_width
            .unwrap_or_else(|| Prop::LineWidth.default_value().as_int());
        let line = if line_width >= 0 && single_line.len() > line_width as usize
        {
            // Wrap to one constructor per line, in the style of SML/NJ.
            let mut out = format!("datatype {}{}", type_vars, db.name);
            for (i, con) in cons.iter().enumerate() {
                out.push_str(if i == 0 { "\n  = " } else { "\n  | " });
                out.push_str(con);
            }
            out
        } else {
            single_line
        };
        r.emit_effect(Effect::EmitLine(line));

        // Register each constructor as a runtime binding. The
        // user-defined tag is the constructor's 0-based position
        // within the datatype declaration.
        for (tag, con) in db.constructors.iter().enumerate() {
            let val = constructor_val(tag, con.type_.is_some());
            r.emit_effect(Effect::AddBinding(Binding::of_name_value(
                &con.name,
                &Some(val),
            )));
        }
    }
}

/// The value of a datatype's constructor: for one that carries a value,
/// code that wraps its argument in `Val::Constructor(tag, arg)`; for a
/// nullary one, the tagged value.
fn constructor_val(tag: usize, carries_value: bool) -> Val {
    if carries_value {
        Val::Code(Arc::new(Code::ConstructorWrap(tag)))
    } else {
        Val::Constructor(tag, Box::new(Val::Unit))
    }
}

/// Compilation context.
#[derive(Clone)]
pub struct Context {
    env: Environment,

    /// Definition of the current stack frame.
    frame_def: Arc<FrameDef>,

    /// Scan slot indices for the current compute step's scan
    /// bindings. Used by Aggregate/MapElements to know which
    /// frame slots to write element values into.
    compute_scan_slots: Vec<usize>,
}

impl Context {
    pub fn new(env: Environment) -> Self {
        Self {
            env,
            frame_def: Arc::new(FrameDef::new(&[], &[])),
            compute_scan_slots: vec![0],
        }
    }

    pub fn bind_all(&self, bindings: &[Binding]) -> Self {
        Self {
            env: self.env.bind_all(bindings),
            frame_def: self.frame_def.clone(),
            compute_scan_slots: self.compute_scan_slots.clone(),
        }
    }

    /// Creates a context with a new frame. The frame has space for a new set of
    /// variables.
    ///
    /// This function is called when we start generating code for a function
    /// (`fn`). Space is needed for the function parameters, all the values
    /// bound by the patterns, and by values declared within the body of a
    /// function.
    ///
    /// For example, consider the following function declaration:
    ///
    /// ```sml
    /// fun tree_size EMPTY = 0
    ///   | tree_size LEAF n = 1
    ///   | tree_size NODE (left, right) =
    ///     let
    ///        val left_size = tree_size left
    ///        and right_size = tree_size right
    ///     in
    ///       left_size + right_size
    ///     end
    /// ```
    ///
    /// It desugars to a function value:
    ///
    /// ```sml
    /// val rec tree_size =
    ///   fn EMPTY => 0
    ///    | LEAF n => 1
    ///    | tree_size NODE (left, right) =>
    ///      let
    ///        val left_size = tree_size left
    ///        and right_size = tree_size right
    ///      in
    ///        left_size + right_size
    ///      end;
    /// ```
    ///
    /// The variables are [`n`, `left`, `right`, `left_size`, `right_size`].
    /// (Yes, some of those can be inlined or removed, and some variables
    /// could occupy the same slot. But let's not consider optimizations here.)
    pub(crate) fn with_frame(&self, frame_def: Arc<FrameDef>) -> Self {
        Context {
            env: self.env.clone(),
            frame_def,
            compute_scan_slots: vec![0],
        }
    }
}

pub trait CompiledStatement {
    /// Evaluates the compiled statement, collecting effects instead of
    /// mutating state.
    fn eval(
        &self,
        session: &Session,
        shell: &Kernel,
        _env: &Environment,
        effects: &mut Vec<Effect>,
        type_map: &TypeMap,
    );
}

struct CompiledStatementImpl {
    actions: Vec<Box<dyn Action>>,
}

impl CompiledStatement for CompiledStatementImpl {
    fn eval(
        &self,
        session: &Session,
        shell: &Kernel,
        _env: &Environment,
        effects: &mut Vec<Effect>,
        _type_map: &TypeMap,
    ) {
        // Recursive `Code::Link` references resolve through the
        // shell-wide [`LinkTable`], so the per-statement link
        // vector that used to be threaded through `EvalEnv` is
        // gone — `EvalEnv::new` now needs only the shell.
        let mut eval_env = EvalEnv::new(session, shell, effects);
        let mut vals = vec![];
        let mut frame = Frame {
            vals: &mut vals,
            frame_def: None,
        };
        for action in &self.actions {
            action.apply(&mut eval_env, &mut frame);
        }
    }
}

/// Which checking operator a built-in is, if it is one.
fn check_kind(f: BuiltInFunction) -> Option<code::CheckKind> {
    match f {
        BuiltInFunction::ZAttempt => Some(code::CheckKind::Attempt),
        BuiltInFunction::ZCheck => Some(code::CheckKind::Check),
        BuiltInFunction::ZRequire => Some(code::CheckKind::Require),
        _ => None,
    }
}

/// Returns whether two types are the same but for the aliases they name.
fn alias_of(a: &Rc<Type>, b: &Type) -> bool {
    a.as_ref() == b || unaliased(a) == unaliased(&Rc::new(b.clone()))
}
