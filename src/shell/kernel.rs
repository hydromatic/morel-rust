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

#![allow(clippy::derivable_impls)]
#![allow(clippy::to_string_in_format_args)]
#![allow(clippy::unnecessary_unwrap)]
#![allow(clippy::useless_format)]
#![allow(clippy::redundant_closure)]

use crate::compile::core::{self, Decl, Expr};
use crate::compile::library::{
    BuiltInExn, BuiltInFunction, name_to_fn, name_to_rec,
};
use crate::compile::progressive_widen;
use crate::compile::resolver;
use crate::compile::span::Span;
use crate::compile::type_env::Binding;
use crate::compile::type_resolver::Resolved;
use crate::compile::types::{Label, PrimitiveType, Type};
use crate::compile::{compiler, inliner, rel_lowerer, rel_rules};
use crate::eval::big_int::BigInt;
use crate::eval::code::Effect;
use crate::eval::link_table::LinkTable;
use crate::eval::session::Config as SessionConfig;
use crate::eval::session::Session;
use crate::eval::val::{Relation, Val};
use crate::shell::ShellResult;
use crate::shell::config::Config;
use crate::shell::error::Error;
use crate::shell::prop::{Check, Mode, Output, Prop, PropVal};
use crate::shell::statement::is_complete;
use crate::shell::utils::strip_prefix;
use crate::syntax::ast::{DeclKind, ExprKind, Statement};
use crate::syntax::parser;
use std::cell::{Ref, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::env::current_dir;
use std::fmt::{self, Debug, Display, Formatter};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Counts the number of leading comment or blank lines in a Morel source
/// string.  Matches the line offset computed by morel-java's `parser.zero()`
/// (which sets `lineOffset = beginLine - 1` where `beginLine` is the line of
/// the first non-comment token).
///
/// Morel has two comment forms:
/// Returns true if `decl` is a top-level call to `Sys.plan` or
/// `Sys.planEx`. Used to skip storing the previous command's plan when
/// the user is asking about it; otherwise the stored plan would always
/// just be the most recent `Sys.plan*` call itself.
/// The error for a value an enumerated property cannot take. The
/// property's `FromStr` supplies the values it will take; naming the
/// property is the caller's job, since only the caller knows which one
/// is being set.
fn one_of(prop: &str, values: &str) -> String {
    format!("value for property '{}' must be one of: {}", prop, values)
}

/// The message for a value whose type a property will not take. Names the
/// property and the Morel type it takes, conditions included; it names
/// neither the value it rejected nor any Rust type.
fn wrong_type(prop: Prop) -> String {
    format!(
        "value for property '{}' must have type '{}'",
        prop.camel_name(),
        prop.prop_type().name
    )
}

/// Converts `val` to the `bool` that `prop` takes.
fn expect_bool(prop: Prop, val: &Val) -> Result<bool, String> {
    val.maybe_bool().ok_or_else(|| wrong_type(prop))
}

/// Converts `val` to the file name that `prop` takes. A file name is
/// written as a string, but the property's type is "file".
fn expect_file(prop: Prop, val: &Val) -> Result<String, String> {
    val.maybe_string().ok_or_else(|| wrong_type(prop))
}

/// Converts `val` to the `int` that `prop` takes.
fn expect_int(prop: Prop, val: &Val) -> Result<i32, String> {
    val.maybe_int().ok_or_else(|| wrong_type(prop))
}

/// Converts `val` to the `string` that `prop` takes.
fn expect_string(prop: Prop, val: &Val) -> Result<String, String> {
    val.maybe_string().ok_or_else(|| wrong_type(prop))
}

/// Reads the argument of `Sys.set` against a property's type.
///
/// A property of option type takes `SOME v` or `NONE`, and takes a bare
/// `v` as `SOME v`, so that a call written before the property became an
/// option still says what it said. A property that is not an option takes
/// the value alone, and refuses `NONE`: there is nothing for it to mean.
///
/// `Ok(None)` is `NONE`.
fn unwrap_option(prop: Prop, val: &Val) -> Result<Option<Val>, String> {
    let option = prop.prop_type().option;
    match val {
        Val::Unit if option => Ok(None),
        Val::Some(inner) if option => Ok(Some(inner.as_ref().clone())),
        Val::Unit | Val::Some(_) => Err(wrong_type(prop)),
        _ => Ok(Some(val.clone())),
    }
}

/// Returns whether `val` satisfies the condition that `prop`'s type
/// checks. A value of the wrong shape satisfies nothing, so a value the
/// condition cannot even be applied to is refused by the same message
/// that names the condition.
fn checks(prop: Prop, val: &Val) -> bool {
    match prop.prop_type().check {
        Check::Any => true,
        Check::NonNegInt => val.maybe_int().is_some_and(|i| i >= 0),
        Check::PosInt => val.maybe_int().is_some_and(|i| i > 0),
        Check::PosIntInf => val
            .maybe_int()
            .map(|i| BigInt::from_i64(i64::from(i)))
            .or_else(|| val.maybe_string().and_then(|s| BigInt::parse(&s)))
            .is_some_and(|i| !i.is_zero() && !i.is_negative()),
    }
}

fn is_plan_or_plan_ex_call(decl: &Decl) -> bool {
    let Decl::NonRecVal(vb) = decl else {
        return false;
    };
    fn fn_is_plan(expr: &Expr) -> bool {
        if let Expr::Literal(_, Val::Fn(f)) = expr {
            matches!(f, BuiltInFunction::SysPlan | BuiltInFunction::SysPlanEx)
        } else {
            false
        }
    }
    if let Expr::Apply(_, fn_expr, _, _) = &vb.expr {
        fn_is_plan(fn_expr)
    } else {
        fn_is_plan(&vb.expr)
    }
}

/// Records safe-to-inline expressions from this statement's decls so
/// that the inliner can substitute them in subsequent compile units.
/// Mirrors morel-java's logic in `Inliner.visit(Core.Id)`'s
/// cross-compile-unit branch: atomic expressions are always safe;
/// a `fn` body is safe only if it is
/// non-recursive, monomorphic, and references no free variables that
/// the inliner won't see in later statements.
fn record_cross_unit_exprs(decl: &Decl, env: &mut Environment) {
    match decl {
        Decl::NonRecVal(vb) => {
            if let Some(name) = vb.pat.name()
                && is_safe_for_cross_unit(&name, &vb.expr, env)
            {
                env.bind_expr(name, vb.expr.clone());
            }
        }
        Decl::RecVal(vbs) => {
            // Recursive bindings are not eligible for cross-unit
            // inlining: the function references itself.
            for vb in vbs {
                if let Some(name) = vb.pat.name() {
                    // Drop any earlier safe binding of the same name.
                    env.exprs.remove(&name);
                    let _ = vb;
                }
            }
        }
        _ => {}
    }
}

/// Returns true if `expr` is safe to inline at every reference in a
/// later statement.
fn is_safe_for_cross_unit(name: &str, expr: &Expr, env: &Environment) -> bool {
    if matches!(expr, Expr::Literal(_, _) | Expr::Identifier(_, _)) {
        return true;
    }
    let Expr::Fn(_, _, _) = expr else {
        return false;
    };
    if expr_contains_reference(expr, name) {
        return false; // recursive
    }
    if type_contains_var(expr.type_().as_ref()) {
        return false; // polymorphic
    }
    if expr_contains_recursive_decl(expr) {
        return false;
    }
    if fn_has_free_variables(expr, env) {
        return false;
    }
    true
}

fn expr_contains_reference(expr: &Expr, name: &str) -> bool {
    match expr {
        Expr::Identifier(_, n) => n == name,
        Expr::Rel(_, rel) => rel
            .children()
            .iter()
            .any(|e| expr_contains_reference(e, name)),
        Expr::Literal(_, _)
        | Expr::Current(_)
        | Expr::Ordinal(_)
        | Expr::RecordSelector(_, _) => false,
        Expr::Aggregate(_, a, b, _) => {
            expr_contains_reference(a, name) || expr_contains_reference(b, name)
        }
        Expr::Apply(_, f, a, _) => {
            expr_contains_reference(f, name) || expr_contains_reference(a, name)
        }
        Expr::Tuple(_, args) | Expr::List(_, args) => {
            args.iter().any(|e| expr_contains_reference(e, name))
        }
        Expr::Let(_, _, body) => expr_contains_reference(body, name),
        Expr::Case(_, scrutinee, matches, _) => {
            expr_contains_reference(scrutinee, name)
                || matches
                    .iter()
                    .any(|m| expr_contains_reference(&m.expr, name))
        }
        Expr::Fn(_, matches, _) => matches
            .iter()
            .any(|m| expr_contains_reference(&m.expr, name)),
        Expr::From(_, _) => false,
        Expr::Raise(_, e, _) => expr_contains_reference(e, name),
        Expr::Extent(..) => false,
    }
}

fn type_contains_var(t: &Type) -> bool {
    match t {
        Type::Variable(_) => true,
        Type::Forall(_, _) => true,
        Type::Primitive(_) => false,
        Type::Fn(p, r) => type_contains_var(p) || type_contains_var(r),
        Type::Record(_, fs) => fs.values().any(|t| type_contains_var(t)),
        Type::Tuple(ts) => ts.iter().any(|t| type_contains_var(t)),
        Type::List(t) | Type::Bag(t) => type_contains_var(t),
        Type::Qualified(_, t) => type_contains_var(t),
        Type::Named(args, _) | Type::Data(_, args) => {
            args.iter().any(|t| type_contains_var(t))
        }
        Type::Alias(_, t, args, _) => {
            type_contains_var(t) || args.iter().any(|t| type_contains_var(t))
        }
    }
}

fn expr_contains_recursive_decl(expr: &Expr) -> bool {
    match expr {
        Expr::Let(_, decls, body) => {
            decls.iter().any(|d| matches!(d, Decl::RecVal(_)))
                || decls.iter().any(|d| match d {
                    Decl::NonRecVal(vb) => {
                        expr_contains_recursive_decl(&vb.expr)
                    }
                    Decl::RecVal(vbs) => vbs
                        .iter()
                        .any(|vb| expr_contains_recursive_decl(&vb.expr)),
                    _ => false,
                })
                || expr_contains_recursive_decl(body)
        }
        Expr::Fn(_, matches, _) | Expr::Case(_, _, matches, _) => matches
            .iter()
            .any(|m| expr_contains_recursive_decl(&m.expr)),
        Expr::Apply(_, f, a, _) => {
            expr_contains_recursive_decl(f) || expr_contains_recursive_decl(a)
        }
        Expr::Aggregate(_, a, b, _) => {
            expr_contains_recursive_decl(a) || expr_contains_recursive_decl(b)
        }
        Expr::Tuple(_, args) | Expr::List(_, args) => {
            args.iter().any(expr_contains_recursive_decl)
        }
        _ => false,
    }
}

/// Returns true if a `Fn` body refers to identifiers that are neither
/// the function's parameter nor available in `env`. Mirrors
/// morel-java's `hasFreeVariables`.
fn fn_has_free_variables(expr: &Expr, env: &Environment) -> bool {
    let Expr::Fn(_, matches, _) = expr else {
        return false;
    };
    fn check(expr: &Expr, bound: &mut Vec<String>, env: &Environment) -> bool {
        match expr {
            Expr::Identifier(_, name) => {
                if bound.iter().any(|n| n == name) {
                    return false;
                }
                if env.bindings.contains_key(name) {
                    return false;
                }
                if name_to_fn(name).is_some() {
                    return false;
                }
                if name_to_rec(name).is_some() {
                    return false;
                }
                true
            }
            Expr::Apply(_, f, a, _) => {
                check(f, bound, env) || check(a, bound, env)
            }
            Expr::Aggregate(_, a, b, _) => {
                check(a, bound, env) || check(b, bound, env)
            }
            Expr::Tuple(_, args) | Expr::List(_, args) => {
                args.iter().any(|e| check(e, bound, env))
            }
            Expr::Let(_, decls, body) => {
                let mut frees = false;
                for d in decls {
                    match d {
                        Decl::NonRecVal(vb) => {
                            if check(&vb.expr, bound, env) {
                                frees = true;
                            }
                            vb.pat.for_each_id_pat(&mut |(_, n)| {
                                bound.push(n.to_string())
                            });
                        }
                        Decl::RecVal(vbs) => {
                            for vb in vbs {
                                vb.pat.for_each_id_pat(&mut |(_, n)| {
                                    bound.push(n.to_string())
                                });
                            }
                            for vb in vbs {
                                if check(&vb.expr, bound, env) {
                                    frees = true;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                frees || check(body, bound, env)
            }
            Expr::Case(_, scrutinee, matches, _) => {
                check(scrutinee, bound, env)
                    || matches.iter().any(|m| {
                        let n_before = bound.len();
                        m.pat.for_each_id_pat(&mut |(_, n)| {
                            bound.push(n.to_string())
                        });
                        let res = check(&m.expr, bound, env);
                        bound.truncate(n_before);
                        res
                    })
            }
            Expr::Fn(_, matches, _) => matches.iter().any(|m| {
                let n_before = bound.len();
                m.pat
                    .for_each_id_pat(&mut |(_, n)| bound.push(n.to_string()));
                let res = check(&m.expr, bound, env);
                bound.truncate(n_before);
                res
            }),
            _ => false,
        }
    }
    matches.iter().any(|m| {
        let mut bound: Vec<String> = Vec::new();
        m.pat
            .for_each_id_pat(&mut |(_, n)| bound.push(n.to_string()));
        check(&m.expr, &mut bound, env)
    })
}

/// If a parse failed at a character that cannot start any token,
/// returns the error as morel-java's lexer reports it, with the line
/// counted from the first line of code:
///
/// ```text
/// stdIn:1.3-1.3 Lexical error at line 1, column 3.  Encountered: '\\' (92),
///   raised at: stdIn:1.3-1.3
/// ```
fn lexical_error(
    code: &str,
    lc: &pest::error::LineColLocation,
    base_line: usize,
) -> Option<String> {
    let (line, col) = match lc {
        pest::error::LineColLocation::Pos(p) => *p,
        pest::error::LineColLocation::Span(p, _) => *p,
    };
    let c = code
        .lines()
        .nth(line.checked_sub(1)?)?
        .chars()
        .nth(col.checked_sub(1)?)?;
    if c.is_ascii_alphanumeric()
        || c.is_ascii_whitespace()
        || "'`\"#[]{}().?^:<>=-;|,_+*/~@".contains(c)
    {
        return None;
    }
    let line = line.saturating_sub(base_line);
    let pos = format!("stdIn:{line}.{col}-{line}.{col}");
    Some(format!(
        "{pos} Lexical error at line {line}, column {col}.  \
         Encountered: '{}' ({}),\n  raised at: {pos}\n",
        java_cc_escape(c),
        c as u32
    ))
}

/// Escapes a character as JavaCC's lexer does in an error message.
fn java_cc_escape(c: char) -> String {
    match c {
        '\u{8}' => "\\b".to_string(),
        '\t' => "\\t".to_string(),
        '\n' => "\\n".to_string(),
        '\u{c}' => "\\f".to_string(),
        '\r' => "\\r".to_string(),
        '"' => "\\\"".to_string(),
        '\'' => "\\'".to_string(),
        '\\' => "\\\\".to_string(),
        c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
            format!("\\u{:04x}", c as u32)
        }
        c => c.to_string(),
    }
}

/// * Line comment: `(*) text...` — starts with `(*)`, runs to end of line.
/// * Block comment: `(* text... *)` — may span lines and nest.
fn leading_comment_lines(code: &str) -> usize {
    let mut count = 0usize;
    let mut depth = 0usize; // nesting depth of block comments
    for line in code.lines() {
        let trimmed = line.trim();
        if depth > 0 {
            // Inside a block comment: scan for `*)` or `(*`.
            let mut s = trimmed;
            loop {
                if let Some(pos) = s.find("*)") {
                    depth -= 1;
                    s = &s[pos + 2..];
                    if depth == 0 {
                        // Comment closed mid-line. If the rest of the line is
                        // blank, count it; otherwise stop.
                        if s.trim().is_empty() {
                            count += 1;
                        }
                        break;
                    }
                } else if let Some(pos) = s.find("(*") {
                    depth += 1;
                    s = &s[pos + 2..];
                } else {
                    // Entire line is inside block comment.
                    count += 1;
                    break;
                }
            }
        } else if trimmed.is_empty() {
            count += 1;
        } else if trimmed.starts_with("(*)") {
            // Line comment — consumes whole line.
            count += 1;
        } else if trimmed.starts_with("(*") {
            // Block comment starting at depth 0. Scan the whole line to handle
            // inline comments like `(* foo *)` that open and close on the same
            // line.
            depth += 1;
            let mut s = trimmed.strip_prefix("(*").unwrap_or("");
            loop {
                if let Some(pos) = s.find("*)") {
                    depth -= 1;
                    s = &s[pos + 2..];
                    if depth == 0 {
                        // Comment closed on the same line. Count only if the
                        // remainder is blank (pure comment line).
                        if s.trim().is_empty() {
                            count += 1;
                        }
                        break;
                    }
                } else if let Some(pos) = s.find("(*") {
                    depth += 1;
                    s = &s[pos + 2..];
                } else {
                    // Comment continues onto subsequent lines.
                    count += 1;
                    break;
                }
            }
        } else {
            break;
        }
    }
    count
}

/// The Morel engine: it executes one statement at a time, holding the
/// environment, session, and property state that persist between
/// statements. Front ends — the
/// [`ScriptRunner`](crate::shell::runner::ScriptRunner) for pipes and
/// scripts, and the interactive terminal — drive it by feeding
/// statements to [`process_statement`](Kernel::process_statement).
pub struct Kernel {
    pub(crate) config: Config,
    environment: Environment,
    session: Rc<RefCell<Session>>,
    /// Persistent table of compiled `Code` values referenced
    /// indirectly by recursive `fun` / `val rec` bindings. See
    /// [`crate::eval::link_table::LinkTable`] for the full
    /// rationale; in short, this table outlives any single
    /// statement so that recursive functions defined in one
    /// statement can still resolve their self-references when
    /// they are invoked from a later statement.
    pub(crate) link_table: RefCell<LinkTable>,
    /// How deeply `use` is currently nested, so that the
    /// "maxUseDepth" property can bound it.
    use_depth: i32,
}

/// A table of a data set that [`Kernel::bind_data_set`] binds: its name,
/// the type of its rows, and a function that returns its rows.
pub struct DataSetTable {
    pub name: String,
    pub row_type: Type,
    pub rows: Box<dyn Fn() -> Vec<Val>>,
}

/// Simple environment for storing bindings.
#[derive(Clone, Debug)]
pub struct Environment {
    pub bindings: HashMap<String, Val>,
    /// Original expressions of let-bound vals from previous statements,
    /// kept for cross-compile-unit inlining. Only populated for
    /// bindings the inliner has determined are safe to substitute
    /// (atomic literals, plus non-recursive non-polymorphic functions
    /// without free variables).
    exprs: HashMap<String, Expr>,
}

impl Default for Environment {
    fn default() -> Self {
        Self {
            bindings: HashMap::new(),
            exprs: HashMap::new(),
        }
    }
}

impl Environment {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn bind(&mut self, name: String, value: &Val) {
        // Drop any earlier safe-to-inline expression for this name; if
        // the new binding is also safe, `record_cross_unit_exprs`
        // re-populates it.
        self.exprs.remove(&name);
        self.bindings.insert(name, value.clone());
    }

    /// Records the original expression of a let-bound name so that the
    /// inliner can substitute references in subsequent compile units.
    pub fn bind_expr(&mut self, name: String, expr: Expr) {
        self.exprs.insert(name, expr);
    }

    /// Returns a new environment with the given bindings merged on top
    /// of `self`. New bindings shadow existing ones with the same name;
    /// any existing binding whose name is not mentioned in `bindings`
    /// is preserved. (Previously, `bind_all` returned an environment
    /// containing only the new bindings — silently dropping every
    /// outer binding — which broke any compilation step that walks
    /// into a let body or function body, since the recursive name
    /// would no longer be visible.)
    pub fn bind_all(&self, bindings: &[Binding]) -> Self {
        let mut env = self.clone();
        for b in bindings {
            if let Some(value) = &b.value {
                env.bind(b.id.name.clone(), value);
            } else {
                // A binding whose value is not known until run time --
                // the inner `s` of `fun f i = s i and s i = i + 1` --
                // still shadows an outer binding of the same name, or
                // `f` would call the outer `s`.
                env.bindings.remove(&b.id.name);
            }
            // A new binding shadows any previous expression for the
            // same name. If `bind_expr` is called separately (with
            // the original expression), it will re-populate.
            env.exprs.remove(&b.id.name);
        }
        env
    }

    pub fn get(&self, name: &str) -> Option<&Val> {
        self.bindings.get(name)
    }
}

impl Kernel {
    /// Assigns a property, as `Sys.set` does.
    ///
    /// The value is recorded in the session's property map, so that
    /// `Sys.show` and `Sys.showAll` report it, and is mirrored into
    /// whichever typed field the component that reads the property uses.
    /// A few properties (for example `productName`) have no such field;
    /// for those, the map is the only storage.
    pub(crate) fn set_prop(
        &mut self,
        prop_name: &str,
        val: &Val,
    ) -> Result<(), String> {
        // The evaluator raises `Fail` for an unknown property before
        // emitting the effect, so `lookup` cannot fail here.
        let prop = Prop::lookup(prop_name)
            .unwrap_or_else(|| panic!("set: unknown property '{}'", prop_name));
        // A property of option type may be given NONE, which is not the
        // same as unsetting it: the property keeps NONE as its value, and
        // reverts to its default only on "Sys.unset".
        let Some(val) = unwrap_option(prop, val)? else {
            self.assign_none(prop);
            self.session.borrow_mut().config.props.insert(prop, None);
            return Ok(());
        };
        if !checks(prop, &val) {
            return Err(wrong_type(prop));
        }
        let prop_val = self.assign_prop(prop, &val)?;
        self.session
            .borrow_mut()
            .config
            .props
            .insert(prop, Some(prop_val));
        Ok(())
    }

    /// Gives a property the value NONE, mirroring it into the field that
    /// holds the value.
    ///
    /// A printing property is held as an `i32`, where a negative width is
    /// how "no limit" is written, so NONE is stored as one of those; the
    /// rest hold an `Option`, where clearing the field is NONE. What
    /// `Sys.show` then reports comes from the session's property map, not
    /// from these fields, so a property set to NONE is still told apart
    /// from one that was never set.
    fn assign_none(&mut self, prop: Prop) {
        const NO_LIMIT: i32 = -1;
        match prop {
            // lint: sort until '#}' where '##Prop::'
            Prop::LineWidth => self.config.line_width = Some(NO_LIMIT),
            Prop::MaxUseDepth => self.config.max_use_depth = Some(NO_LIMIT),
            Prop::PrintDepth => self.config.print_depth = Some(NO_LIMIT),
            Prop::PrintLength => self.config.print_length = Some(NO_LIMIT),
            Prop::RawStrings => self.config.raw_strings = Some(NO_LIMIT),
            Prop::StringDepth => self.config.string_depth = Some(NO_LIMIT),
            _ => self.unset_prop_fields(prop),
        }
    }

    /// Converts `val` to the type that `prop` takes, and mirrors it into
    /// the field that holds it. Returns the converted value, for
    /// [`Self::set_prop`] to record.
    fn assign_prop(
        &mut self,
        prop: Prop,
        val: &Val,
    ) -> Result<PropVal, String> {
        match prop {
            // lint: sort until '#}' where '##Prop::'
            Prop::ColorScheme => {
                let s = Rc::new(expect_string(prop, val)?);
                self.session.borrow_mut().config.color_scheme = Some(s.clone());
                Ok(PropVal::String(s))
            }
            Prop::Directory => {
                let b = Rc::new(PathBuf::from(expect_file(prop, val)?));
                self.session.borrow_mut().config.directory = Some(b.clone());
                Ok(PropVal::PathBuf(b))
            }
            Prop::ExcludeStructures => {
                let s = Rc::new(expect_string(prop, val)?);
                self.session.borrow_mut().config.exclude_structures =
                    Some(s.clone());
                Ok(PropVal::String(s))
            }
            Prop::Hybrid => {
                let b = expect_bool(prop, val)?;
                self.session.borrow_mut().config.hybrid = Some(b);
                Ok(PropVal::Bool(b))
            }
            Prop::InlinePassCount => {
                let i = expect_int(prop, val)?;
                self.session.borrow_mut().config.inline_pass_count = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::LineWidth => {
                let i = expect_int(prop, val)?;
                self.config.line_width = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::MatchCoverageEnabled => {
                let b = expect_bool(prop, val)?;
                self.session.borrow_mut().config.match_coverage_enabled =
                    Some(b);
                Ok(PropVal::Bool(b))
            }
            Prop::MatchStrict => {
                let b = expect_bool(prop, val)?;
                self.config.match_strict = Some(b);
                Ok(PropVal::Bool(b))
            }
            Prop::MaxUseDepth => {
                let i = expect_int(prop, val)?;
                self.config.max_use_depth = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::Mode => {
                let s = expect_string(prop, val)?;
                let m = s.parse::<Mode>().map_err(|vs| one_of("mode", &vs))?;
                self.config.mode = Some(m);
                Ok(PropVal::Mode(m))
            }
            Prop::Now => {
                let s = Rc::new(expect_string(prop, val)?);
                self.session.borrow_mut().config.now = Some(s.clone());
                Ok(PropVal::String(s))
            }
            Prop::Output => {
                let s = expect_string(prop, val)?;
                let x =
                    s.parse::<Output>().map_err(|vs| one_of("output", &vs))?;
                self.config.output = Some(x);
                Ok(PropVal::Output(x))
            }
            Prop::PrintDepth => {
                let i = expect_int(prop, val)?;
                self.config.print_depth = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::PrintLength => {
                let i = expect_int(prop, val)?;
                self.config.print_length = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::RangeMaxLength => {
                // The limit is an "IntInf.int", so it may be larger than
                // an "int" can hold; such a value is written as a
                // numeral in a string.
                let i = val
                    .maybe_int()
                    .map(|i| BigInt::from_i64(i64::from(i)))
                    .or_else(|| {
                        val.maybe_string().and_then(|s| BigInt::parse(&s))
                    })
                    .map(Rc::new)
                    .ok_or_else(|| wrong_type(prop))?;
                self.session.borrow_mut().config.range_max_length =
                    Some(i.clone());
                Ok(PropVal::BigInt(i))
            }
            Prop::RawStrings => {
                let i = expect_int(prop, val)?;
                self.config.raw_strings = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::ScriptDirectory => {
                let b = Rc::new(PathBuf::from(expect_file(prop, val)?));
                self.session.borrow_mut().config.script_directory =
                    Some(b.clone());
                Ok(PropVal::PathBuf(b))
            }
            Prop::StringDepth => {
                let i = expect_int(prop, val)?;
                self.config.string_depth = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::StringFold => {
                let i = expect_int(prop, val)?;
                self.config.string_fold = Some(i);
                self.session.borrow_mut().config.string_fold = Some(i);
                Ok(PropVal::Int(i))
            }
            Prop::TerminalBackground => {
                let s = Rc::new(expect_string(prop, val)?);
                self.session.borrow_mut().config.terminal_background =
                    Some(s.clone());
                Ok(PropVal::String(s))
            }
            Prop::TimeZone => {
                let s = Rc::new(expect_string(prop, val)?);
                self.session.borrow_mut().config.time_zone = Some(s.clone());
                Ok(PropVal::String(s))
            }
            // No component reads the remaining properties from a field, so
            // the session's property map is their only storage. Their
            // default value gives the type they take; every one of them is
            // required, and therefore has a default.
            _ => match prop.default_value() {
                PropVal::Bool(_) => Ok(PropVal::Bool(expect_bool(prop, val)?)),
                PropVal::Int(_) => Ok(PropVal::Int(expect_int(prop, val)?)),
                PropVal::String(_) => {
                    Ok(PropVal::String(Rc::new(expect_string(prop, val)?)))
                }
                _ => todo!("set {}", prop.camel_name()),
            },
        }
    }

    /// Removes a property's value, as `Sys.unset` does. The property
    /// reverts to its default value, if it has one.
    pub(crate) fn unset_prop(&mut self, prop_name: &str) {
        // As in `set_prop`, the evaluator has already rejected an unknown
        // property name.
        let prop = Prop::lookup(prop_name).unwrap_or_else(|| {
            panic!("unset: unknown property '{}'", prop_name)
        });
        self.session.borrow_mut().config.props.remove(&prop);
        self.unset_prop_fields(prop);
    }

    /// Clears the fields that mirror a property's value, leaving the
    /// property with no value of its own. Both "Sys.unset" and a "Sys.set"
    /// of NONE come here; they differ in what "Sys.show" then reports,
    /// which the session's property map decides.
    fn unset_prop_fields(&mut self, prop: Prop) {
        match prop {
            // lint: sort until '#}' where '##Prop::'
            Prop::ColorScheme => {
                self.session.borrow_mut().config.color_scheme = None;
            }
            Prop::Directory => {
                self.session.borrow_mut().config.directory = None;
            }
            Prop::ExcludeStructures => {
                // Required property: unset reverts to the default regex.
                self.session.borrow_mut().config.exclude_structures =
                    Some(Rc::new(String::from("^Test$")));
            }
            Prop::Hybrid => {
                self.session.borrow_mut().config.hybrid = None;
            }
            Prop::InlinePassCount => {
                self.session.borrow_mut().config.inline_pass_count = None;
            }
            Prop::LineWidth => {
                self.config.line_width = None;
            }
            Prop::MatchCoverageEnabled => {
                self.session.borrow_mut().config.match_coverage_enabled = None;
            }
            Prop::MatchStrict => {
                self.config.match_strict = None;
            }
            Prop::MaxUseDepth => {
                self.config.max_use_depth = None;
            }
            Prop::Mode => {
                self.config.mode = None;
            }
            Prop::Now => {
                self.session.borrow_mut().config.now = None;
            }
            Prop::Output => {
                self.config.output = None;
            }
            Prop::PrintDepth => {
                self.config.print_depth = None;
            }
            Prop::PrintLength => {
                self.config.print_length = None;
            }
            Prop::RangeMaxLength => {
                self.session.borrow_mut().config.range_max_length = None;
            }
            Prop::RawStrings => {
                self.config.raw_strings = None;
            }
            Prop::ScriptDirectory => {
                self.session.borrow_mut().config.script_directory = None;
            }
            Prop::StringDepth => {
                self.config.string_depth = None;
            }
            Prop::StringFold => {
                self.config.string_fold = None;
                self.session.borrow_mut().config.string_fold = None;
            }
            Prop::TerminalBackground => {
                self.session.borrow_mut().config.terminal_background = None;
            }
            Prop::TimeZone => {
                self.session.borrow_mut().config.time_zone = None;
            }
            // The remaining properties live only in the property map,
            // which we have already cleared.
            _ => {}
        }
    }

    /// Creates a new Main shell with the given configuration.
    pub fn new(args: &[String]) -> Self {
        let mut config = Config::default();
        let mut session_config = SessionConfig::default();

        // Parse command line arguments
        for arg in args {
            match arg.as_str() {
                "--banner" => config.banner = Some(true),
                "--echo" => config.echo = Some(true),
                "--idempotent" => config.idempotent = Some(true),
                "--prompt" => config.prompt = Some(true),
                "--tty" => config.stdin_is_tty = Some(true),
                _ if arg.starts_with("--directory=") => {
                    let dir = arg.strip_prefix("--directory=").unwrap();
                    session_config.directory =
                        Some(Rc::new(PathBuf::from(dir)));
                }
                _ => {} // Ignore unknown arguments for now
            }
        }

        // Set default directory to current working directory
        if session_config.directory.is_none() {
            session_config.directory =
                Some(Rc::new(current_dir().ok().unwrap()));
        }

        let mut shell = Self::with_config(config);
        shell.apply_session_config(&session_config);
        shell
    }

    /// Creates a Kernel with a custom configuration.
    pub fn with_config(config: Config) -> Self {
        Self {
            config,
            environment: Environment::new(),
            session: Rc::new(RefCell::new(Session::new())),
            link_table: RefCell::new(LinkTable::new()),
            use_depth: 0,
        }
    }

    /// Applies session configuration settings (script directory, etc.).
    pub fn apply_session_config(&mut self, config: &SessionConfig) {
        let mut session = self.session.borrow_mut();
        if let Some(dir) = &config.script_directory {
            session.config.script_directory = Some(dir.clone());
        }
        if let Some(dir) = &config.directory {
            session.config.directory = Some(dir.clone());
        }
    }

    /// Binds `name` to a data set: a record with a field for each table,
    /// a bag of rows that are read the first time they are needed. The
    /// script tests bind `foodmart` this way.
    // Used by the script tests, which bind data sets; the binary does not.
    #[allow(dead_code)]
    pub fn bind_data_set(&mut self, name: &str, mut tables: Vec<DataSetTable>) {
        tables.sort_by(|a, b| a.name.cmp(&b.name));
        let fields: BTreeMap<Label, Rc<Type>> = tables
            .iter()
            .map(|table| {
                (
                    Label::String(table.name.clone()),
                    Rc::new(Type::Bag(Rc::new(table.row_type.clone()))),
                )
            })
            .collect();
        let values: Vec<Val> = tables
            .into_iter()
            .map(|table| Val::Relation(Rc::new(Relation::new(table.rows))))
            .collect();
        self.session
            .borrow_mut()
            .bind_type(name, Type::Record(false, fields));
        self.environment
            .bind(name.to_string(), &Val::List(Rc::new(values)));
    }

    /// Returns the value of a binding in the environment, if it exists.
    pub fn get_val(&self, name: &str) -> Option<&Val> {
        self.environment.get(name)
    }

    /// Borrows this shell's session immutably. Public so external
    /// callers (e.g. the `Datalog.execute` orchestrator that runs a
    /// fresh shell to evaluate a translated Datalog program) can read
    /// type bindings produced by `process_statement`.
    pub fn session_borrow(&self) -> Ref<'_, Session> {
        self.session.borrow()
    }

    /// Returns a shared handle to the session, so that (for example) the
    /// terminal's syntax highlighter can read the current color scheme.
    pub fn session_rc(&self) -> Rc<RefCell<Session>> {
        self.session.clone()
    }

    /// Processes a single statement.
    pub fn process_statement(
        &mut self,
        code: &str,
        expected_output: Option<&str>,
    ) -> ShellResult<String> {
        // Check if the statement contains ':t' on any line (type-only mode)
        // :t can appear on any line of a multi-line expression
        let (type_only, actual_code) = {
            let mut type_only_flag = false;
            let mut result = String::new();

            for line in code.lines() {
                let trimmed_line = line.trim_start();
                if trimmed_line.starts_with(":t") {
                    type_only_flag = true;
                    // Remove the :t prefix and any whitespace after it
                    let stripped =
                        trimmed_line.strip_prefix(":t").unwrap().trim_start();
                    result.push_str(stripped);
                } else {
                    result.push_str(line);
                }
                result.push('\n');
            }

            // Remove the trailing newline that we added
            if result.ends_with('\n') {
                result.pop();
            }

            (type_only_flag, result)
        };

        let base_line = leading_comment_lines(&actual_code);

        // Try to parse the statement
        let statement = match parser::parse_statement(&actual_code) {
            Err(e) => {
                // A rule that rejects what it parsed says why; the
                // grammar failing to match says only where.
                //
                // A rejection is about the statement, so its line is
                // counted from the first line of code, as every other
                // error's is. So is a lexical error's, as morel-java
                // counts it.
                if let pest::error::ErrorVariant::ParsingError { .. } =
                    e.variant
                    && let Some(output) =
                        lexical_error(&actual_code, &e.line_col, base_line)
                {
                    return Ok(output);
                }
                let (message, span) = match &e.variant {
                    pest::error::ErrorVariant::CustomError { message } => (
                        message.clone(),
                        Span::from_line_col_base(&e.line_col, base_line),
                    ),
                    _ => (
                        "syntax error".to_string(),
                        Span::from_line_col(&e.line_col),
                    ),
                };
                return Ok(format!(
                    "{} Error: {}\n  raised at: {}\n",
                    span, message, span
                ));
            }
            Ok(statement) => statement,
        };

        // Mode for just this statement.
        let mut statement_mode = self.config.mode.unwrap();

        // When we're in parse or validate mode, how do we execute a statement
        // to change mode? This block solves the conundrum.
        if matches!(self.config.mode, Some(Mode::Parse) | Some(Mode::Validate))
            && format!("{}", statement.kind.clone())
                == r#"set ("mode", "evaluate")"#
        {
            statement_mode = Mode::Evaluate;
        }

        if matches!(statement_mode, Mode::Parse | Mode::Validate)
            && expected_output.is_some()
            && !type_only
        {
            // We are running in idempotent mode,
            // and we cannot yet evaluate expressions.
            // So, just say the expression returned what we expected.
            // Strip the "> " prefix; the run loop re-adds it in
            // idempotent mode.
            return Ok(strip_prefix("> ", expected_output.unwrap()));
        }

        if type_only {
            // We are running in type-only mode (via :t prefix).
            // Deduce the type without evaluating.
            let output = self.deduce_type(&statement);
            return match &output {
                Ok(s) => Ok(s.clone()),
                Err(Error::Compile(msg, span)) => {
                    let pest_span = span.to_pest_span();
                    let span2 = Span::from_pest_span(&pest_span, base_line);
                    Ok(format!(
                        "{} Error: {}\n  raised at: {}\n",
                        span2, msg, span2
                    ))
                }
                Err(_) => output,
            };
        }

        // Successfully parsed, now validate.
        let runtime_bindings = self.environment.bindings.clone();
        let resolved = match self
            .session
            .borrow_mut()
            .deduce_type_inner(&statement, &runtime_bindings)
        {
            Ok(resolved) => resolved,
            Err(Error::Compile(message, span)) => {
                let pest_span = span.to_pest_span();
                let span2 = Span::from_pest_span(&pest_span, base_line);
                let s = format!(
                    "{} Error: {}\n  raised at: {}\n",
                    span2.to_string(),
                    message,
                    span2.to_string()
                );
                return Ok(s);
            }
            Err(e) => return Err(e),
        };

        // Collect any type-checker warnings (e.g. non-alphabetical record
        // field order in 'order' expressions).
        let mut warning_prefix = String::new();
        for warning in &resolved.warnings {
            let pest_span = warning.span.to_pest_span();
            let span2 = Span::from_pest_span(&pest_span, resolved.base_line);
            warning_prefix.push_str(&format!(
                "{} Warning: {}\n  raised at: {}\n",
                span2, warning.message, span2
            ));
        }

        // Resolution succeeded but pattern coverage detected errors
        // (e.g. "match redundant"). Record the declaration for
        // `Sys.planEx` and return the error message; do not run the
        // case at runtime.
        if let Some((message, span)) = resolved.errors.first() {
            self.record_decls_for_planex(&resolved);
            let pest_span = span.to_pest_span();
            let span2 = Span::from_pest_span(&pest_span, resolved.base_line);
            let s = format!(
                "{} Error: {}\n  raised at: {}\n",
                span2, message, span2
            );
            return Ok(format!("{}{}", warning_prefix, s));
        }

        // Successfully parsed, now evaluate
        let output = self.evaluate_node(&resolved);
        match &output {
            Ok(s) => Ok(format!("{}{}", warning_prefix, s)),
            Err(_) => output,
        }
    }

    /// Stores the current command's pre- and post-inlining declarations
    /// in the session so that `Sys.planEx` can re-print them. Mirrors
    /// the storage logic in `evaluate_node`, but is a separate entry
    /// point used when evaluation is skipped due to a compile error.
    /// How many analysis-and-inline passes to run, from the
    /// `inlinePassCount` property.
    ///
    /// The property is what a session sets; the inliner used to read a
    /// constant instead, so `Sys.set ("inlinePassCount", 0)` silently
    /// did nothing.
    fn inline_passes(&self) -> usize {
        self.session
            .borrow()
            .config
            .inline_pass_count
            .unwrap_or(inliner::INLINE_PASS_COUNT as i32)
            .max(0) as usize
    }

    fn record_decls_for_planex(&mut self, resolved: &Resolved) {
        let line_width = self.config.line_width.unwrap_or(79) as usize;
        let (decl, resolve_errors) = resolver::resolve(resolved, line_width);
        if !resolve_errors.is_empty() {
            return;
        }
        let mut env2 = self.session.borrow().base_env().clone();
        for (k, v) in &self.environment.bindings {
            env2 = env2.child(k, &Type::Primitive(PrimitiveType::Unit), v);
        }
        // A value the inliner puts in place of one of these names is
        // written, in a plan, as the name.
        core::set_named_values(&self.environment.bindings);
        let decl2 = inliner::inline_decl(&env2, &decl, self.inline_passes());
        // The rules that rewrite a tree once grounding has built it, as
        // morel-java's do.
        let decl2 = rel_rules::apply_decl(&decl2);
        if !is_plan_or_plan_ex_call(&decl2) {
            let mut session = self.session.borrow_mut();
            session.pre_inline_decl = Some(decl);
            session.post_inline_decl = Some(decl2);
        }
    }

    fn deduce_type(&mut self, node: &Statement) -> ShellResult<String> {
        let runtime_bindings = self.environment.bindings.clone();
        let resolved = self
            .session
            .borrow_mut()
            .deduce_type_inner(node, &runtime_bindings)?;

        // Some errors are found only when the statement is translated
        // to core, such as a reference to a field of a value that is
        // not a record; report them as evaluating the statement would.
        let line_width = self.config.line_width.unwrap_or(79) as usize;
        if let Some((msg, span)) =
            resolver::resolve_errors(&resolved, line_width).first()
        {
            return Ok(format!(
                "{} Error: {}\n  raised at: {}\n",
                span, msg, span
            ));
        }

        // For now, just unparse the node back to a string. In a full
        // implementation, this would actually evaluate the expression.
        let mut type_string = String::new();

        // Output warnings first.
        for warning in &resolved.warnings {
            let pest_span = warning.span.to_pest_span();
            let span2 = Span::from_pest_span(&pest_span, resolved.base_line);
            type_string.push_str(&format!(
                "{} Warning: {}\n  raised at: {}\n",
                span2, warning.message, span2
            ));
        }

        {
            let type_map = &resolved.type_map;
            let closure = |id: i32, name: &str| {
                // A binding that uses an overloaded name at an abstract type
                // has a qualified type, e.g. "{foo : 'a -> 'b} => 'a -> 'b".
                let s = match type_map
                    .get_qualified_type(id)
                    .or_else(|| type_map.get_type(id))
                {
                    Some(x) => x,
                    None => {
                        panic!("no type for id {} in {}", id, name);
                    }
                }
                .to_string();
                type_string.push_str(&format!("val {} : {}\n", name, s));
            };
            resolved.decl.for_each_id_pat(closure);
        }
        let result = format!("{}", type_string);
        Ok(result)
    }

    /// Evaluates a parsed AST node.
    fn evaluate_node(&mut self, resolved: &Resolved) -> ShellResult<String> {
        let session_fns = self.session.borrow().fn_bindings.clone();
        let rec_session_fns = self.session.borrow().rec_fn_bindings.clone();
        // `resolve_with_session_fns_rec` returns both the
        // post-expander decl (which flows through the rest of the
        // pipeline) and the pre-expander fn-bindings used by
        // recursive predicate inversion.
        let (decl, pre_fn_env, resolve_errors) =
            resolver::resolve_with_session_fns_rec(
                resolved,
                &session_fns,
                &rec_session_fns,
                self.config.line_width.unwrap_or(79) as usize,
            );
        if let Some((msg, span)) = resolve_errors.first() {
            return Ok(format!(
                "{} Error: {}\n  raised at: {}\n",
                span, msg, span
            ));
        }

        // Post-resolution progressive-record widening: walks the
        // core decl and refines any field-selector whose receiver
        // value resolves (through `valueOf`) to a `Val::File`. This
        // catches paths the unifier-time `TypedValue` map does not
        // — record literals, tuple destructuring, let-bindings —
        // by reaching through runtime values rather than type
        // variables.
        let mut decl = decl;
        let file_root = self.session.borrow().file();
        progressive_widen::widen(
            &mut decl,
            &self.environment.bindings,
            &file_root,
        );

        let mut env2 = self.session.borrow().base_env().clone();
        for (k, v) in &self.environment.bindings {
            env2 = env2.child(k, &Type::Primitive(PrimitiveType::Unit), v);
        }
        // A value the inliner puts in place of one of these names is
        // written, in a plan, as the name.
        core::set_named_values(&self.environment.bindings);
        // Bring in expressions from previous compile units so that
        // identifiers like `inc` (bound to `fn x => x + 1` in an
        // earlier statement) can be inlined. The inliner's identifier
        // visit consults `lookup_expr`.
        for (name, e) in &self.environment.exprs {
            // Use the expression's own type; the previous statement's
            // resolver computed it.
            let t = e.type_();
            env2 = env2.child_expr(name, &t, e);
        }
        let decl2 = inliner::inline_decl(&env2, &decl, self.inline_passes());
        // The rules that rewrite a tree once grounding has built it, as
        // morel-java's do.
        let decl2 = rel_rules::apply_decl(&decl2);

        // Save the pre- and post-inlining declarations so that
        // `Sys.planEx` can re-print the previous command's plan at the
        // requested optimizer phase. Skip when the current command is
        // itself a `Sys.plan` or `Sys.planEx` call so it operates on the
        // user's last real command rather than on itself.
        if !is_plan_or_plan_ex_call(&decl2) {
            let mut session = self.session.borrow_mut();
            session.pre_inline_decl = Some(decl.clone());
            session.post_inline_decl = Some(decl2.clone());
        }

        // The compiler compiles a tree; one it cannot yet compile is
        // lowered to the step list that runs it first.
        let decl3 =
            rel_lowerer::lower_decl_except(&decl2, compiler::compilable)
                .unwrap_or_else(|| decl2.clone());
        let compiled_statement = {
            let mut link_table = self.link_table.borrow_mut();
            let session = self.session.borrow();
            // Whether the user wrote the statement's expression as a
            // query, `from d in scott.depts` rather than `scott.depts`.
            let query = matches!(
                &resolved.decl.kind,
                DeclKind::Val(_, _, binds)
                    if binds.len() == 1
                        && matches!(binds[0].expr.kind, ExprKind::From(_))
            );
            compiler::compile_statement(
                &resolved.type_map,
                &self.environment,
                &decl3,
                &mut link_table,
                Some((&session, self)),
                query,
            )
        };
        let mut result = String::new();
        // A signature declares nothing that evaluation reports; echo
        // it, as morel-java does.
        if let DeclKind::Signature(sig_binds) = &resolved.decl.kind {
            for sig_bind in sig_binds {
                result.push_str(&sig_bind.to_string());
                result.push('\n');
            }
        }
        let mut bindings = Vec::new();
        // Whether the statement declared nothing because it failed.
        let mut decl_failed = false;
        // Collect effects from evaluation
        let mut effects = Vec::new();
        let session = self.session.borrow();
        compiled_statement.eval(
            &session,
            self,
            &self.environment,
            &mut effects,
            &resolved.type_map,
        );
        drop(session); // Release the borrow before applying effects

        // Apply effects
        for effect in effects {
            match effect {
                // lint: sort until '#}' where '##Effect::'
                Effect::AddBinding(binding) => {
                    bindings.push(binding);
                }
                Effect::ClearEnv => {
                    // Clear all user-defined bindings.
                    bindings.clear();
                    self.session.borrow_mut().clear_env();
                }
                Effect::DeclFailed => {
                    decl_failed = true;
                }
                Effect::EmitCode(code) => {
                    self.session.borrow_mut().code = Some(code);
                }
                Effect::EmitLine(line) => {
                    result.push_str(&line);
                    result.push('\n');
                }
                Effect::SetShellProp(prop, val, span) => {
                    if let Err(msg) = self.set_prop(&prop, &val) {
                        let e = MorelError::Runtime2(
                            BuiltInExn::Fail,
                            Some(msg),
                            span,
                        );
                        return Ok(format!("{}\n", e));
                    }
                }
                Effect::UnsetShellProp(prop) => {
                    self.unset_prop(&prop);
                }
                Effect::UseFile(path, silent, span) => {
                    // A file that cannot be read -- because it is not
                    // there, or because "use" is already nested as deeply
                    // as it may go -- is announced and raises
                    // "Interact.Error", so that a script can tell success
                    // from failure rather than carry on as if the file
                    // were empty. The name appears as written, not as the
                    // path it resolved to, so the message does not depend
                    // on where the shell is running.
                    if let Err(reason) = self.check_use(&path) {
                        result.push_str(&format!(
                            "[use failed: Io: openIn failed on {}, {}]\n",
                            path, reason
                        ));
                        let e = MorelError::Runtime(BuiltInExn::Error, span);
                        return Ok(format!("{}{}\n", result, e));
                    }
                    let file_path = self.resolve_use_path(&path);
                    self.use_depth += 1;
                    let outcome = self.execute_use_file(&file_path, silent);
                    self.use_depth -= 1;
                    match outcome {
                        Ok(output) => {
                            if !silent {
                                result.push_str(&output);
                            }
                        }
                        Err(e) => {
                            if !silent {
                                result.push_str(&format!("{}\n", e));
                            }
                        }
                    }
                }
            }
        }

        // Add bindings to the runtime environment
        for binding in bindings {
            if let Some(value) = &binding.value {
                self.environment.bind(binding.id.name.clone(), value);
            }
        }

        // Stash safe-to-inline expressions for cross-compile-unit
        // inlining. Mirrors the `binding.exp` field that
        // morel-java's `Inliner.visit(Core.Id)` consults: a non-recursive,
        // non-polymorphic, free-variable-free function or atomic
        // expression can be substituted at use sites in later
        // statements. We record the *post*-inline form (`decl2`) so
        // that free variables captured at definition time are baked
        // in. Without this, `let val n = 1; val f = fn x => x + n;
        // val n = 2; f 3` would resolve `n` afresh inside `f` at each
        // call site (giving 5 instead of the expected 4).
        record_cross_unit_exprs(&decl2, &mut self.environment);

        // Commit type bindings AFTER evaluation, so that Sys.env()
        // during evaluation does not see the current statement's own
        // bindings (e.g. the implicit `it`). A statement that failed
        // declared nothing, so it commits nothing: its value bindings
        // were never emitted, and committing its types alone would
        // leave a name typed by a statement that did not run --
        // `val a = String.sub ("abc", 20)`, which raises, would turn
        // an `a` that is an int into a `char` with no value.
        if !decl_failed {
            self.session.borrow_mut().commit_bindings(resolved);
        }

        // Record any single-arm `fn p => body` value-bindings for
        // future statements' predicate inversion, with their bodies as
        // written, captured into `pre_fn_env` before the expander, as a
        // `let` does: the expander grounds a function's body for the
        // calls that are not inlined, and what that leaves is not the
        // predicate a later statement inverts.
        self.session
            .borrow_mut()
            .fn_bindings
            .extend(pre_fn_env.clone());
        self.session.borrow_mut().rec_fn_bindings.extend(pre_fn_env);

        Ok(result)
    }

    /// Runs a script file.
    /// Executes a single command and writes the output.
    pub fn run_command<W: Write>(
        &mut self,
        command: &str,
        mut output: W,
    ) -> ShellResult<()> {
        // Remove trailing semicolon if present (process_statement
        // expects input without the semicolon).
        let command_without_semicolon = command
            .trim_end()
            .strip_suffix(';')
            .unwrap_or(command.trim_end());

        let result = self.process_statement(command_without_semicolon, None)?;

        write!(output, "{}", result)?;
        if !result.ends_with('\n') {
            writeln!(output)?;
        }
        Ok(())
    }

    /// Returns why a `use` of `path` cannot go ahead, or `Ok(())` if it
    /// can.
    ///
    /// The reasons read as the ones an SML system gives: a file that is
    /// not there is "No such file or directory", and a `use` nested more
    /// deeply than "maxUseDepth" allows is "Too many open files", which
    /// is what SML/NJ says when it runs out of file descriptors. A script
    /// that nests that deeply is almost certainly recursing, directly or
    /// indirectly, into a file it is already reading.
    fn check_use(&self, path: &str) -> Result<(), &'static str> {
        if let Some(max) = self.config.max_use_depth
            && max >= 0
            && self.use_depth >= max
        {
            return Err("Too many open files");
        }
        if fs::metadata(self.resolve_use_path(path)).is_err() {
            return Err("No such file or directory");
        }
        Ok(())
    }

    /// Resolves a path from a `use` command relative to the script
    /// directory (if set), otherwise relative to the working directory.
    fn resolve_use_path(&self, path: &str) -> PathBuf {
        let session = self.session.borrow();
        if let Some(script_dir) = &session.config.script_directory {
            script_dir.join(path)
        } else if let Some(dir) = &session.config.directory {
            dir.join(path)
        } else {
            PathBuf::from(path)
        }
    }

    /// Reads a file and executes each statement in the current
    /// shell context, returning the combined output.
    fn execute_use_file(
        &mut self,
        file_path: &Path,
        silent: bool,
    ) -> ShellResult<String> {
        let content = fs::read_to_string(file_path).map_err(|_| {
            Error::FileNotFound(format!(
                "use failed: File not found: {}",
                file_path.display(),
            ))
        })?;
        // Save shell mode — the loaded file might change it (e.g.
        // set("mode", "validate")) but we don't want that to persist
        // after the use returns.
        let saved_mode = self.config.mode;
        let mut output = String::new();
        let mut statement_buffer = String::new();
        for line in content.lines() {
            // Skip expected-output lines (from .smli idempotent
            // format).
            if line.starts_with('>') {
                continue;
            }

            if !silent {
                // Echo the line (including comments).
                output.push_str(line);
                output.push('\n');
            }

            let trimmed = line.trim_end();
            if trimmed.is_empty() {
                continue;
            }
            statement_buffer.push_str(trimmed);
            if is_complete(&statement_buffer) {
                // Remove the trailing semicolon.
                statement_buffer.pop();
                let stmt_output =
                    match self.process_statement(&statement_buffer, None) {
                        Ok(s) => s,
                        Err(e) => format!("{}\n", e),
                    };
                if !silent && !stmt_output.is_empty() {
                    output.push_str(&stmt_output);
                    // A blank line separates a statement's output from
                    // the input that follows, as it does in the
                    // transcript this file's lines are landing in.
                    output.push('\n');
                }
                statement_buffer.clear();
            } else {
                statement_buffer.push('\n');
            }
        }
        // Restore shell mode.
        self.config.mode = saved_mode;
        Ok(output)
    }
}

/// How a description of an uncaught exception begins.
pub const UNCAUGHT_PREFIX: &str = "uncaught exception ";

#[derive(Clone, PartialEq, Debug)]
pub enum MorelError {
    Runtime(BuiltInExn, Span),

    /// Same as [`Self::Runtime`] but with a string payload (e.g. for
    /// `Fail "boom"`). Rendered as
    /// `uncaught exception Fail [Fail: boom]`.
    Runtime2(BuiltInExn, Option<String>, Span),

    /// An exception whose payload describes the failure in full, and is
    /// therefore rendered without the exception's name:
    /// `uncaught exception Constraint [~1 is not a valid nat]`.
    ///
    /// That reads better than `[Constraint: ...]` when the description
    /// is a sentence and the exception carries no value at the Morel
    /// level.
    Described(BuiltInExn, String, Span),

    /// Surfaces a caller error with a custom message (e.g. "not a
    /// discrete type: real" raised by `Range.discreteSetOf`).
    /// Analogous to Java's `IllegalArgumentException`.
    IllegalArgument(String, Span),

    /// A compile-time error surfaced during evaluation, rendered as
    /// `{loc} Error: {msg}` plus a `raised at: {loc}` line. Analogous to
    /// Java's `CompileException` (e.g. `Range.discreteSetOf` on a
    /// non-discrete element type).
    CompileError(String, Span),

    /// Advisory signal that a row sink has completed early and does not
    /// need more rows. Producers may honor this for performance or safely
    /// ignore it. Sinks returning EarlyReturn must be idempotent.
    EarlyReturn,
}

impl Display for MorelError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            MorelError::Runtime(exn, loc) => {
                write!(f, "{}{}", UNCAUGHT_PREFIX, exn)?;
                if let Some(explanation) = exn.explain() {
                    write!(f, " [{}]", explanation)?;
                }
                write!(f, "\n  raised at: {}", loc)
            }
            MorelError::Runtime2(exn, payload, loc) => {
                // A user-raised built-in exception shows its built-in
                // description, as in morel-java and SML/NJ:
                // `raise Bind` prints "uncaught exception Bind
                // [nonexhaustive binding failure]".
                write!(f, "{}{}", UNCAUGHT_PREFIX, exn)?;
                if let Some(msg) = payload {
                    write!(f, " [{}: {}]", exn, msg)?;
                } else if let Some(explanation) = exn.explain() {
                    write!(f, " [{}]", explanation)?;
                }
                write!(f, "\n  raised at: {}", loc)
            }
            MorelError::Described(exn, description, loc) => {
                write!(f, "{}{} [{}]", UNCAUGHT_PREFIX, exn, description)?;
                write!(f, "\n  raised at: {}", loc)
            }
            MorelError::IllegalArgument(msg, loc) => {
                write!(f, "java.lang.IllegalArgumentException: {}", msg)?;
                let loc_str = format!("{}", loc);
                if loc_str.is_empty() {
                    Ok(())
                } else {
                    write!(f, "\n  raised at: {}", loc_str)
                }
            }
            MorelError::CompileError(msg, loc) => {
                write!(f, "{} Error: {}\n  raised at: {}", loc, msg, loc)
            }
            MorelError::EarlyReturn => {
                write!(f, "EarlyReturn (internal signal)")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shell::ScriptRunner;
    use std::io::Cursor;

    #[test]
    fn test_main_creation() {
        let args = vec!["--echo".to_string()];
        let main = Kernel::new(&args);
        assert!(main.config.echo.unwrap());
    }

    /// Runs a simulated interactive session (no tty) and returns body lines
    /// (everything after the version banner line).
    fn run_interactive_piped(input: &str) -> Vec<String> {
        let args = vec!["--banner".to_string(), "--prompt".to_string()];
        let mut shell = Kernel::new(&args);
        let mut output = Vec::new();
        ScriptRunner::new(&mut shell)
            .run(Cursor::new(input.as_bytes()), &mut output)
            .unwrap();
        let out = String::from_utf8(output).unwrap();
        let mut lines: Vec<String> =
            out.split('\n').map(ToString::to_string).collect();
        assert!(
            lines.first().map(|s| s.starts_with("morel-rust version"))
                == Some(true),
            "expected banner line, got: {:?}",
            lines.first()
        );
        lines.remove(0);
        lines
    }

    #[test]
    fn test_interactive_single_stmt() {
        let body = run_interactive_piped("val x = 1;\n");
        assert_eq!(body, vec!["- val x = 1 : int", "- ", ""]);
    }

    #[test]
    fn test_interactive_multi_stmt() {
        let body = run_interactive_piped("val x = 1;\nval y = 2;\n");
        // Each statement gets a '- ' prompt; no input echo; trailing '- '
        // before EOF.
        assert_eq!(
            body,
            vec!["- val x = 1 : int", "- val y = 2 : int", "- ", ""]
        );
    }

    #[test]
    fn test_interactive_multiline_expr() {
        // Multi-line expression in piped mode: SML-NJ shows no '= ' prompt
        // between continuation lines.
        let body = run_interactive_piped("1 +\n  2;\n");
        assert_eq!(body, vec!["- val it = 3 : int", "- ", ""]);
    }

    #[test]
    fn test_interactive_comment_only() {
        // Comment-only input is swallowed; only prompts remain.
        let body = run_interactive_piped("(* hi *)\n");
        // In piped mode, once statement buffer is non-empty we suppress
        // the continuation prompt, so we see a single '- ' prefix plus the
        // EOF-terminating newline.
        assert_eq!(body, vec!["- ", ""]);
    }

    #[test]
    fn test_interactive_no_bare_echo() {
        // The input line must NOT appear echoed back in the output:
        // the terminal (in real tty use) echoes, and piped mode matches
        // SML-NJ by not echoing either. This is the core fix.
        let input = "val x = 42;\n";
        let body_joined = run_interactive_piped(input).join("\n");
        assert!(
            !body_joined.contains("val x = 42;"),
            "input line should not be echoed back, got: {}",
            body_joined
        );
        // But the evaluated result should still be present.
        assert!(body_joined.contains("val x = 42 : int"));
    }

    #[test]
    fn test_simple_expression() {
        let args = Vec::new();
        let mut main = Kernel::new(&args);
        let input = "42;";
        let mut output = Vec::new();

        let cursor = Cursor::new(input.as_bytes());
        ScriptRunner::new(&mut main)
            .run(cursor, &mut output)
            .unwrap();

        let output_str = String::from_utf8(output).unwrap();
        assert!(output_str.contains("42"));
    }

    #[test]
    fn test_environment() {
        let mut env = Environment::new();
        let val = Val::String("42".into());
        env.bind("x".to_string(), &val);
        assert_eq!(env.get("x"), Some(&val));
    }

    #[test]
    fn test_line_mode() {
        let mut shell = Kernel::new(&[]);
        let mut result;

        let in_1 = "val x = 5\n\
            and y = 6\n";
        let out_1 = "val x = 5 : int\n\
            val y = 6 : int\n";
        result = shell.process_statement(in_1, None).unwrap();
        assert_eq!(result, out_1);

        let in_2 = "x + y\n";
        let out_2 = "val it = 11 : int\n";
        result = shell.process_statement(in_2, None).unwrap();
        assert_eq!(result, out_2);
    }
}
