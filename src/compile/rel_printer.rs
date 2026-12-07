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

//! Prints a relational tree.
//!
//! The text is `spec.md` §6 on morel-java's `julianhyde/449-tree`
//! branch, and it is the cross-implementation contract: the same query
//! prints the same text in morel-java, morel-rust and morel-go. It is
//! what `Sys.planOf` returns.
//!
//! The invariant that makes the text parseable is that **a relational
//! operator is the first non-whitespace on its line**. One node per
//! line, its inputs two spaces further in, its arguments in brackets in
//! the order the datatype lists them, and an argument that is absent --
//! an inner join's kind, a `true` condition -- omitted.
//!
//! After the operator come the ids the node binds, which are in scope
//! in its arguments: one for a filter, a projection, a group or a sort,
//! two for a join, none for a set operator, and `$ordinal` where the
//! node counts its elements. An id is named after the binder whose
//! collection it ranges over -- `filter e [#deptno e > 20]` for `from e
//! in emps where e.deptno > 20` -- and an id no binder names is `r`. A
//! name is numbered, `r_1`, only where it would otherwise be the name of
//! an id or a variable already in scope.
//!
//! Two numbering sequences run through the text, and both are
//! properties of the text rather than of any node: `t$0`, `t$1`, ...
//! for a type too long to print in full, listed once in a legend at the
//! end; and `v$0`, `v$1`, ... for the binders the compiler generated,
//! numbered by first occurrence so that the text depends on the query
//! and nothing else. An implementation that built the text by
//! concatenating what its children returned would get both wrong, and
//! get them wrong silently, because each child would start again at
//! zero -- so there is one writer, and it is threaded through.

// Nothing builds a relational tree yet -- the translator is milestone
// R5 of plan.md -- so nothing outside the tests calls this. Remove when
// R5 lands.
#![allow(dead_code)]

use crate::compile::core::{
    Decl, Expr, Match, ORDINAL, Pat, PatField, Rel, id_name, is_char_extent,
    local_datatype, needs_brackets_as_function, written_infix,
};
use crate::compile::free_finder::free_names_in;
use crate::compile::lindig::{self, Doc};
use crate::compile::types::{Label, Type};
use crate::compile::{rel_lowerer, rel_translator};
use crate::eval::val::Val;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::iter::once;
use std::ptr;
use std::rc::Rc;

/// A type longer than this is replaced by a reference and printed once
/// in the legend.
///
/// A character count, rather than a rule about the type's shape,
/// because three implementations must agree on which types are
/// abbreviated and they already agree on the text of a type. It sits
/// above `int option list` and `{a:int, b:int} list`, and below a
/// three-field record.
const MONIKER_LIMIT: usize = 24;

/// Returns a declaration as `Sys.planEx` prints it: `val it =` and
/// the tree below it, indented two, where the value is a query; the
/// value laid out to the width, with the relations inside it broken
/// out below, where it is not.
///
/// A relational operator is the first non-whitespace on its line, so
/// a tree cannot follow an `=` on the same line. Otherwise every plan
/// of a query would begin `val it = r$0` and its one interesting line
/// would be an indirection.
pub fn plan_decl(decl: &Decl, line_width: usize) -> String {
    // A `fun` that does not call itself prints as a `val`, as in
    // morel-java.
    let non_recursive = decl.as_non_recursive();
    let Decl::NonRecVal(bind) = non_recursive.as_ref().unwrap_or(decl) else {
        return format!("{}", decl);
    };
    let value = match &bind.expr {
        Expr::From(t, steps) => rel_translator::translate(steps, t)
            .unwrap_or_else(|| bind.expr.clone()),
        other => rel_translator::trees_within(other),
    };
    let previous = FRAGMENTS.with(|cell| {
        cell.replace(Some(Fragments {
            outer: free_names_in(&value),
            index: HashMap::new(),
            defs: Vec::new(),
            ids: HashMap::new(),
            binders: HashMap::new(),
        }))
    });
    let value = number_binders(&value, &[]);
    let mut w = Writer::new(true, line_width);
    let is_tree = matches!(&value, Expr::Rel(_, _));
    if is_tree {
        let _ = writeln!(w.out, "val {} =", bind.pat);
        w.node(&value, 2);
    } else {
        // The value may start on the next line, indented two, which
        // is what a `let` wants: `let` belongs at the head of a line
        // of its own, not trailing an `=`.
        let head = lindig::text(&format!("val {} =", bind.pat));
        let doc = lindig::group(lindig::nest(
            2,
            lindig::hcat(vec![head, lindig::line(), doc(&value)]),
        ));
        w.out.push_str(&lindig::render(line_width as i32, doc));
        w.out.push('\n');
    }
    let has_fragments = fragment(0).is_some();
    let text = w.finish();
    FRAGMENTS.with(|cell| cell.replace(previous));
    if is_tree || has_fragments {
        // A tree is written a line per node, and the last line ends
        // as the others do; so do the trees broken out below an
        // expression. An expression alone is written as one line,
        // which the newline the writer puts after it does not
        // belong to.
        return text;
    }
    text.trim_end_matches('\n').to_string()
}

/// Returns an expression that is not a query, but holds one, as
/// `Sys.planOf` prints it: the expression laid out to the width, with
/// each query inside it broken out as `r$0`, `r$1` and so on, and their
/// trees below, as [`plan_decl`] prints a declaration's value. Returns
/// `None` if the expression holds no query that translates.
pub fn plan_expr(exp: &Expr, line_width: usize) -> Option<String> {
    let value = rel_translator::trees_within(exp);
    let previous = FRAGMENTS.with(|cell| {
        cell.replace(Some(Fragments {
            outer: free_names_in(&value),
            index: HashMap::new(),
            defs: Vec::new(),
            ids: HashMap::new(),
            binders: HashMap::new(),
        }))
    });
    let value = number_binders(&value, &[]);
    let mut w = Writer::new(true, line_width);
    w.out
        .push_str(&lindig::render(line_width as i32, doc(&value)));
    w.out.push('\n');
    let has_fragments = fragment(0).is_some();
    let text = w.finish();
    FRAGMENTS.with(|cell| cell.replace(previous));
    has_fragments.then_some(text)
}

/// Returns the plan of the tree rooted at `exp`.
///
/// With `with_types`, every node line ends in its collection type,
/// which is what `Sys.planOf` prints; without, the tree alone.
pub fn plan(exp: &Expr, with_types: bool, line_width: usize) -> String {
    // A relation reached from inside an expression prints as a
    // reference, and `Display` is what prints it. Rust's `Display`
    // carries no state of its own, so the list the reference goes into
    // lives here, where both this function and `Display` can reach it,
    // and stands for the writer morel-java threads through its
    // `unparse`. It is put back afterwards, so an expression printed
    // anywhere else prints as it always did.
    let previous = FRAGMENTS.with(|cell| {
        cell.replace(Some(Fragments {
            outer: free_names_in(exp),
            index: HashMap::new(),
            defs: Vec::new(),
            ids: HashMap::new(),
            binders: HashMap::new(),
        }))
    });
    let mut w = Writer::new(with_types, line_width);
    w.node(exp, 0);
    let text = w.finish();
    FRAGMENTS.with(|cell| cell.replace(previous));
    text
}

thread_local! {
    /// The relations broken out of the plan being printed, or `None`
    /// when no plan is being printed.
    static FRAGMENTS: RefCell<Option<Fragments>> =
        const { RefCell::new(None) };
}

/// The relations a plan broke out of the expressions they appeared in.
struct Fragments {
    /// What is bound outside the plan. A fragment declares what it
    /// reads from outside itself, but only what a reader of the plan
    /// could not otherwise resolve: `scott` is bound outside the whole
    /// plan, and every fragment would name it.
    outer: BTreeSet<String>,
    /// Where each relation sits in `defs`, by its address in the tree.
    /// Addressed rather than compared: two structurally equal
    /// subqueries are two subqueries, and giving them one reference
    /// would say they are one.
    index: HashMap<usize, usize>,
    /// The relations broken out, in the order they were first referred
    /// to, each with the text that stands for it.
    defs: Vec<(Rc<Expr>, String)>,
    /// The name each node's id prints under, by the row's own name,
    /// which is unique: `e` for `$e$12`, `$ordinal` for a position. A
    /// row is read outside its node -- in a dependent join's right
    /// input, and in a fragment's header -- under the same name.
    ids: HashMap<String, String>,
    /// How many binders of each name -- a function's or a `case` arm's
    /// variable -- the plan has printed so far. The first binder of a
    /// name prints as the name; each later one, as the name with the
    /// next suffix, `x_1`, so two variables that a plan holds are never
    /// written alike.
    binders: HashMap<String, usize>,
}

/// Returns the name a row prints under, or `None` for a name that is
/// not a row's.
fn printed_id(name: &str) -> Option<String> {
    FRAGMENTS.with(|cell| {
        cell.borrow()
            .as_ref()
            .and_then(|f| f.ids.get(name).cloned())
    })
}

/// Records the name a row prints under.
fn record_id(name: &str, printed: &str) {
    FRAGMENTS.with(|cell| {
        if let Some(f) = cell.borrow_mut().as_mut() {
            f.ids.insert(name.to_string(), printed.to_string());
        }
    });
}

/// Returns the reference a relation prints as, breaking it out of the
/// plan if this is the first mention of it, or `None` where no plan is
/// being printed.
///
/// Asked when the relation is first referred to, which is the only
/// moment it needs to be known and the only moment we know the relation
/// is being broken out at all.
pub(crate) fn rel_ref(exp: &Expr) -> Option<String> {
    FRAGMENTS.with(|cell| {
        let mut slot = cell.borrow_mut();
        let fragments = slot.as_mut()?;
        let key = exp as *const Expr as usize;
        if let Some(i) = fragments.index.get(&key) {
            return Some(fragments.defs[*i].1.clone());
        }
        let i = fragments.defs.len();
        let text = header(i, exp, &fragments.outer, &fragments.ids);
        fragments.index.insert(key, i);
        fragments.defs.push((Rc::new(exp.clone()), text.clone()));
        Some(text)
    })
}

/// Returns the `i`th relation a plan broke out, and its header.
fn fragment(i: usize) -> Option<(Rc<Expr>, String)> {
    FRAGMENTS.with(|cell| {
        let slot = cell.borrow();
        let fragments = slot.as_ref()?;
        fragments
            .defs
            .get(i)
            .map(|(rel, text)| (Rc::clone(rel), text.clone()))
    })
}

/// Returns the text that stands for a fragment, at the reference and at
/// the definition alike: `r$N`, or `r$N[v$0, v$1]` where it reads
/// something from outside itself.
///
/// The list is transitive without trying, because a fragment nested
/// inside this one is part of its subtree however far away it is
/// printed, and its free names are free here too.
///
/// The order here is provisional: [`renumber`] settles it, once the
/// binders have the numbers the text gives them rather than the ones
/// their maker handed out.
fn header(
    i: usize,
    exp: &Expr,
    outer: &BTreeSet<String>,
    ids: &HashMap<String, String>,
) -> String {
    let free = free_names_in(exp);
    let mut names: Vec<String> = free
        .iter()
        .filter(|name| !outer.contains(*name))
        .map(|name| ids.get(name).cloned().unwrap_or_else(|| name.clone()))
        .collect();
    names.sort_by(|a, b| compare_generated(a, b));
    if names.is_empty() {
        format!("r${}", i)
    } else {
        format!("r${}[{}]", i, names.join(", "))
    }
}

/// Orders generated names by their number rather than as text, so that
/// `v$2` comes before `v$10`.
fn compare_generated(a: &str, b: &str) -> Ordering {
    match (a.find('$'), b.find('$')) {
        (Some(i), Some(j)) if i == j && a[..i] == b[..j] => {
            match (a[i + 1..].parse::<usize>(), b[j + 1..].parse::<usize>()) {
                (Ok(m), Ok(n)) => m.cmp(&n),
                _ => a.cmp(b),
            }
        }
        _ => a.cmp(b),
    }
}

/// Builds the text of one plan.
///
/// There is one of these per plan, not one per node: the numbering
/// sequences span the whole text, a tree nested inside another tree's
/// expressions included.
struct Writer {
    out: String,
    with_types: bool,
    /// Width at which a node's own line wraps, the session's
    /// `lineWidth`. Nothing else in the text depends on it: the nodes,
    /// their indentation and every number are the same at any width, so
    /// a plan read at another width is the same plan, folded
    /// differently.
    line_width: usize,
    /// Monikers that have been given a `t$N`, in the order they were
    /// first seen, which is the order they are numbered and listed.
    type_refs: Vec<String>,
    /// The nodes opened for printing, kept until the plan is done. A
    /// relation in one is broken out by its address, and an address
    /// freed and used again by another would give that one the first
    /// one's reference.
    opened: Vec<Rc<Rel>>,
    /// The names of the ids in scope where the writer is: the enclosing
    /// nodes' while a node's line is written, and a join's left id while
    /// its right input is. A node's id is named so as not to be one of
    /// them.
    visible: Vec<String>,
}

impl Writer {
    fn new(with_types: bool, line_width: usize) -> Writer {
        Writer {
            out: String::new(),
            with_types,
            line_width,
            type_refs: Vec::new(),
            opened: Vec::new(),
            visible: Vec::new(),
        }
    }

    /// Writes one node, and its inputs below it.
    fn node(&mut self, exp: &Expr, indent: usize) {
        let scope = self.visible.len();
        let (mut docs, t) = match exp {
            Expr::Rel(t, rel) => {
                let mut docs = vec![lindig::text(rel.op_name())];
                // The ids the node binds, which are in scope in its
                // arguments.
                for name in self.bind_ids(rel) {
                    docs.push(lindig::text(&format!(" {}", name)));
                    self.visible.push(name);
                }
                let open = Rc::new(opened(rel, &self.visible));
                self.opened.push(Rc::clone(&open));
                for arg in args(&open, rel) {
                    docs.push(lindig::text(" ["));
                    docs.push(arg);
                    docs.push(lindig::text("]"));
                }
                self.visible.truncate(scope);
                (docs, t.clone())
            }
            // A leaf is an ordinary expression, and prints as one; a
            // row it reads, as a dependent join's right input reads the
            // left, prints under its id's name.
            leaf => (vec![doc(&renamed(leaf, &self.visible))], leaf.type_()),
        };
        if let Some(suffix) = self.type_suffix(&t) {
            docs.push(lindig::text(&suffix));
        }
        self.out.push_str(&wrap(docs, indent, self.line_width));
        self.out.push('\n');
        if let Expr::Rel(_, rel) = exp {
            for (i, input) in rel.inputs().into_iter().enumerate() {
                // The right input is evaluated once per left element,
                // and may read it.
                if let (Rel::Join(_, rows, ..), 1) = (rel.as_ref(), i)
                    && let Some(left) = printed_id(&rows.left)
                {
                    self.visible.push(left);
                }
                self.node(input, indent + 2);
                self.visible.truncate(scope);
            }
        }
    }

    /// Gives each id a node binds the name it prints under, and returns
    /// the names.
    ///
    /// An id named after a binder prints as the binder, `e` for `from e
    /// in emps`; any other prints as `r`; a position prints as
    /// `$ordinal`. A name is numbered -- `e_1` -- only if an id of that
    /// name is in scope, the node binds two, or a variable of that name
    /// occurs where the id is in scope, as `r` does in `yield x + y +
    /// r`. So the names are a function of the tree, not of the names its
    /// maker gave the rows.
    fn bind_ids(&mut self, rel: &Rel) -> Vec<String> {
        let (rows, ordinal): (Vec<&String>, Option<&String>) = match rel {
            Rel::Filter(row, ..)
            | Rel::Group(row, ..)
            | Rel::Project(row, ..)
            | Rel::Sort(row, ..) => (vec![&row.name], row.ordinal.as_ref()),
            Rel::Join(_, rows, ..) => {
                (vec![&rows.left, &rows.right], rows.ordinal.as_ref())
            }
            _ => (vec![], None),
        };
        if rows.is_empty() {
            return vec![];
        }
        let vars = vars_in_scope(rel);
        let mut names: Vec<String> = Vec::new();
        for row in rows {
            let base = id_name(row).unwrap_or("r");
            let mut candidate = base.to_string();
            let mut i = 1;
            while self.visible.contains(&candidate)
                || names.contains(&candidate)
                || vars.contains(&candidate)
            {
                candidate = format!("{}_{}", base, i);
                i += 1;
            }
            record_id(row, &candidate);
            names.push(candidate);
        }
        if let Some(o) = ordinal {
            record_id(o, ORDINAL);
            names.push(ORDINAL.to_string());
        }
        names
    }

    /// Returns the ` : type` a node's line ends with, as a moniker or a
    /// reference to one, or `None` where the plan carries no types.
    fn type_suffix(&mut self, t: &Rc<Type>) -> Option<String> {
        if !self.with_types {
            return None;
        }
        let moniker = format!("{}", t);
        if moniker.len() <= MONIKER_LIMIT {
            return Some(format!(" : {}", moniker));
        }
        // Two types that print the same moniker share a reference,
        // because the moniker is all the plan says about them.
        let i = self
            .type_refs
            .iter()
            .position(|m| *m == moniker)
            .unwrap_or_else(|| {
                self.type_refs.push(moniker);
                self.type_refs.len() - 1
            });
        Some(format!(" : t${}", i))
    }

    /// Returns the finished text: the tree, the fragments broken out
    /// of it, then the legend, then the binders renumbered.
    fn finish(mut self) -> String {
        // The list grows while it is walked, because a fragment may
        // itself hold a relation that has to be broken out. Index, do
        // not iterate.
        let mut i = 0;
        while let Some((rel, text)) = fragment(i) {
            self.out.push('\n');
            let _ = writeln!(self.out, "{} =", text);
            self.node(&rel, 2);
            i += 1;
        }
        if !self.type_refs.is_empty() {
            self.out.push('\n');
            for (i, moniker) in self.type_refs.iter().enumerate() {
                let _ = writeln!(self.out, "t${} {}", i, moniker);
            }
        }
        renumber(&self.out)
    }
}

/// Lays out one node's line, folded where it does not fit.
///
/// A continuation is indented four from the node, which is how a
/// reader -- and a parser -- tells a continuation from a grandchild:
/// after a node at indent *d*, the run of lines at *d + 4* before the
/// first line at *d + 2* belongs to that node.
fn wrap(docs: Vec<Doc>, indent: usize, line_width: usize) -> String {
    let spaces = format!("{:indent$}", "", indent = indent);
    let doc = lindig::nest(
        (indent + 4) as i32,
        lindig::hcat(once(lindig::text(&spaces)).chain(docs).collect()),
    );
    lindig::render(line_width as i32, doc)
}

/// Renders an expression as a document, with a group wherever its text
/// may break.
///
/// Only a construct that holds a break point has an arm of its own;
/// everything else is its `Display` text, which is what a document with
/// no break point renders to anyway. That is also the contract:
/// rendered at a width nothing exceeds, this gives back exactly what
/// `Display` gives, so a line that fits is character for character the
/// line an unwrapped printer would write.
fn doc(e: &Expr) -> Doc {
    doc_bounded(e, 0, 0)
}

/// Builds the document for a declaration in a `let`. A value that is a
/// relation is written in place, as a tree on the lines below `val p
/// =`, indented two, followed by a line of its own; any other value
/// may break after the `=`; any other declaration is its `Display`
/// text.
fn decl_doc(decl: &Decl) -> Doc {
    if let Decl::NonRecVal(bind) = decl
        && let Expr::Rel(..) = &bind.expr
    {
        // A tree's lines are not folded to fit, as morel-java's are
        // not.
        let mut w = Writer::new(true, i32::MAX as usize);
        w.node(&bind.expr, 0);
        let mut lines = Vec::new();
        for line in w.out.lines() {
            lines.push(lindig::hard_line());
            lines.push(lindig::text(line));
        }
        return lindig::hcat(vec![
            lindig::text(&format!("val {} =", bind.pat)),
            lindig::nest(2, lindig::hcat(lines)),
            lindig::hard_line(),
        ]);
    }
    // Any other value may start on the next line, indented two.
    if let Decl::NonRecVal(bind) = decl {
        return lindig::group(lindig::nest(
            2,
            lindig::hcat(vec![
                lindig::text(&format!("val {} =", bind.pat)),
                lindig::line(),
                doc(&bind.expr),
            ]),
        ));
    }
    lindig::text(&format!("{}", decl))
}

/// Builds the document for `e` inside an operator context whose
/// precedence bounds are `left` and `right`, so that an operand is
/// bracketed exactly where [`Display`] brackets it.
fn doc_bounded(e: &Expr, left: u8, right: u8) -> Doc {
    match e {
        // `let`, its declaration, `in`, its body and `end`, each on a
        // line, with the declaration and the body indented two. One
        // group, so they are taken together; nests rather than groups
        // inside it, so the two that are indented do not decide for
        // themselves. `let` heads the thing it introduces, and does not
        // trail an `=`.
        Expr::Let(_, decls, body) => {
            // A `let` that declares a datatype is written as morel-java
            // writes its `local`: `local datatype tree in … end`, with
            // the body where it would be on its own.
            if let Some(head) = local_datatype(decls) {
                return lindig::hcat(vec![
                    lindig::text(&head),
                    doc(body),
                    lindig::text(" end"),
                ]);
            }
            let mut head = vec![lindig::text("let")];
            for (i, decl) in decls.iter().enumerate() {
                if i > 0 {
                    head.push(lindig::text(";"));
                }
                head.push(lindig::line());
                head.push(decl_doc(decl));
            }
            lindig::group(lindig::hcat(vec![
                lindig::nest(2, lindig::hcat(head)),
                lindig::line(),
                lindig::text("in"),
                lindig::nest(2, lindig::hcat(vec![lindig::line(), doc(body)])),
                lindig::line(),
                lindig::text("end"),
            ]))
        }
        // A function of one arm is `fn`, its parameter and its body,
        // which may break. A parameter that is not a name is matched by
        // a `case`, as in morel-java's Core, where a function binds one
        // name: `fn (b, xs) => e` is `fn v => case v of (b, xs) => e`.
        Expr::Fn(t, arms, span) if arms.len() == 1 => {
            let arm = &arms[0];
            let (param, body) = match &arm.pat {
                Pat::Identifier(..) | Pat::Wildcard(_) => {
                    (format!("{}", arm.pat), doc(&arm.expr))
                }
                pat => {
                    let v = "v".to_string();
                    let param_t = match t.as_ref() {
                        Type::Fn(p, _) => p.clone(),
                        _ => pat.type_(),
                    };
                    let case = Expr::Case(
                        arm.expr.type_(),
                        Box::new(Expr::Identifier(param_t, v.clone())),
                        vec![arm.clone()],
                        span.clone(),
                    );
                    (v, doc(&case))
                }
            };
            lindig::hcat(vec![lindig::text(&format!("fn {} => ", param)), body])
        }
        // A `case` that does not fit puts each arm after the first on a
        // line of its own, behind the `|` that introduces it. `if`
        // reaches here too: it is a `case` over `true` and `false` by
        // the time a plan sees it, which is where an `if` breaks.
        Expr::Case(_, subject, arms, _) => {
            let mut inner =
                vec![lindig::text("case "), doc(subject), lindig::text(" of ")];
            for (i, arm) in arms.iter().enumerate() {
                if i > 0 {
                    inner.push(lindig::line());
                    inner.push(lindig::text("| "));
                }
                inner.push(lindig::text(&format!("{} => ", arm.pat)));
                inner.push(doc(&arm.expr));
            }
            lindig::group(lindig::nest(2, lindig::hcat(inner)))
        }
        Expr::Apply(_, fx, arg, _) => {
            if let Expr::Literal(_, Val::Fn(func)) = fx.as_ref()
                && let Expr::Tuple(_, args) = arg.as_ref()
                && args.len() == 2
                && let Some((op, op_left, op_right)) = func.infix_op()
                && written_infix(func, op)
            {
                let wrap = left > op_left || op_right < right;
                let (left, right) = if wrap { (0, 0) } else { (left, right) };
                let a0 = doc_bounded(&args[0], left, op_left);
                let a1 = doc_bounded(&args[1], op_right, right);
                // `andalso` and `orelse` chain, and a plan's conditions
                // are mostly made of them, so they are where a long
                // line is worth breaking. Each is a group of its own,
                // so an outer one breaks before an inner one does, and
                // a condition that fits stays on its line.
                let joined = if op == "andalso" || op == "orelse" {
                    lindig::group(lindig::hcat(vec![
                        a0,
                        lindig::line(),
                        lindig::text(&format!("{} ", op)),
                        a1,
                    ]))
                } else {
                    lindig::hcat(vec![
                        a0,
                        lindig::text(&format!(" {} ", op)),
                        a1,
                    ])
                };
                return if wrap {
                    lindig::hcat(vec![
                        lindig::text("("),
                        joined,
                        lindig::text(")"),
                    ])
                } else {
                    joined
                };
            }
            // Negation is a prefix operator, written before its one
            // operand, `~ $0`; it binds more tightly than any binary
            // operator, so `~ $0 + 1` needs no brackets and
            // `~ ($0 + 1)` keeps them.
            if let Expr::Literal(_, Val::Fn(func)) = fx.as_ref()
                && !func.takes_pair()
                && func
                    .op_name()
                    .unwrap_or_else(|| func.name())
                    .trim_start_matches("op ")
                    == "~"
            {
                let operand = match arg.as_ref() {
                    Expr::Identifier(_, _) | Expr::Literal(_, _) => doc(arg),
                    _ => lindig::hcat(vec![
                        lindig::text("("),
                        doc(arg),
                        lindig::text(")"),
                    ]),
                };
                return lindig::beside(lindig::text("~ "), operand);
            }
            // An argument is bracketed unless it is written as an atom
            // already, and a function unless it is one, which is
            // `Display`'s rule.
            let fx_doc = if needs_brackets_as_function(fx) {
                lindig::hcat(vec![
                    lindig::text("("),
                    doc(fx),
                    lindig::text(")"),
                ])
            } else {
                doc(fx)
            };
            match arg.as_ref() {
                Expr::Identifier(_, _)
                | Expr::Literal(_, _)
                | Expr::RecordSelector(_, _)
                | Expr::Tuple(_, _) => {
                    lindig::hcat(vec![fx_doc, lindig::text(" "), doc(arg)])
                }
                _ => lindig::hcat(vec![
                    fx_doc,
                    lindig::text(" ("),
                    doc(arg),
                    lindig::text(")"),
                ]),
            }
        }
        // A record or a tuple may break after a comma, one field to a
        // line, which is the other place a plan's lines get long.
        Expr::Tuple(t, elems) => {
            let mut inner = Vec::new();
            if let Type::Record(_, fields) = t.as_ref() {
                inner.push(lindig::text("{"));
                for (i, (label, e)) in
                    fields.keys().zip(elems.iter()).enumerate()
                {
                    if i > 0 {
                        inner.push(lindig::text(","));
                        inner.push(lindig::line());
                    }
                    inner.push(lindig::text(&format!("{} = ", label)));
                    inner.push(doc(e));
                }
                inner.push(lindig::text("}"));
            } else {
                inner.push(lindig::text("("));
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        inner.push(lindig::text(","));
                        inner.push(lindig::line());
                    }
                    inner.push(doc(e));
                }
                inner.push(lindig::text(")"));
            }
            lindig::group(lindig::hcat(inner))
        }
        // A list does not break between its elements, as morel-java's
        // does not; an element may break within itself.
        Expr::List(_, elems) => {
            if is_char_extent(elems) {
                return lindig::text("extent \"char\"");
            }
            let mut inner = vec![lindig::text("[")];
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    inner.push(lindig::text(", "));
                }
                inner.push(doc(e));
            }
            inner.push(lindig::text("]"));
            lindig::hcat(inner)
        }
        Expr::Aggregate(_, a0, a1, _) => {
            lindig::hcat(vec![doc(a0), lindig::text(" over "), doc(a1)])
        }
        Expr::Raise(_, a, _) => {
            lindig::hcat(vec![lindig::text("raise "), doc(a)])
        }
        _ => lindig::text(&format!("{}", e)),
    }
}

/// Returns a node's arguments, in the order the datatype lists them.
/// An argument that says nothing is left out: an inner join's kind, a
/// join's `true` condition, an empty aggregate list, and the `all` of a
/// set operator that does keep duplicates.
///
/// `rel` is the node [`opened`], so that its rows print under the
/// names of its ids; `original` is the node as it was, which says
/// whether a projection builds the element it was given.
fn args(rel: &Rel, original: &Rel) -> Vec<Doc> {
    match rel {
        Rel::Filter(_, _, condition) => vec![doc(condition)],
        // A projection that builds the element it was given says
        // nothing, so it has no argument, as `spec.md` §6.3 lists
        // alongside an inner join's kind and a `true` condition.
        Rel::Project(_, _, e) => match original {
            Rel::Project(row, _, e0)
                if matches!(e0.as_ref(),
                    Expr::Identifier(_, name) if *name == row.name) =>
            {
                vec![]
            }
            _ => vec![doc(e)],
        },
        Rel::Sort(_, _, e) => vec![doc(e)],
        Rel::Skip(_, n) | Rel::Take(_, n) => vec![doc(n)],
        Rel::Unorder(_) => vec![],
        Rel::Group(_, _, keys, aggregates) => {
            let mut v = vec![labelled(keys)];
            if !aggregates.is_empty() {
                v.push(labelled(aggregates));
            }
            v
        }
        Rel::Join(kind, _, condition, _, _) => {
            let mut v = Vec::new();
            if let Some(name) = kind.name() {
                v.push(lindig::text(name));
            }
            if !is_true(condition) {
                v.push(doc(condition));
            }
            v
        }
        Rel::Except(distinct, _)
        | Rel::Intersect(distinct, _)
        | Rel::Union(distinct, _) => {
            if *distinct {
                vec![]
            } else {
                vec![lindig::text("all")]
            }
        }
    }
}

/// Returns a node with the rows its expressions read renamed to the
/// names they print under, in its own expressions only: a node nested in
/// one prints as a fragment of its own, and is renamed when it is
/// printed.
fn opened(rel: &Rel, visible: &[String]) -> Rel {
    // An input is printed as a node of its own, and renamed there;
    // renaming it here too would number its binders twice.
    let inputs = rel.inputs();
    rel.map_children(&|e| match e {
        Expr::Rel(..) => e.clone(),
        _ if inputs.iter().any(|x| ptr::eq(*x, e)) => e.clone(),
        _ => renamed(e, visible),
    })
}

/// Returns an expression with the rows it reads renamed to the names
/// they print under, stopping at a nested node.
///
/// The variables it binds are numbered too, so that no two binders of a
/// name in the plan print alike, and none prints as an id in `visible`.
fn renamed(e: &Expr, visible: &[String]) -> Expr {
    let mut e = e.clone();
    for name in free_names_in(&e) {
        if let Some(printed) = printed_id(&name) {
            e = rename_here(&e, &name, &printed);
        }
    }
    number_binders(&e, visible)
}

/// Returns `e` with each variable that a function or a `case` arm binds
/// renamed, where an earlier binder of the plan has its name, to the
/// name with the next suffix: `x_1`, `x_2`. A suffix that would make it
/// the name an id in `visible` prints under is skipped. Stops at a
/// nested node, which is numbered when it is printed.
fn number_binders(e: &Expr, visible: &[String]) -> Expr {
    let arms = |matches: &[Match]| -> Vec<Match> {
        matches
            .iter()
            .map(|m| {
                let mut names = Vec::new();
                m.pat.for_each_id_pat(&mut |(_, name): (&Type, &str)| {
                    names.push(name.to_string())
                });
                let mut pat = m.pat.clone();
                let mut body = m.expr.clone();
                for name in names {
                    if let Some(to) = next_binder_name(&name, visible) {
                        pat = rename_pat(&pat, &name, &to);
                        body = rename_free(&body, &name, &to);
                    }
                }
                Match {
                    pat,
                    expr: number_binders(&body, visible),
                }
            })
            .collect()
    };
    match e {
        Expr::Rel(..) => e.clone(),
        Expr::Fn(t, matches, span) => {
            Expr::Fn(t.clone(), arms(matches), span.clone())
        }
        Expr::Case(t, scrutinee, matches, span) => {
            let scrutinee = number_binders(scrutinee, visible);
            Expr::Case(
                t.clone(),
                Box::new(scrutinee),
                arms(matches),
                span.clone(),
            )
        }
        _ => rel_lowerer::map_children(e, &|x| number_binders(x, visible)),
    }
}

/// Counts a binder of `name`, and returns the name it prints under if
/// that is not `name` itself, or `None` outside a plan.
fn next_binder_name(name: &str, visible: &[String]) -> Option<String> {
    if name.starts_with('$') {
        return None;
    }
    FRAGMENTS.with(|cell| {
        let mut slot = cell.borrow_mut();
        let f = slot.as_mut()?;
        let n = f.binders.entry(name.to_string()).or_insert(0);
        let mut i = *n;
        *n += 1;
        if i == 0 {
            return None;
        }
        loop {
            let candidate = format!("{}_{}", name, i);
            if !visible.contains(&candidate) {
                return Some(candidate);
            }
            i += 1;
            *n = (*n).max(i + 1);
        }
    })
}

/// Returns a pattern with the variable `from` renamed `to`.
fn rename_pat(p: &Pat, from: &str, to: &str) -> Pat {
    let r = |q: &Pat| rename_pat(q, from, to);
    match p {
        Pat::Identifier(t, name) if name == from => {
            Pat::Identifier(t.clone(), to.to_string())
        }
        Pat::As(t, name, q) => {
            let name = if name == from { to } else { name };
            Pat::As(t.clone(), name.to_string(), Box::new(r(q)))
        }
        Pat::Constructor(t, name, q) => Pat::Constructor(
            t.clone(),
            name.clone(),
            q.as_ref().map(|q| Box::new(r(q))),
        ),
        Pat::Tuple(t, ps) => Pat::Tuple(t.clone(), ps.iter().map(r).collect()),
        Pat::List(t, ps) => Pat::List(t.clone(), ps.iter().map(r).collect()),
        Pat::Record(t, fields, ellipsis) => Pat::Record(
            t.clone(),
            fields
                .iter()
                .map(|f| match f {
                    PatField::Labeled(label, q) => {
                        PatField::Labeled(label.clone(), Box::new(r(q)))
                    }
                    PatField::Anonymous(q) => {
                        PatField::Anonymous(Box::new(r(q)))
                    }
                })
                .collect(),
            *ellipsis,
        ),
        Pat::Cons(t, h, tl) => {
            Pat::Cons(t.clone(), Box::new(r(h)), Box::new(r(tl)))
        }
        _ => p.clone(),
    }
}

/// Returns `e` with each free occurrence of the variable `from` renamed
/// `to`: not inside an arm that binds `from` again, nor a `let` that
/// does, nor a nested node.
fn rename_free(e: &Expr, from: &str, to: &str) -> Expr {
    let binds = |p: &Pat| {
        let mut b = false;
        p.for_each_id_pat(&mut |(_, name): (&Type, &str)| b |= name == from);
        b
    };
    let arms = |matches: &[Match]| -> Vec<Match> {
        matches
            .iter()
            .map(|m| Match {
                pat: m.pat.clone(),
                expr: if binds(&m.pat) {
                    m.expr.clone()
                } else {
                    rename_free(&m.expr, from, to)
                },
            })
            .collect()
    };
    match e {
        Expr::Identifier(t, name) if name == from => {
            Expr::Identifier(t.clone(), to.to_string())
        }
        Expr::Rel(..) => e.clone(),
        Expr::Fn(t, matches, span) => {
            Expr::Fn(t.clone(), arms(matches), span.clone())
        }
        Expr::Case(t, scrutinee, matches, span) => Expr::Case(
            t.clone(),
            Box::new(rename_free(scrutinee, from, to)),
            arms(matches),
            span.clone(),
        ),
        // A `let` that binds the name again is left alone, its
        // declarations included; a plan's `let` is rare, and leaving
        // a name as it is cannot make it read another variable.
        Expr::Let(_, decls, _)
            if decls.iter().any(|d| match d {
                Decl::NonRecVal(b) => binds(&b.pat),
                Decl::RecVal(bs) => bs.iter().any(|b| binds(&b.pat)),
                _ => false,
            }) =>
        {
            e.clone()
        }
        _ => rel_lowerer::map_children(e, &|x| rename_free(x, from, to)),
    }
}

/// Returns the names of the ordinary variables that occur where a node's
/// ids are in scope: in its own expressions, and in a join's right
/// input. A row's name, which starts with `$`, is not a variable's.
fn vars_in_scope(rel: &Rel) -> BTreeSet<String> {
    let out = RefCell::new(BTreeSet::new());
    let inputs = rel.inputs();
    let right = match rel {
        Rel::Join(..) => inputs.get(1).copied(),
        _ => None,
    };
    for child in rel.children() {
        let is_input = inputs.iter().any(|x| ptr::eq(*x, child));
        if !is_input || right.is_some_and(|r| ptr::eq(r, child)) {
            identifiers(child, &out);
        }
    }
    out.into_inner()
}

/// Adds to `out` the name of every variable that occurs in `e`, nested
/// trees included.
fn identifiers(e: &Expr, out: &RefCell<BTreeSet<String>>) {
    match e {
        Expr::Identifier(_, name) => {
            if !name.starts_with('$') {
                out.borrow_mut().insert(name.clone());
            }
        }
        Expr::Rel(_, rel) => {
            for child in rel.children() {
                identifiers(child, out);
            }
        }
        _ => {
            let _ = rel_lowerer::map_children(e, &|c| {
                identifiers(c, out);
                c.clone()
            });
        }
    }
}

/// Renames an identifier, stopping at a nested node.
fn rename_here(e: &Expr, from: &str, to: &str) -> Expr {
    match e {
        Expr::Identifier(t, name) if name == from => {
            Expr::Identifier(t.clone(), to.to_string())
        }
        Expr::Rel(_, _) => e.clone(),
        _ => rel_lowerer::map_children(e, &|x| rename_here(x, from, to)),
    }
}

/// Renders a list of labelled expressions, as a `group`'s keys and
/// aggregates are written. The list does not fold between its items,
/// as morel-java's does not; an item may fold within itself.
fn labelled(items: &[(Label, Expr)]) -> Doc {
    let mut inner = Vec::new();
    for (i, (label, e)) in items.iter().enumerate() {
        if i > 0 {
            inner.push(lindig::text(", "));
        }
        inner.push(lindig::text(&format!("{} = ", label)));
        inner.push(doc(e));
    }
    lindig::group(lindig::hcat(inner))
}

/// Returns whether an expression is the literal `true`, which a join
/// omits.
fn is_true(exp: &Expr) -> bool {
    matches!(exp, Expr::Literal(_, Val::Bool(true)))
}

/// Renumbers the generated names in `text`, each prefix in its own
/// sequence, from zero, in order of first occurrence.
///
/// A binder takes whatever number its maker's counter gave it --
/// uniqueness is all allocation owes -- so `v$123`, `v$110`, `v$200`,
/// `v$110` print as `v$0`, `v$1`, `v$2`, `v$1`. Doing it here, on the
/// whole text at once, is what makes the text depend on the query and
/// nothing else, and is why a tree nested in another tree's expressions
/// continues the enclosing sequence rather than starting again.
///
/// A `$` cannot occur in an identifier the query wrote, so a generated
/// name cannot capture one. Text inside a string literal is left alone,
/// because a string is a value and not a name.
fn renumber(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut counters: HashMap<String, HashMap<String, usize>> = HashMap::new();
    let bytes: Vec<char> = text.chars().collect();
    let mut i = 0;
    let mut in_string = false;
    while i < bytes.len() {
        let c = bytes[i];
        if in_string {
            out.push(c);
            if c == '\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i]);
            } else if c == '"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if c == '"' {
            in_string = true;
            out.push(c);
            i += 1;
            continue;
        }
        // A generated name is a run of lower-case letters, a `$`, and
        // digits, and is not preceded by a character an identifier could
        // continue from.
        if c.is_ascii_lowercase()
            && (i == 0 || !is_name_char(bytes[i - 1]))
            && let Some((prefix, digits, end)) = generated_name(&bytes, i)
        {
            let n = renumbered(&prefix, &digits, &mut counters);
            let _ = write!(out, "{}${}", prefix, n);
            i = end;
            // A fragment says what it reads from outside itself, and
            // the names are written in order -- an order that only
            // exists once they have been renumbered, because it is the
            // text's numbering they are in order of and not their
            // maker's.
            if prefix == "r"
                && bytes.get(i) == Some(&'[')
                && let Some((names, close)) = header_names(&bytes, i)
            {
                let mut renamed: Vec<String> = names
                    .iter()
                    .map(|name| match name.split_once('$') {
                        Some((p, d)) if is_digits(d) => {
                            format!("{}${}", p, renumbered(p, d, &mut counters))
                        }
                        _ => name.clone(),
                    })
                    .collect();
                renamed.sort_by(|a, b| compare_generated(a, b));
                let _ = write!(out, "[{}]", renamed.join(", "));
                i = close + 1;
            }
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// Gives a generated name the number the text gives it: its position
/// among the names that share its prefix, counting from zero in order
/// of first occurrence.
fn renumbered(
    prefix: &str,
    digits: &str,
    counters: &mut HashMap<String, HashMap<String, usize>>,
) -> usize {
    let seq = counters.entry(prefix.to_string()).or_default();
    let next = seq.len();
    *seq.entry(digits.to_string()).or_insert(next)
}

/// Returns whether `s` is a non-empty run of digits.
fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_digit())
}

/// Reads the bracketed name list of a fragment header, given the index
/// of its `[`. Returns the names and where the `]` is.
fn header_names(chars: &[char], i: usize) -> Option<(Vec<String>, usize)> {
    let mut names = Vec::new();
    let mut name = String::new();
    let mut j = i + 1;
    while j < chars.len() {
        let c = chars[j];
        if c == ']' {
            if name.is_empty() {
                return None;
            }
            names.push(name);
            return Some((names, j));
        }
        if c == ',' && chars.get(j + 1) == Some(&' ') {
            if name.is_empty() {
                return None;
            }
            names.push(name.clone());
            name.clear();
            j += 2;
            continue;
        }
        if !is_name_char(c) {
            return None;
        }
        name.push(c);
        j += 1;
    }
    None
}

/// Returns whether `c` can occur in an identifier, so that a generated
/// name is not recognised in the middle of one.
fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '$'
}

/// Reads a generated name at `i`: a lower-case prefix, a `$`, and
/// digits. Returns the prefix, the digits, and where the name ends.
fn generated_name(chars: &[char], i: usize) -> Option<(String, String, usize)> {
    let mut j = i;
    while j < chars.len() && chars[j].is_ascii_lowercase() {
        j += 1;
    }
    if j == i || j >= chars.len() || chars[j] != '$' {
        return None;
    }
    let prefix: String = chars[i..j].iter().collect();
    let start = j + 1;
    let mut k = start;
    while k < chars.len() && chars[k].is_ascii_digit() {
        k += 1;
    }
    if k == start {
        return None;
    }
    // A name the query wrote cannot contain `$`, so what follows the
    // digits must not continue an identifier.
    if k < chars.len() && is_name_char(chars[k]) {
        return None;
    }
    Some((prefix, chars[start..k].iter().collect(), k))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile::core::{
        Decl, JoinKind, JoinRows, Kind, Match, Pat, ROW, Row, ValBind,
    };
    use crate::compile::library::BuiltInFunction;
    use crate::compile::span::Span;
    use crate::compile::types::{Label, PrimitiveType, Type};
    use crate::eval::val::Val;
    use std::collections::BTreeMap;
    use std::rc::Rc;

    fn int() -> Rc<Type> {
        Rc::new(Type::Primitive(PrimitiveType::Int))
    }

    fn bool_() -> Rc<Type> {
        Rc::new(Type::Primitive(PrimitiveType::Bool))
    }

    fn id(name: &str, t: Rc<Type>) -> Expr {
        Expr::Identifier(t, name.to_string())
    }

    fn t() -> Expr {
        Expr::Literal(bool_(), Val::Bool(true))
    }

    fn lit(i: i32) -> Expr {
        Expr::Literal(int(), Val::Int(i))
    }

    /// `a > b`, as an application of the operator.
    fn gt(a: Expr, b: Expr) -> Expr {
        Expr::Apply(
            bool_(),
            Box::new(Expr::Literal(bool_(), Val::Fn(BuiltInFunction::IntGt))),
            Box::new(Expr::Tuple(
                Rc::new(Type::Tuple(vec![int(), int()])),
                vec![a, b],
            )),
            Span::new(""),
        )
    }

    /// `a andalso b`, as an application of the operator.
    fn and(a: Expr, b: Expr) -> Expr {
        Expr::Apply(
            bool_(),
            Box::new(Expr::Literal(
                bool_(),
                Val::Fn(BuiltInFunction::BoolAndAlso),
            )),
            Box::new(Expr::Tuple(
                Rc::new(Type::Tuple(vec![bool_(), bool_()])),
                vec![a, b],
            )),
            Span::new(""),
        )
    }

    /// `let val name = value in body end`.
    fn let_(name: &str, value: Expr, body: Expr) -> Expr {
        let t = body.type_();
        Expr::Let(
            t,
            vec![Decl::NonRecVal(Box::new(ValBind {
                pat: Pat::Identifier(int(), name.to_string()),
                t: Type::Primitive(PrimitiveType::Int),
                expr: value,
                overload_pat: None,
                span: None,
            }))],
            Box::new(body),
        )
    }

    fn node(rel: Rel) -> Expr {
        let rel = rel.bind();
        let t = rel.derive_type().expect("derives a type");
        Expr::Rel(t, Box::new(rel))
    }

    /// The element a node is being built over, `r`.
    fn row(t: Rc<Type>) -> Expr {
        Expr::Identifier(t, ROW.to_string())
    }

    /// A record type wide enough to need a reference.
    fn dept() -> Rc<Type> {
        let mut fields = BTreeMap::new();
        fields.insert(Label::String("deptno".to_string()), int());
        fields.insert(
            Label::String("dname".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        );
        Rc::new(Type::Record(false, fields))
    }

    /// One node per line, inputs two spaces further in, and the leaf is
    /// an ordinary expression.
    #[test]
    fn a_node_a_line_and_its_inputs_below_it() {
        let tree = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("r", Kind::List.apply(int()))),
            Box::new(t()),
        ));
        assert_eq!(plan(&tree, false, 78), "filter r [true]\n  r\n");
    }

    /// Every node line ends in its collection type.
    #[test]
    fn with_types_every_node_says_its_type() {
        let tree = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("r", Kind::List.apply(int()))),
            Box::new(t()),
        ));
        assert_eq!(
            plan(&tree, true, 78),
            "filter r [true] : int list\n  r : int list\n"
        );
    }

    /// An argument that says nothing is left out: an inner join's kind,
    /// and a `true` condition.
    #[test]
    fn an_absent_argument_is_omitted() {
        let left = id("a", Kind::List.apply(int()));
        let right = id("b", Kind::List.apply(int()));
        let inner = node(Rel::Join(
            JoinKind::Inner,
            JoinRows::placeholder(),
            Box::new(t()),
            Box::new(left.clone()),
            Box::new(right.clone()),
        ));
        assert_eq!(plan(&inner, false, 78), "join r r_1\n  a\n  b\n");

        // A left join says so, and where its right input reads the
        // left row the row prints, under its own name, before the
        // condition.
        let right_reads_left =
            Expr::List(Kind::List.apply(int()), vec![id("v$7", int())]);
        let outer = node(Rel::Join(
            JoinKind::Left,
            JoinRows::dependent("v$7".to_string()),
            Box::new(id("p", bool_())),
            Box::new(left),
            Box::new(right_reads_left),
        ));
        assert_eq!(
            plan(&outer, false, 78),
            "join r r_1 [left] [p]\n  a\n  [r]\n"
        );
    }

    /// A set operator says `all` when it keeps duplicates, and nothing
    /// when it does not.
    #[test]
    fn a_set_operator_says_whether_it_keeps_duplicates() {
        let inputs = vec![
            id("a", Kind::List.apply(int())),
            id("b", Kind::List.apply(int())),
        ];
        let all = node(Rel::Union(false, inputs.clone()));
        assert_eq!(plan(&all, false, 78), "union [all]\n  a\n  b\n");
        let distinct = node(Rel::Union(true, inputs));
        assert_eq!(plan(&distinct, false, 78), "union\n  a\n  b\n");
    }

    /// A group writes its keys, and its aggregates where it has any.
    #[test]
    fn a_group_writes_its_keys_and_aggregates() {
        let input = id("r", Kind::Bag.apply(int()));
        let keys = vec![(Label::String("k".to_string()), row(int()))];
        let with_aggregates = node(Rel::Group(
            Row::placeholder(),
            Box::new(input.clone()),
            keys.clone(),
            vec![(Label::String("c".to_string()), id("n", int()))],
        ));
        assert_eq!(
            plan(&with_aggregates, false, 78),
            "group r [k = r] [c = n]\n  r\n"
        );
        // No aggregates, so no second argument. This is `distinct`.
        let without = node(Rel::Group(
            Row::placeholder(),
            Box::new(input),
            keys,
            vec![],
        ));
        assert_eq!(plan(&without, false, 78), "group r [k = r]\n  r\n");
    }

    /// A type longer than the limit prints as a reference, and once in
    /// a legend after a blank line; two nodes of the same type share
    /// the reference.
    #[test]
    fn a_long_type_prints_in_a_legend() {
        let input = id("depts", Kind::Bag.apply(dept()));
        let tree = node(Rel::Filter(
            Row::placeholder(),
            Box::new(input),
            Box::new(t()),
        ));
        assert_eq!(
            plan(&tree, true, 78),
            "filter r [true] : t$0\n  \
             depts : t$0\n\
             \n\
             t$0 {deptno:int, dname:string} bag\n"
        );
    }

    /// A node's line folds where it does not fit, and its continuation
    /// is indented four from the node, which is how a reader tells a
    /// continuation from a grandchild.
    #[test]
    fn a_line_folds_four_from_the_node() {
        let tree = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("xs", Kind::List.apply(int()))),
            Box::new(and(
                gt(row(int()), lit(100000)),
                gt(row(int()), lit(200000)),
            )),
        ));
        // At a width that holds it, nothing moves.
        assert_eq!(
            plan(&tree, false, 200),
            "filter r [r > 100000 andalso r > 200000]\n  xs\n"
        );
        // At 30 it folds before the `andalso`, four from the node.
        assert_eq!(
            plan(&tree, false, 30),
            "filter r [r > 100000\n    andalso r > 200000]\n  xs\n"
        );
    }

    /// A record's fields fold after the comma, and all of them fold
    /// together: the fold is one decision, not one per field.
    #[test]
    fn a_record_folds_after_each_comma() {
        let mut fields = BTreeMap::new();
        for name in ["aaaaaaaa", "bbbbbbbb", "cccccccc"] {
            fields.insert(Label::String(name.to_string()), int());
        }
        let tree = node(Rel::Project(
            Row::placeholder(),
            Box::new(id("xs", Kind::List.apply(int()))),
            Box::new(Expr::Tuple(
                Rc::new(Type::Record(false, fields)),
                vec![lit(1), lit(2), lit(3)],
            )),
        ));
        // The fold is one decision, not one per field: every comma
        // breaks, or none does.
        assert_eq!(
            plan(&tree, false, 40),
            "project r [{aaaaaaaa = 1,\n    \
             bbbbbbbb = 2,\n    \
             cccccccc = 3}]\n  xs\n"
        );
    }

    /// A `let` that does not fit puts its declaration, `in`, its body
    /// and `end` each on a line, with the two it encloses indented two
    /// further. One decision, so they are taken together; `let` heads
    /// the thing it introduces, and does not trail an `=`.
    #[test]
    fn a_let_that_does_not_fit_opens() {
        let tree = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("xs", Kind::List.apply(int()))),
            Box::new(let_("v$5", row(int()), gt(row(int()), id("v$5", int())))),
        ));
        assert_eq!(
            plan(&tree, false, 45),
            "filter r [let val v$0 = r in r > v$0 end]\n  xs\n"
        );
        assert_eq!(
            plan(&tree, false, 30),
            "filter r [let\n      \
             val v$0 = r\n    \
             in\n      \
             r > v$0\n    \
             end]\n  xs\n"
        );
    }

    /// A `case` that does not fit puts each arm after the first behind
    /// the `|` that introduces it, indented two. `if` breaks here too:
    /// it is a `case` over `true` and `false` by the time a plan sees
    /// it.
    #[test]
    fn a_case_that_does_not_fit_breaks_at_its_arms() {
        let arm = |i: i32, value: i32| Match {
            pat: Pat::Literal(int(), Val::Int(i)),
            expr: lit(value),
        };
        let subject = row(int());
        let tree = node(Rel::Project(
            Row::placeholder(),
            Box::new(id("xs", Kind::List.apply(int()))),
            Box::new(Expr::Case(
                int(),
                Box::new(subject),
                vec![arm(1, 100), arm(2, 200), arm(3, 300)],
                Span::new(""),
            )),
        ));
        assert_eq!(
            plan(&tree, false, 30),
            "project r [case r of 1 => 100\n      \
             | 2 => 200\n      \
             | 3 => 300]\n  xs\n"
        );
    }

    /// A document rendered at a width nothing exceeds is exactly what
    /// `Display` writes, so a line that fits is character for character
    /// the line an unwrapped printer would write.
    #[test]
    fn a_document_that_fits_is_what_display_writes() {
        let mut fields = BTreeMap::new();
        fields.insert(Label::String("a".to_string()), int());
        fields.insert(Label::String("b".to_string()), int());
        for e in [
            gt(row(int()), lit(1)),
            and(gt(row(int()), lit(1)), id("p", bool_())),
            Expr::Tuple(
                Rc::new(Type::Record(false, fields)),
                vec![lit(1), lit(2)],
            ),
            let_("v$5", row(int()), id("v$5", int())),
            Expr::Apply(
                int(),
                Box::new(id("f", int())),
                Box::new(gt(row(int()), lit(1))),
                Span::new(""),
            ),
        ] {
            assert_eq!(
                lindig::render(i32::MAX, doc(&e)),
                format!("{}", e),
                "{}",
                e
            );
        }
    }

    /// The binders the compiler generated are numbered by first
    /// occurrence, so the text depends on the query and nothing else --
    /// and each prefix runs in its own sequence.
    #[test]
    fn generated_binders_are_renumbered() {
        assert_eq!(renumber("v$123 v$110 v$200 v$110"), "v$0 v$1 v$2 v$1");
        // Each prefix has its own sequence, so a tree's `v$` and a
        // lowering's `w$` do not interleave.
        assert_eq!(renumber("v$9 w$4 v$3 w$4"), "v$0 w$0 v$1 w$0");
        // A name the query wrote has no `$`, and is left alone.
        assert_eq!(renumber("deptno v$5 e"), "deptno v$0 e");
        // A string is a value, not a name.
        assert_eq!(renumber("\"v$9\" v$9"), "\"v$9\" v$0");
    }

    /// A relation reached from inside an expression prints as a
    /// reference, and its lines follow the tree. This is `spec.md`
    /// §6.4's first example.
    #[test]
    fn a_relation_inside_an_expression_is_broken_out() {
        let inner = node(Rel::Filter(
            Row::placeholder(),
            Box::new(Expr::List(Kind::List.apply(int()), vec![lit(3), lit(4)])),
            Box::new(gt(row(int()), id("v$5", int()))),
        ));
        let mut fields = BTreeMap::new();
        fields.insert(Label::String("i".to_string()), int());
        fields.insert(Label::String("ys".to_string()), Kind::List.apply(int()));
        let element = Rc::new(Type::Record(false, fields));
        let tree = node(Rel::Project(
            Row::placeholder(),
            Box::new(Expr::List(Kind::List.apply(int()), vec![lit(1), lit(2)])),
            Box::new(let_(
                "v$5",
                row(int()),
                Expr::Tuple(element, vec![row(int()), inner]),
            )),
        ));
        assert_eq!(
            plan(&tree, true, 78),
            "project r [let val v$0 = r in \
             {i = r, ys = r$0[v$0]} end] : t$0\n  \
             [1, 2] : int list\n\
             \n\
             r$0[v$0] =\n  \
             filter r [r > v$0] : int list\n    \
             [3, 4] : int list\n\
             \n\
             t$0 {i:int, ys:int list} list\n"
        );
    }

    /// A fragment declares what it reads from outside itself, and the
    /// list is transitive: `r$0` names `v$0` though nothing in its own
    /// lines mentions it, because the fragment nested inside it does.
    /// `spec.md` §6.4's second example, and the reason the list must be
    /// worked out before anything is written.
    #[test]
    fn a_fragment_declares_what_it_reads_transitively() {
        let pairs = || id("pairs", Kind::List.apply(int()));
        let innermost = node(Rel::Filter(
            Row::placeholder(),
            Box::new(pairs()),
            Box::new(gt(row(int()), id("v$5", int()))),
        ));
        let middle = node(Rel::Filter(
            Row::placeholder(),
            Box::new(pairs()),
            Box::new(Expr::Apply(
                bool_(),
                Box::new(id("nonEmpty", bool_())),
                Box::new(innermost),
                Span::new(""),
            )),
        ));
        let tree = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("xs", Kind::List.apply(int()))),
            Box::new(let_(
                "v$5",
                row(int()),
                Expr::Apply(
                    bool_(),
                    Box::new(id("nonEmpty", bool_())),
                    Box::new(middle),
                    Span::new(""),
                ),
            )),
        ));
        assert_eq!(
            plan(&tree, false, 200),
            "filter r [let val v$0 = r in nonEmpty (r$0[v$0]) end]\n  \
             xs\n\
             \n\
             r$0[v$0] =\n  \
             filter r [nonEmpty (r$1[v$0])]\n    \
             pairs\n\
             \n\
             r$1[v$0] =\n  \
             filter r [r > v$0]\n    \
             pairs\n"
        );
    }

    /// Two structurally equal subqueries are two subqueries, and giving
    /// them one reference would say they are one.
    #[test]
    fn equal_fragments_are_still_two_fragments() {
        let one = || {
            node(Rel::Filter(
                Row::placeholder(),
                Box::new(id("xs", Kind::List.apply(int()))),
                Box::new(t()),
            ))
        };
        let tree = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("ys", Kind::List.apply(int()))),
            Box::new(Expr::Tuple(
                Rc::new(Type::Tuple(vec![
                    Kind::List.apply(int()),
                    Kind::List.apply(int()),
                ])),
                vec![one(), one()],
            )),
        ));
        let text = plan(&tree, false, 200);
        assert!(text.starts_with("filter r [(r$0, r$1)]\n"), "{}", text);
        assert_eq!(text.matches("filter r [true]").count(), 2, "{}", text);
    }

    /// A fragment's names are in the order the *text* numbers them, not
    /// the order their maker handed out, so the sort happens after the
    /// renumbering and not before it.
    #[test]
    fn a_fragments_names_are_sorted_after_renumbering() {
        // `v$5` is seen first, so it is `v$0`; the header lists it
        // second, and comes out first.
        assert_eq!(renumber("v$5 v$3 r$0[v$3, v$5]"), "v$0 v$1 r$0[v$0, v$1]");
        // By number and not as text: `v$2` comes before `v$10`.
        assert_eq!(compare_generated("v$2", "v$10"), Ordering::Less);
        // A name the query wrote compares as text.
        assert_eq!(compare_generated("b", "a"), Ordering::Greater);
    }

    /// A tree nested inside another tree's expressions continues the
    /// enclosing text's numbering rather than starting again. An
    /// implementation that concatenated what its children returned
    /// would restart at zero, and would do it silently.
    #[test]
    fn a_nested_tree_continues_the_numbering() {
        let inner = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("b", Kind::List.apply(int()))),
            Box::new(id("v$40", bool_())),
        ));
        let outer = node(Rel::Filter(
            Row::placeholder(),
            Box::new(id("a", Kind::List.apply(int()))),
            Box::new(Expr::Apply(
                bool_(),
                Box::new(id("nonEmpty", bool_())),
                Box::new(Expr::Let(
                    Kind::List.apply(int()),
                    vec![],
                    Box::new(inner),
                )),
                Span::new(""),
            )),
        ));
        let text = plan(&outer, false, 78);
        assert!(text.contains("v$0"), "renumbered from zero: {}", text);
        assert!(!text.contains("v$40"), "not the allocated number: {}", text);
    }
}
