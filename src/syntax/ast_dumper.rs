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

//! Produces a parenthesized S-expression dump of an AST node, as
//! morel-java's `AstDumper` does.
//!
//! The output makes tree structure (operator precedence, declaration
//! shape, attribute attachment) easy to assert from `.smli` scripts via
//! `Sys.parseTree`. It is not intended to be re-parsable; use the
//! `Display` impl for that.
//!
//! Every node is written `(kind child ...)`, where `kind` is the name of
//! the node's kind in morel-java (the name of its `Op`) in camel case,
//! such as `intLiteral` or `recordSelector`, and every child is itself a
//! node. A string or character is written as a literal, with escapes; a
//! number as it was written; a name or label in back-ticks if it is not a
//! plain identifier.

use crate::syntax::ast::{
    Attribute, AttributeKind, AttributePayload, CastKind, Decl, DeclKind, Expr,
    ExprKind, JoinType, LabeledExpr, Literal, LiteralKind, Match, Modifier,
    Pat, PatField, PatKind, RangeItem, Spec, SpecKind, Statement,
    StatementKind, Step, StepKind, Type, TypeKind, ValBind,
};
use crate::syntax::parser::{
    append_id, char_to_string, string_to_string, unquote_char_literal,
    unquote_string,
};

/// Returns an S-expression dump of the statement. Wraps with
/// `(attributedExp ...)` when the outer expression has `[@id]`
/// attributes, or `(attributedDecl ...)` when the outer declaration
/// has `[@@id]` attributes.
pub fn dump(stmt: &Statement) -> String {
    let mut b = String::new();
    let has_attrs = !stmt.attributes.is_empty();
    if has_attrs {
        b.push_str(match &stmt.kind {
            StatementKind::Expr(_) => "(attributedExp ",
            StatementKind::Decl(_) => "(attributedDecl ",
        });
    }
    match &stmt.kind {
        StatementKind::Expr(e) => expr_kind(&mut b, e),
        StatementKind::Decl(d) => decl_kind(&mut b, d),
    }
    if has_attrs {
        attributes(&mut b, &stmt.attributes);
        b.push(')');
    }
    b
}

/// Writes " " and then `x`, dumped by `f`.
fn arg<T: ?Sized>(b: &mut String, x: &T, f: fn(&mut String, &T)) {
    b.push(' ');
    f(b, x);
}

/// Writes each of `xs`, each preceded by a space.
fn args<T>(b: &mut String, xs: &[T], f: fn(&mut String, &T)) {
    for x in xs {
        arg(b, x, f);
    }
}

/// Writes " " and a name, in back-ticks if it is not a plain identifier.
fn name(b: &mut String, n: &str) {
    b.push(' ');
    append_id(b, n);
}

/// Writes `(kind)`, a node with no children.
fn leaf(b: &mut String, kind: &str) {
    b.push('(');
    b.push_str(kind);
    b.push(')');
}

/// Writes `(kind name)`.
fn named(b: &mut String, kind: &str, n: &str) {
    b.push('(');
    b.push_str(kind);
    name(b, n);
    b.push(')');
}

/// Writes `(kind child ...)`, the children being expressions.
fn node(b: &mut String, kind: &str, children: &[&Expr]) {
    b.push('(');
    b.push_str(kind);
    for c in children {
        arg(b, *c, expr);
    }
    b.push(')');
}

/// Writes " (label node)".
fn labeled<T: ?Sized>(
    b: &mut String,
    label: &str,
    x: &T,
    f: fn(&mut String, &T),
) {
    b.push_str(" (");
    append_id(b, label);
    arg(b, x, f);
    b.push(')');
}

fn attributes(b: &mut String, attrs: &[Attribute]) {
    args(b, attrs, attribute);
}

fn expr(b: &mut String, e: &Expr) {
    if e.attributes.is_empty() {
        expr_kind(b, &e.kind);
    } else {
        b.push_str("(attributedExp ");
        expr_kind(b, &e.kind);
        attributes(b, &e.attributes);
        b.push(')');
    }
}

fn expr_kind(b: &mut String, e: &ExprKind<Expr>) {
    match e {
        // lint: sort until '#}' where '##ExprKind::'
        ExprKind::Aggregate(a, c) => node(b, "aggregate", &[a, c]),
        ExprKind::AndAlso(a, c) => node(b, "andalso", &[a, c]),
        ExprKind::Annotated(e, t) => {
            b.push_str("(annotatedExp");
            arg(b, e.as_ref(), expr);
            arg(b, t.as_ref(), type_);
            b.push(')');
        }
        ExprKind::Append(a, c) => node(b, "at", &[a, c]),
        ExprKind::Apply(a, c) => node(b, "apply", &[a, c]),
        ExprKind::Caret(a, c) => node(b, "caret", &[a, c]),
        ExprKind::Case(e, arms) => {
            b.push_str("(case");
            arg(b, e.as_ref(), expr);
            args(b, arms, match_);
            b.push(')');
        }
        ExprKind::Cast(kind, e, t) => {
            b.push_str(match kind {
                CastKind::As => "(as",
                CastKind::AsOpt => "(asOpt",
            });
            arg(b, e.as_ref(), expr);
            arg(b, t.as_ref(), type_);
            b.push(')');
        }
        ExprKind::Check(e, checks) => {
            b.push_str("(checkExp");
            arg(b, e.as_ref(), expr);
            args(b, checks, expr);
            b.push(')');
        }
        ExprKind::Compose(a, c) => node(b, "compose", &[a, c]),
        ExprKind::Cons(a, c) => node(b, "cons", &[a, c]),
        ExprKind::Current => leaf(b, "current"),
        ExprKind::Div(a, c) => node(b, "div", &[a, c]),
        ExprKind::Divide(a, c) => node(b, "divide", &[a, c]),
        ExprKind::Elem(a, c) => node(b, "elem", &[a, c]),
        ExprKind::Elements => leaf(b, "elements"),
        ExprKind::Equal(a, c) => node(b, "eq", &[a, c]),
        ExprKind::Exists(steps) => query(b, "exists", steps),
        ExprKind::Fn(arms) => {
            b.push_str("(fn");
            args(b, arms, match_);
            b.push(')');
        }
        ExprKind::Forall(steps) => query(b, "forall", steps),
        ExprKind::From(steps) => query(b, "from", steps),
        ExprKind::GreaterThan(a, c) => node(b, "gt", &[a, c]),
        ExprKind::GreaterThanOrEqual(a, c) => node(b, "ge", &[a, c]),
        ExprKind::Identifier(n) => named(b, "id", n),
        ExprKind::If(c, t, e) => node(b, "if", &[c, t, e]),
        ExprKind::Implies(a, c) => node(b, "implies", &[a, c]),
        ExprKind::LessThan(a, c) => node(b, "lt", &[a, c]),
        ExprKind::LessThanOrEqual(a, c) => node(b, "le", &[a, c]),
        ExprKind::Let(decls, e) => {
            b.push_str("(let");
            args(b, decls, decl);
            arg(b, e.as_ref(), expr);
            b.push(')');
        }
        ExprKind::List(xs) => {
            b.push_str("(list");
            args(b, xs, expr);
            b.push(')');
        }
        ExprKind::Literal(lit) => literal(b, lit, ""),
        ExprKind::Minus(a, c) => node(b, "minus", &[a, c]),
        ExprKind::Mod(a, c) => node(b, "mod", &[a, c]),
        ExprKind::Negate(a) => node(b, "negate", &[a]),
        ExprKind::NotElem(a, c) => node(b, "notElem", &[a, c]),
        ExprKind::NotEqual(a, c) => node(b, "ne", &[a, c]),
        ExprKind::OpSection(n) => named(b, "opSection", n),
        ExprKind::OrElse(a, c) => node(b, "orelse", &[a, c]),
        ExprKind::Ordinal => leaf(b, "ordinal"),
        ExprKind::Plus(a, c) => node(b, "plus", &[a, c]),
        ExprKind::Raise(e) => node(b, "raise", &[e]),
        ExprKind::RangeList(items) => {
            b.push_str("(rangeList");
            args(b, items, range_item);
            b.push(')');
        }
        ExprKind::Record(base, fields, modifiers) => {
            b.push_str("(record");
            if let Some(base) = base {
                arg(b, base.as_ref(), expr);
            }
            args(b, fields, labeled_expr);
            args(b, modifiers, modifier);
            b.push(')');
        }
        ExprKind::RecordSelector(n) => named(b, "recordSelector", n),
        ExprKind::SafeRecordSelector(n) => {
            b.push_str("(recordSelector");
            name(b, n);
            b.push_str(" safe)");
        }
        ExprKind::Times(a, c) => node(b, "times", &[a, c]),
        ExprKind::Tuple(xs) => {
            b.push_str("(tuple");
            args(b, xs, expr);
            b.push(')');
        }
        ExprKind::TypeString(e) => node(b, "typeString", &[e]),
    }
}

fn range_item(b: &mut String, item: &RangeItem) {
    let (kind, lo, hi): (&str, Option<&Expr>, Option<&Expr>) = match item {
        RangeItem::All => ("all", None, None),
        RangeItem::AtLeast(e) => ("atLeast", Some(e), None),
        RangeItem::AtMost(e) => ("atMost", Some(e), None),
        RangeItem::Closed(lo, hi) => ("closed", Some(lo), Some(hi)),
        RangeItem::ClosedOpen(lo, hi) => ("closedOpen", Some(lo), Some(hi)),
        RangeItem::GreaterThan(e) => ("greaterThan", Some(e), None),
        RangeItem::LessThan(e) => ("lessThan", Some(e), None),
        RangeItem::Open(lo, hi) => ("open", Some(lo), Some(hi)),
        RangeItem::OpenClosed(lo, hi) => ("openClosed", Some(lo), Some(hi)),
        RangeItem::Point(e) => ("point", Some(e), None),
    };
    b.push_str("(rangeListItem ");
    b.push_str(kind);
    for e in [lo, hi].into_iter().flatten() {
        arg(b, e, expr);
    }
    b.push(')');
}

fn labeled_expr(b: &mut String, f: &LabeledExpr) {
    // A field written "{x}" has no label of its own; it is "x".
    let label = match &f.label {
        Some(label) => label.name.clone(),
        None => f.expr.implicit_label_opt().unwrap_or_else(|| "_".into()),
    };
    // `labeled` writes a leading space, which `args` has written already.
    b.pop();
    labeled(b, &label, &f.expr, expr);
}

fn modifier(b: &mut String, m: &Modifier) {
    // All of the modifier's keywords, not the first: "extend" and
    // "extend or skip" are different modifiers, and so are "replace"
    // and "replace lenient all".
    match m {
        Modifier::Assign(verb, lenient, fields) => {
            b.push_str("(assignModifier ");
            b.push_str(&verb.verbs(*lenient));
            for f in fields {
                b.push(' ');
                labeled_expr(b, f);
            }
        }
        Modifier::All(verb, lenient, e) => {
            b.push_str("(allModifier ");
            b.push_str(&verb.verbs(*lenient));
            b.push_str(" all");
            arg(b, e.as_ref(), expr);
        }
        Modifier::Remove(verb, labels) => {
            b.push_str("(removeModifier ");
            b.push_str(&verb.verbs(false));
            for l in labels {
                name(b, &l.name);
            }
        }
        Modifier::Rename(pairs) => {
            b.push_str("(renameModifier rename");
            for (to, from) in pairs {
                b.push_str(" (");
                append_id(b, &to.name);
                name(b, &from.name);
                b.push(')');
            }
        }
    }
    b.push(')');
}

fn query(b: &mut String, kind: &str, steps: &[Step]) {
    b.push('(');
    b.push_str(kind);
    args(b, steps, step);
    b.push(')');
}

fn step(b: &mut String, s: &Step) {
    match &s.kind {
        // lint: sort until '#}' where '##StepKind::'
        StepKind::Compute(e) => node(b, "compute", &[e]),
        StepKind::Distinct => leaf(b, "distinct"),
        StepKind::Except(distinct, xs) => set_step(b, "except", *distinct, xs),
        StepKind::Group(binder, key, agg) => {
            b.push_str("(group");
            if let Some(binder) = binder {
                b.push(' ');
                named(b, "id", binder);
            }
            arg(b, key.as_ref(), expr);
            if let Some(agg) = agg {
                arg(b, agg.as_ref(), expr);
            }
            b.push(')');
        }
        StepKind::Intersect(distinct, xs) => {
            set_step(b, "intersect", *distinct, xs)
        }
        StepKind::Into(e) => node(b, "into", &[e]),
        StepKind::Order(e) => node(b, "order", &[e]),
        StepKind::Require(e) => node(b, "require", &[e]),
        StepKind::Scan(join, p, e, cond) => {
            b.push_str(match join {
                JoinType::Inner => "(scan",
                JoinType::Left => "(leftJoin",
                JoinType::Right => "(rightJoin",
                JoinType::Full => "(fullJoin",
            });
            arg(b, p.as_ref(), pat);
            arg(b, e.as_ref(), expr);
            if let Some(cond) = cond {
                arg(b, cond.as_ref(), expr);
            }
            b.push(')');
        }
        StepKind::ScanEq(p, e) => {
            b.push_str("(scan");
            arg(b, p.as_ref(), pat);
            b.push(' ');
            node(b, "fromEq", &[e]);
            b.push(')');
        }
        StepKind::ScanExtent(p) => {
            b.push_str("(scan");
            arg(b, p.as_ref(), pat);
            b.push(')');
        }
        StepKind::Skip(e) => node(b, "skip", &[e]),
        StepKind::Take(e) => node(b, "take", &[e]),
        StepKind::Through(p, e) => {
            b.push_str("(through");
            arg(b, p.as_ref(), pat);
            arg(b, e.as_ref(), expr);
            b.push(')');
        }
        StepKind::Union(distinct, xs) => set_step(b, "union", *distinct, xs),
        StepKind::Unorder => leaf(b, "unorder"),
        StepKind::Where(e) => node(b, "where", &[e]),
        StepKind::Yield(binder, e) => yield_(b, "yield", binder, e),
        StepKind::YieldAll(binder, e) => yield_(b, "yieldAll", binder, e),
    }
}

fn set_step(b: &mut String, kind: &str, distinct: bool, xs: &[Expr]) {
    b.push('(');
    b.push_str(kind);
    if distinct {
        b.push_str(" distinct");
    }
    args(b, xs, expr);
    b.push(')');
}

fn yield_(b: &mut String, kind: &str, binder: &Option<String>, e: &Expr) {
    b.push('(');
    b.push_str(kind);
    if let Some(binder) = binder {
        b.push(' ');
        named(b, "id", binder);
    }
    arg(b, e, expr);
    b.push(')');
}

/// Writes a literal; `suffix` is "Pat" for a literal pattern.
fn literal(b: &mut String, lit: &Literal, suffix: &str) {
    let (kind, text) = match &lit.kind {
        // lint: sort until '#}' where '##LiteralKind::'
        LiteralKind::Bool(v) => {
            // morel-java's parser makes an identifier of `true` and
            // `false`.
            let n = if *v { "true" } else { "false" };
            if suffix.is_empty() {
                named(b, "id", n);
            } else {
                named(b, "idPat", n);
            }
            return;
        }
        LiteralKind::Char(s) => {
            // A character literal that is not valid, such as `#"ab"`,
            // is an error only later; write what it holds.
            let inner = match unquote_char_literal(s) {
                Ok(c) => char_to_string(c),
                Err(_) => string_to_string(
                    &unquote_string(&s[1..]).unwrap_or_default(),
                ),
            };
            ("charLiteral", format!("#\"{}\"", inner))
        }
        LiteralKind::Fn(f) => ("fnLiteral", format!("{:?}", f)),
        LiteralKind::Int(s) => ("intLiteral", s.to_string()),
        LiteralKind::Real(s) => ("realLiteral", s.to_string()),
        LiteralKind::String(s) => {
            let v = unquote_string(s).unwrap_or_default();
            ("stringLiteral", format!("\"{}\"", string_to_string(&v)))
        }
        LiteralKind::Unit => ("unitLiteral", String::new()),
        LiteralKind::Word(s) => ("wordLiteral", s.to_string()),
    };
    b.push('(');
    b.push_str(kind);
    b.push_str(suffix);
    if !text.is_empty() {
        b.push(' ');
        b.push_str(&text);
    }
    b.push(')');
}

fn match_(b: &mut String, m: &Match) {
    b.push_str("(match");
    arg(b, &m.pat, pat);
    arg(b, &m.expr, expr);
    b.push(')');
}

fn pat(b: &mut String, p: &Pat) {
    match &p.kind {
        // lint: sort until '#}' where '##PatKind::'
        PatKind::Annotated(p, t) => {
            b.push_str("(annotatedPat");
            arg(b, p.as_ref(), pat);
            arg(b, t.as_ref(), type_);
            b.push(')');
        }
        PatKind::As(n, p) => {
            b.push_str("(asPat ");
            named(b, "idPat", n);
            arg(b, p.as_ref(), pat);
            b.push(')');
        }
        PatKind::Cons(h, t) => {
            b.push_str("(consPat");
            arg(b, h.as_ref(), pat);
            arg(b, t.as_ref(), pat);
            b.push(')');
        }
        PatKind::Constructor(n, None) => {
            b.push_str("(con0Pat ");
            named(b, "id", n);
            b.push(')');
        }
        PatKind::Constructor(n, Some(p)) => {
            b.push_str("(conPat ");
            named(b, "id", n);
            arg(b, p.as_ref(), pat);
            b.push(')');
        }
        PatKind::Identifier(n) => named(b, "idPat", n),
        PatKind::List(ps) => {
            b.push_str("(listPat");
            args(b, ps, pat);
            b.push(')');
        }
        PatKind::Literal(lit) => literal(b, lit, "Pat"),
        PatKind::Record(fields, ellipsis) => {
            b.push_str("(recordPat");
            for f in fields {
                match f {
                    PatField::Labeled(_, label, p) => labeled(b, label, p, pat),
                    PatField::Anonymous(_, p) => {
                        let label = match &p.kind {
                            PatKind::Identifier(n) => n.clone(),
                            PatKind::Annotated(p, _) => match &p.kind {
                                PatKind::Identifier(n) => n.clone(),
                                _ => "_".into(),
                            },
                            _ => "_".into(),
                        };
                        labeled(b, &label, p, pat);
                    }
                }
            }
            if *ellipsis {
                b.push_str(" ...");
            }
            b.push(')');
        }
        PatKind::Tuple(ps) => {
            b.push_str("(tuplePat");
            args(b, ps, pat);
            b.push(')');
        }
        PatKind::Wildcard => leaf(b, "wildcardPat"),
    }
}

fn type_(b: &mut String, t: &Type) {
    if t.attributes.is_empty() {
        type_kind(b, &t.kind);
    } else {
        b.push_str("(attributedType ");
        type_kind(b, &t.kind);
        attributes(b, &t.attributes);
        b.push(')');
    }
}

fn type_kind(b: &mut String, t: &TypeKind) {
    match t {
        // lint: sort until '#}' where '##TypeKind::'
        TypeKind::App(targs, head) => {
            // A named type applied to arguments, `int list` or
            // `(int, string) either`.
            b.push_str("(namedType");
            match &head.kind {
                TypeKind::Id(n) | TypeKind::Con(n) => name(b, n),
                _ => arg(b, head.as_ref(), type_),
            }
            for a in targs {
                if let TypeKind::Composite(ts) = &a.kind {
                    args(b, ts, type_);
                } else {
                    arg(b, a, type_);
                }
            }
            b.push(')');
        }
        TypeKind::Checked(t, checks) => {
            b.push_str("(checkedType");
            arg(b, t.as_ref(), type_);
            args(b, checks, expr);
            b.push(')');
        }
        TypeKind::Composite(ts) => {
            b.push_str("(compositeType");
            args(b, ts, type_);
            b.push(')');
        }
        TypeKind::Con(n) | TypeKind::Id(n) => named(b, "namedType", n),
        TypeKind::Expression(e) => {
            b.push_str("(expressionType");
            arg(b, e.as_ref(), expr);
            b.push(')');
        }
        TypeKind::Fn(p, r) => {
            b.push_str("(functionType");
            arg(b, p.as_ref(), type_);
            arg(b, r.as_ref(), type_);
            b.push(')');
        }
        TypeKind::Record(fields) => {
            b.push_str("(recordType");
            for f in fields {
                labeled(b, &f.label.name, &f.type_, type_);
            }
            b.push(')');
        }
        TypeKind::Tuple(ts) => {
            b.push_str("(tupleType");
            args(b, ts, type_);
            b.push(')');
        }
        TypeKind::Unit => named(b, "namedType", "unit"),
        TypeKind::Var(n) => {
            b.push_str("(tyVar ");
            b.push_str(n);
            b.push(')');
        }
    }
}

// Takes `&String`, not `&str`, so that `args` can apply it to the
// `Vec<String>` of type variables that a declaration holds.
#[allow(clippy::ptr_arg)]
fn ty_var(b: &mut String, n: &String) {
    b.push_str("(tyVar ");
    b.push_str(n);
    b.push(')');
}

fn id(b: &mut String, n: &str) {
    named(b, "id", n);
}

fn attribute(b: &mut String, a: &Attribute) {
    b.push_str("(attribute ");
    b.push_str(match a.kind {
        AttributeKind::Exp => "@",
        AttributeKind::Decl => "@@",
        AttributeKind::Floating => "@@@",
    });
    b.push_str(&a.name);
    match &a.payload {
        Some(AttributePayload::Expr(e)) => arg(b, e.as_ref(), expr),
        Some(AttributePayload::Type(t)) => arg(b, t.as_ref(), type_),
        None => {}
    }
    b.push(')');
}

fn decl(b: &mut String, d: &Decl) {
    decl_kind(b, &d.kind);
}

fn decl_kind(b: &mut String, d: &DeclKind) {
    match d {
        // lint: sort until '#}' where '##DeclKind::'
        DeclKind::Datatype(binds) => {
            b.push_str("(datatypeDecl");
            for d in binds {
                b.push_str(" (datatypeBind");
                args(b, &d.type_vars, ty_var);
                b.push(' ');
                id(b, &d.name);
                for c in &d.constructors {
                    ty_con(b, &c.name, c.type_.as_ref());
                }
                b.push(')');
            }
            b.push(')');
        }
        DeclKind::FloatingAttr(a) => {
            b.push_str("(floatingAttrDecl");
            arg(b, a, attribute);
            b.push(')');
        }
        DeclKind::Fun(binds) => {
            b.push_str("(funDecl");
            for fb in binds {
                b.push_str(" (funBind");
                for fm in &fb.matches {
                    b.push_str(" (funMatch");
                    name(b, &fb.name);
                    args(b, &fm.pats, pat);
                    if let Some(t) = &fm.type_ {
                        arg(b, t.as_ref(), type_);
                    }
                    arg(b, &fm.expr, expr);
                    b.push(')');
                }
                b.push(')');
            }
            b.push(')');
        }
        DeclKind::Over(n) => {
            b.push_str("(overDecl ");
            named(b, "idPat", n);
            b.push(')');
        }
        DeclKind::Signature(binds) => {
            b.push_str("(signatureDecl");
            for sb in binds {
                b.push_str(" (signatureBind ");
                id(b, &sb.name);
                args(b, &sb.specs, spec);
                b.push(')');
            }
            b.push(')');
        }
        DeclKind::Type(binds) => {
            b.push_str("(typeDecl");
            for t in binds {
                b.push_str(" (typeBind");
                args(b, &t.type_vars, ty_var);
                b.push(' ');
                id(b, &t.name);
                arg(b, &t.type_, type_);
                args(b, &t.checks, expr);
                b.push(')');
            }
            b.push(')');
        }
        DeclKind::Val(_, _, binds) => {
            b.push_str("(valDecl");
            args(b, binds, val_bind);
            b.push(')');
        }
    }
}

/// Writes " (tyCon (id name) type)".
fn ty_con(b: &mut String, n: &str, t: Option<&Type>) {
    b.push_str(" (tyCon ");
    id(b, n);
    if let Some(t) = t {
        arg(b, t, type_);
    }
    b.push(')');
}

fn val_bind(b: &mut String, vb: &ValBind) {
    b.push_str("(valBind");
    arg(b, &vb.pat, pat);
    if let Some(t) = &vb.type_annotation {
        arg(b, t.as_ref(), type_);
    }
    arg(b, &vb.expr, expr);
    b.push(')');
}

/// Writes a specification in a signature: one node per name that it
/// specifies, each wrapped in `(attributedSpec ...)` if the
/// specification has attributes.
fn spec(b: &mut String, s: &Spec) {
    let mut parts = Vec::new();
    match &s.kind {
        // lint: sort until '#}' where '##SpecKind::'
        SpecKind::Datatype(descs) => {
            for d in descs {
                let mut p = String::from("(specDatatype");
                args(&mut p, &d.type_vars, ty_var);
                p.push(' ');
                id(&mut p, &d.name);
                for c in &d.constructors {
                    ty_con(&mut p, &c.name, c.type_.as_ref());
                }
                p.push(')');
                parts.push(p);
            }
        }
        SpecKind::Eqtype(descs) | SpecKind::Type(descs) => {
            for d in descs {
                let mut p = String::from("(specType");
                args(&mut p, &d.type_vars, ty_var);
                p.push(' ');
                id(&mut p, &d.name);
                if let Some(t) = &d.type_ {
                    arg(&mut p, t, type_);
                }
                p.push(')');
                parts.push(p);
            }
        }
        SpecKind::Exception(descs) => {
            for d in descs {
                let mut p = String::from("(specException ");
                id(&mut p, &d.name);
                if let Some(t) = &d.type_ {
                    arg(&mut p, t, type_);
                }
                p.push(')');
                parts.push(p);
            }
        }
        SpecKind::FloatingAttr(a) => {
            let mut p = String::from("(floatingAttrSpec");
            arg(&mut p, a, attribute);
            p.push(')');
            parts.push(p);
        }
        SpecKind::Val(descs) => {
            for d in descs {
                let mut p = String::from("(specVal ");
                id(&mut p, &d.name);
                arg(&mut p, &d.type_, type_);
                p.push(')');
                parts.push(p);
            }
        }
    }
    for (i, p) in parts.iter().enumerate() {
        if i > 0 {
            b.push(' ');
        }
        if s.attributes.is_empty() {
            b.push_str(p);
        } else {
            b.push_str("(attributedSpec ");
            b.push_str(p);
            attributes(b, &s.attributes);
            b.push(')');
        }
    }
}
