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

// Eager3 / EagerF4 are empty-enum placeholders for future
// arity-3/4 built-ins; their implements/apply impls are intentionally
// dead until variants land.
#![allow(dead_code)]

use crate::compile::core::{print_inlined, register_relation};
use crate::compile::library;
use crate::compile::library::{
    BuiltIn, BuiltInExn, BuiltInFunction, BuiltInRecord,
};
use crate::compile::lindig;
use crate::compile::pretty::Pretty;
use crate::compile::rel_printer::plan_decl;
use crate::compile::span::Span;
use crate::compile::type_env::Binding;
use crate::compile::type_parser;
use crate::compile::types::{Label, PrimitiveType, Type};
use crate::datalog::execute as datalog_execute;
use crate::datalog::translate_string as datalog_translate;
use crate::datalog::validate as datalog_validate;
use crate::eval::big_int::BigInt;
use crate::eval::bool::Bool;
use crate::eval::bound::{
    Bound, complement, enumerate_finite, enumerate_ranges, from_ranges,
    set_contains,
};
use crate::eval::char::Char;
use crate::eval::comparator::{Comparator, NaturalComparator, partial_compare};
use crate::eval::date;
use crate::eval::decimal;
use crate::eval::discrete::Discrete;
use crate::eval::either::Either;
use crate::eval::file::file_as_val;
use crate::eval::frame::FrameDef;
use crate::eval::int::Int;
use crate::eval::list::List;
use crate::eval::list_pair::ListPair;
use crate::eval::math::Math;
use crate::eval::option::Opt;
use crate::eval::order::Order;
use crate::eval::real;
use crate::eval::real::Real;
use crate::eval::relational::{Form, Relational, Stat};
use crate::eval::row_sink::RowSinkFactory;
use crate::eval::session::Session;
use crate::eval::string::Str;
use crate::eval::string_cvt;
use crate::eval::time;
use crate::eval::val::{self, ClosureData, Relation, Val, real_eq};
use crate::eval::variant;
use crate::eval::vector::Vector;
use crate::eval::word;
use crate::shell::highlight::highlight_concise;
use crate::shell::kernel::{Kernel, MorelError, UNCAUGHT_PREFIX};
use crate::shell::prop::{Output as PropOutput, Prop};
use crate::syntax::ast_dumper::dump as ast_dumper_dump;
use crate::syntax::parser::parse_statement;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use std::fmt::{Debug, Display, Formatter, Result as FmtResult};
use std::iter::{repeat_n, zip};
use std::ops::Deref;
use std::rc::Rc;
use std::str::FromStr;
use std::sync::{Arc, Mutex, Weak};
use strum::{EnumProperty, IntoEnumIterator};
use val::{
    RANGE_ALL, RANGE_AT_LEAST, RANGE_AT_MOST, RANGE_CLOSED, RANGE_CLOSED_OPEN,
    RANGE_CONTINUOUS_SET, RANGE_DISCRETE_SET, RANGE_GREATER_THAN,
    RANGE_LESS_THAN, RANGE_OPEN, RANGE_OPEN_CLOSED, RANGE_POINT,
};

/// Evaluation mode.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum EvalMode {
    /// Evaluation with a frame and no arguments.
    EagerF0,
    /// Evaluation with a frame and one argument.
    EagerV1,
    Eager0,
    Eager1,
    Eager2,
    Eager3,
    EagerV2,
    EagerV3,
    EagerV4,
}

/// Effects that can be applied to modify the state of the current shell or
/// session.
///
/// This allows evaluation to be pure while still describing side effects.
/// Kernel and session are immutable during statement execution; statements such
/// as `Sys.set("output", "tabular")` do not modify the session while the
/// command is executing; the shell mutates its own and the session state after
/// the command completes.
#[derive(Clone, Debug)]
pub enum Effect {
    // lint: sort until '#}' where '##[A-Z]'
    /// Adds a binding to the environment.
    AddBinding(Binding),
    /// Clears the environment.
    ClearEnv,
    /// Says that a declaration did not complete -- it raised, or its
    /// pattern did not match -- and so declared nothing. A statement
    /// that fails must leave the environment as it found it, types
    /// included, and the raise does not otherwise reach the caller:
    /// `Action::apply` turns it into an output line and returns.
    DeclFailed,
    /// Emits a piece of code.
    EmitCode(Arc<Code>),
    /// Emits an output line.
    EmitLine(String),
    /// Sets a shell property. The span is that of the `Sys.set` call, so
    /// that a value the property will not take can be reported as a
    /// `Fail` raised there.
    SetShellProp(String, Val, Span),
    /// Unsets a shell property.
    UnsetShellProp(String),
    /// Loads and executes a file. The bool indicates whether
    /// output should be silent (true = useSilently).
    UseFile(String, bool, Span),
}

/// Wrapper around `Arc<dyn Comparator>` that implements `Clone`,
/// `PartialEq`, and `Debug` so it can be stored in `Code` variants.
pub struct CmpRef(pub Arc<dyn Comparator>);

impl Clone for CmpRef {
    fn clone(&self) -> Self {
        CmpRef(Arc::clone(&self.0))
    }
}

impl PartialEq for CmpRef {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Debug for CmpRef {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "Comparator(...)")
    }
}

/// Wrapper around `Arc<dyn Discrete>` mirroring [`CmpRef`].
pub struct DiscreteRef(pub Arc<dyn Discrete>);

impl Clone for DiscreteRef {
    fn clone(&self) -> Self {
        DiscreteRef(Arc::clone(&self.0))
    }
}

impl PartialEq for DiscreteRef {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Debug for DiscreteRef {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Discrete(...)")
    }
}

/// Generated code that can be evaluated.
#[derive(Clone, PartialEq, Debug)]
pub enum Code {
    // lint: sort until '#}' where '##[A-Z][A-Za-z0-9]*\('
    /// `Apply(fn_code, arg_code)` calls a function.
    Apply(Box<Code>, Box<Code>),
    /// `ApplyClosure(fn_code, arg_code, bind_codes)` calls a closure.
    ApplyClosure(Box<Code>, Box<Code>, Vec<Code>),
    /// `ApplyConstant(fn_code, arg_code)` calls a function whose code is
    /// known at compile time.
    ApplyConstant(Box<Code>, Box<Code>),
    /// `Bind(pat, expr)` binds the pattern to the expression; throws if the
    /// value does not match. The third element is the source span used to
    /// report the location of a `Bind` exception when the pattern fails.
    Bind(Box<(Code, Code, Option<Span>)>),
    /// `BindAnd(patterns)` applies every pattern to the same argument and
    /// succeeds only if all of them succeed. Used for layered patterns
    /// ('p as inner_pat'), where the outer name and the inner pattern
    /// bind to the same value.
    BindAnd(Vec<Code>),
    /// `BindCons(head, tail)` succeeds if the argument `head :: tail` (i.e.
    /// a list of length at least 1).
    BindCons(Box<Code>, Box<Code>),
    /// `BindConstructor(name, pat)` succeeds if the argument is a call to the
    /// type-constructor called `name` and its argument matches `pat`.
    /// (Zero argument constructors become [Code::BindLiteral].)
    BindConstructor(String, Box<Code>),
    /// `BindConstructor2(tag, pat_code)` matches a datatype constructor
    /// value. It succeeds if `a0` is `Val::Constructor(tag, inner)`
    /// and the inner value matches `pat_code`. The tag is whatever
    /// `Compiler::constructor_tag` chose for this constructor — a
    /// `BuiltInFunction` discriminant for built-in datatypes, or a
    /// 0-based position for user-declared datatypes.
    BindConstructor2(usize, Option<Box<Code>>),
    /// `BindList(patterns)` succeeds if the argument is a list the same length
    /// as `patterns` and each element successfully binds.
    BindList(Vec<Code>),
    /// `BindLiteral(val)` succeeds if the argument is equal to `val`.
    BindLiteral(Val),
    /// `BindSlot(slot, name)` assigns the argument to the `slot`th
    /// variable in the current frame. `name` is for debugging.
    BindSlot(Arc<FrameDef>, usize),
    /// `BindTuple(patterns)` succeeds if all patterns successfully bind.
    /// Every pattern is a code that takes 1 argument and returns a boolean
    /// value.
    BindTuple(Vec<Code>),
    /// `BindWildcard` ignores its argument and always succeeds.
    BindWildcard,
    /// `Case(codes, no_match)` evaluates `e`, iterates the (pattern,
    /// expression) pairs until it can find the value to a pattern and
    /// finally evaluates the expression. `no_match` is the error to
    /// return when no pattern matches; precomputed at compile time
    /// (typically `MorelError::Runtime(Match, span)` where `span` is
    /// the case expression's source location).
    Case(Vec<Code>, Option<MorelError>),
    /// `Check(check)` returns a value if the condition of the type it is
    /// being claimed at holds of it, and otherwise raises `Constraint`.
    ///
    /// This is what enforces a checked type. Raising is a check's only
    /// effect: on success it is the identity.
    Check(Box<CheckCode>),

    /// `Compare(comparator, a, b)` evaluates `a` and `b`, compares
    /// them using the type-directed comparator, and returns
    /// `Val::Order`.
    Compare(CmpRef, Box<Code>, Box<Code>),

    /// `Constant(type, val)` returns the value `val`. The type lets us display
    /// the value more intelligently.
    Constant(Rc<Type>, Val),

    /// `ConstructorWrap(tag)` is a function that, when applied to a
    /// value via `eval_f1`, wraps it in
    /// `Val::Constructor(tag, Box::new(arg))`. Used as the runtime
    /// representation of value-carrying user-defined datatype
    /// constructors.
    ConstructorWrap(usize),

    /// `CreateClosure(frame, matches, binds, no_match)` creates a
    /// [Val::Closure] value that is similar to a function, but has a
    /// frame pre-populated with one or more values. `no_match` is the
    /// error to attach to the resulting closure for use when an
    /// application of this closure has no matching clause.
    CreateClosure(
        Arc<FrameDef>,
        Arc<[(Code, Code)]>,
        Vec<Code>,
        Option<MorelError>,
    ),

    /// Placeholder for a closure-bound recursive `fun`'s self-reference
    /// inside its own [`Code::CreateClosure`] bind_codes. At runtime,
    /// `CreateClosure` detects these placeholders and uses
    /// `Arc::new_cyclic` so the resulting closure points to itself
    /// (via `Val::ClosureWeak`) at those slot positions.
    SelfRef,

    /// `Fn(frame, pat_expr_codes, no_match)` first creates a frame to contain
    /// the required local variables, next iterates the (pattern, expression)
    /// pairs until it can bind the argument to a pattern and finally
    /// evaluates the expression. `no_match` is the error to return when
    /// no pattern matches.
    /// `ExtremeBy(comparator, greatest, key_code, list_code, span)`
    /// evaluates the list and returns the element for which the key
    /// function gives the greatest key, or the least if `greatest` is
    /// false. The keys are compared with a comparator made for the key's
    /// type, so a `DESC` key reverses as it does in an `order`. Raises
    /// `Empty` at `span` if the list is empty.
    /// `ElemSet(code, elements, negate)` evaluates whether the value of
    /// `code` is one of `elements`, a constant collection, by looking it
    /// up in a set; or, if `negate`, whether it is not. It is `elem` (or
    /// `notelem`) whose collection is a constant.
    ElemSet(Box<Code>, Rc<ElemSet>, bool),
    ExtremeBy(CmpRef, bool, Box<Code>, Box<Code>, Span),
    Fn(Arc<FrameDef>, Arc<[(Code, Code)]>, Option<MorelError>),

    /// `FromRowSink(factory)` evaluates a query using push-based row sinks.
    /// The factory creates a fresh row sink pipeline for each evaluation.
    /// This matches the Java implementation, `Supplier<RowSink>`.
    FromRowSink(RowSinkFactory),

    /// `GetLocal(frame_def, slot)` returns the value of the `slot`th variable
    /// in the current stack frame.
    /// `frame_def` is for debugging. See [Code::BindSlot].
    GetLocal(Arc<FrameDef>, usize),

    /// `Let(codes, result_code)` evaluates all the `codes` in the current
    /// frame, to bind values to variables, then evaluates the result code.
    Let(Vec<Code>, Box<Code>),

    /// `Link(slot, name)` is a reference to the code in the `slot`th slot of
    /// the code table. It used to represent recursive functions, because at
    /// the time the recursive function is being compiled, there is not yet
    /// code to refer to. `name` is for debugging.
    Link(usize, String),
    /// `MapElements(elements_code, over_code, scan_slots)` reads a
    /// list from `elements_code`, and for each element writes
    /// values to the given scan slots, evaluates `over_code`, and
    /// collects the results. The `scan_slots` specify which frame
    /// slots receive the element values.
    MapElements(Box<Code>, Box<Code>, Vec<usize>),
    /// `Max(comparator, list_code, span)` evaluates the list and returns
    /// its maximum element using the type-directed comparator. Raises
    /// `Empty` at `span` (the position of the `max` aggregate) if empty.
    Max(CmpRef, Box<Code>, Span),
    /// `Min(comparator, list_code, span)` evaluates the list and returns
    /// its minimum element using the type-directed comparator. Raises
    /// `Empty` at `span` (the position of the `min` aggregate) if empty.
    Min(CmpRef, Box<Code>, Span),
    Native0(Eager0),
    Native1(Eager1, Box<Code>),
    /// `Native2(eager, code0, code1, gather)`: if `gather` is true,
    /// and `v0` evaluates to a 2-tuple, its elements are unpacked and
    /// passed as `a0, a1` to `eager.apply` (and `v1` is discarded).
    /// This handles calls like `RealFromManExp {exp, man}` where a
    /// single record arg needs to be unpacked into two parameters.
    Native2(Eager2, Box<Code>, Box<Code>, bool),
    Native3(Eager3, Box<Code>, Box<Code>, Box<Code>),
    /// `NativeCustom(custom, args)` calls a polymorphic built-in whose
    /// implementation dispatches on the runtime types of its arguments.
    NativeCustom(Custom, Vec<Code>),
    NativeF0(EagerF0),
    NativeF1(EagerF1, Box<Code>, Option<Span>),
    NativeF2(EagerF2, Box<Code>, Box<Code>, Option<Span>),
    NativeF3(EagerF3, Box<Code>, Box<Code>, Box<Code>, Option<Span>),
    /// `Nth(Type, slot)` returns the `slot`th element of a record.
    /// The type must be a record type.
    Nth(Rc<Type>, usize),
    /// `Raise(exp_code, span)` — evaluates `exp_code` to a value of
    /// type `exn`, then throws it as a runtime error. The span
    /// points at the `raise` keyword's source location, used to
    /// report the location of an uncaught exception.
    Raise(Box<Code>, Span),
    /// `RaiseCompileError(msg, span)` raises `MorelError::CompileError`
    /// when evaluated, rendering as `{span} Error: {msg}` followed by a
    /// `raised at: {span}` line. Mirrors morel-java's `CompileException`
    /// surfaced during evaluation (e.g. `Range.discreteSetOf` on a
    /// non-discrete element type).
    RaiseCompileError(String, Span),
    /// `RaiseIllegalArgument(msg, span)` raises
    /// `MorelError::IllegalArgument` when evaluated. Baked into the
    /// `Code` tree by compile-time interceptors that detect invalid
    /// arguments whose error would otherwise need a separate runtime
    /// type check (e.g. `Range.discreteSetOf` on a non-discrete
    /// element type).
    RaiseIllegalArgument(String, Span),
    /// `RangeContains(cmp, range_code, value_code)` evaluates the range
    /// and the candidate value, then tests membership in the range using
    /// the pre-built, type-directed comparator. This exists so that
    /// `Range.contains` handles element types whose order differs from
    /// the natural ordering (e.g. `descending`).
    RangeContains(CmpRef, Box<Code>, Box<Code>),
    /// `RangeCsOf(cmp, ranges_code)` evaluates the input
    /// list of ranges and returns a normalized `continuous_set` — a
    /// `Val::Constructor` tagged with `RangeContinuousSet`'s runtime
    /// tag, wrapping the merged range list. The pre-built type-directed
    /// comparator handles element types with non-natural ordering.
    RangeCsOf(CmpRef, Box<Code>),
    /// `RangeDsComplement(discrete, set_code)` evaluates a
    /// `discrete_set` and returns its complement as a `discrete_set`,
    /// using the pre-built `Discrete` stepper to step across discrete
    /// boundaries.
    RangeDsComplement(DiscreteRef, Box<Code>),
    /// `RangeDsOf(cmp, discrete, ranges_code)` mirrors
    /// `RangeCsOf` but additionally uses a pre-built
    /// `Discrete` stepper to merge ranges that are adjacent in the
    /// discrete domain (e.g. `[1,3] ∪ [4,7] → [1,7]` for `int`).
    RangeDsOf(CmpRef, DiscreteRef, Box<Code>),
    /// `RangeEnumerate(cmp, discrete, set_code)` evaluates a
    /// `discrete_set` and returns the `Val::List` of values it
    /// covers, in ascending order. Used to implement both
    /// `Range.toList` and `Range.toBag` (bags share the `Val::List`
    /// representation).
    RangeEnumerate(CmpRef, DiscreteRef, Box<Code>),
    /// `RangeFlatten(cmp, discrete, list_code)` implements
    /// `Range.flatten`: evaluates an `'a range list`, enumerates each
    /// range in input order (ascending within a range) and concatenates
    /// the results, preserving duplicates. `discrete` is `None` when the
    /// element type is not discrete (e.g. `real`); then only `POINT`
    /// ranges are finite and any other range raises `Size`. With a
    /// `Discrete`, an unbounded range also raises `Size`.
    RangeFlatten(CmpRef, Option<DiscreteRef>, Box<Code>, Span),
    /// `RecValBindings(items)` compiles an inner-let `Decl::RecVal`
    /// whose bindings may cross-reference each other. For each item
    /// `(slot, expr_code, span)`:
    /// 1. Allocates a `Val::RecCell` (an `Arc<Mutex<Val::Unit>>`),
    ///    binds it into the let-binder's frame at `slot`. Cross-refs
    ///    in sibling closures' `bind_codes` capture this cell as a
    ///    `Val::RecCell` rather than a `Val::Closure`.
    /// 2. After all cells are allocated, evaluates each `expr_code`
    ///    (a `Code::CreateClosure`) to obtain `Val::Closure(arc)`,
    ///    fills the corresponding cell with that closure, and
    ///    overwrites the frame slot with the closure too.
    ///
    /// References that captured the cell read through the
    /// `Mutex<Val>` at apply time, so cross-references resolve to
    /// the right closure regardless of the order they were created.
    RecValBindings(Vec<(usize, Code, Option<Span>)>),
    /// `TailApply(fn_code, arg_code)` is the tail-call variant of
    /// [`Code::Apply`]. It evaluates `fn_code` and `arg_code` and
    /// returns a [`Val::TailCall`] sentinel; the trampoline in
    /// `Frame::create_bind_and_eval` bounces on the sentinel,
    /// executing tail-recursive calls in O(1) Rust stack space.
    /// Emitted at tail-position function applications by the compiler.
    TailApply(Box<Code>, Box<Code>),
    Tuple(Vec<Code>),
    /// `ValidatePartialArg1(func, code, span)` evaluates `code`, runs
    /// `func`'s first-argument validator (e.g. `Fn.repeat` rejecting a
    /// negative count, or `Real.fmt` rejecting an invalid spec), and
    /// returns the value unchanged. Wrapped around the first captured
    /// argument of a partial application so the check fires when the
    /// closure is built — not when the closure is later applied.
    ValidatePartialArg1(BuiltInFunction, Box<Code>, Span),
}

/// Which of the three checking operators a [`Code::Check`] is.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum CheckKind {
    /// `$check` returns the value, and raises if the condition does not
    /// hold.
    Check,
    /// `$require` returns `true`, so that a check on a component can be
    /// a conjunct of the condition of the value that contains it, and
    /// raises if the condition does not hold.
    Require,
    /// `$attempt` returns the condition's result, so that `asOpt` can
    /// answer `NONE`. It raises only if evaluating the condition did.
    Attempt,
}

/// What a [`Code::Check`] needs: the value being claimed, the condition
/// it must satisfy, and what to say if it does not.
#[derive(Clone, PartialEq, Debug)]
pub struct CheckCode {
    /// The condition of the type being claimed, applied to the value.
    pub condition: Code,
    /// The value being claimed.
    pub value: Code,
    /// The value's type, kept so that the message can quote the value as
    /// the shell would print it.
    pub type_: Rc<Type>,
    /// How the type is written, for the message.
    pub name: String,
    /// What the value is of -- `field empno`, `element` -- or empty at
    /// the outermost level.
    pub blame: String,
    /// Where the claim is made.
    pub span: Span,
    /// The datatypes in scope, so that the message can name a
    /// constructor rather than give its ordinal. Shared, not copied:
    /// every check in a program would otherwise carry its own.
    pub constructor_arg_types: Rc<HashMap<String, Type>>,
    /// See [`Self::constructor_arg_types`].
    pub datatype_constructors: Rc<HashMap<String, Vec<String>>>,
    /// What the operator returns when the condition holds, and whether
    /// it raises when it does not.
    pub kind: CheckKind,
}

impl CheckCode {
    /// Renders the value as the shell would print it.
    ///
    /// With the default properties rather than the session's: a message
    /// is not a binding, and should not elide or wrap because the
    /// session was told to print narrowly.
    fn render(&self, value: &Val) -> String {
        let pretty = Pretty::new(
            -1,
            PropOutput::Classic,
            Prop::PrintLength.default_value().as_int(),
            Prop::PrintDepth.default_value().as_int(),
            Prop::StringDepth.default_value().as_int(),
            0,
            // A message is one line, so a string in it is never raw.
            -1,
            (*self.constructor_arg_types).clone(),
            (*self.datatype_constructors).clone(),
        );
        let mut buf = String::new();
        let _ = pretty.pretty(&mut buf, &self.type_, value);
        buf.trim().to_string()
    }

    /// The blame path, ready to append to a message.
    fn blamed(&self) -> String {
        if self.blame.is_empty() {
            String::new()
        } else {
            format!(": {}", self.blame)
        }
    }
}

/// Describes an exception as it would be reported, without the "uncaught
/// exception" that begins a report, so that it can be quoted inside
/// another message.
fn strip_uncaught(s: &str) -> String {
    let s = s.split('\n').next().unwrap_or(s);
    s.strip_prefix(UNCAUGHT_PREFIX).unwrap_or(s).to_string()
}

impl Code {
    // lint: sort until '#}' where '##pub'
    pub(crate) fn new_apply(f: &Code, a: &Code, refs: &[Binding]) -> Code {
        if !refs.is_empty() {
            let bind_codes: Vec<Code> = Vec::new();
            Code::ApplyClosure(
                Box::new(f.clone()),
                Box::new(a.clone()),
                bind_codes,
            )
        } else if let Code::Constant(_, Val::Code(c)) = f {
            Code::ApplyConstant(
                Box::new(c.deref().clone()),
                Box::new(a.clone()),
            )
        } else {
            Code::Apply(Box::new(f.clone()), Box::new(a.clone()))
        }
    }

    pub(crate) fn new_bind(pat_code: &Code, expr_code: &Code) -> Code {
        Code::Bind(Box::new((pat_code.clone(), expr_code.clone(), None)))
    }

    pub(crate) fn new_bind_cons(h: &Code, t: &Code) -> Code {
        Code::BindCons(Box::new(h.clone()), Box::new(t.clone()))
    }

    pub(crate) fn new_bind_constructor(
        type_: &Type,
        name: &str,
        tag: Option<usize>,
        t: &Option<Code>,
    ) -> Code {
        // Determine whether this is a built-in constructor (SOME,
        // NONE, INL, INR, order values, …) or a user-defined one.
        // The built-in case here covers datatypes whose constructor
        // patterns are matched by *name* via `BindConstructor` /
        // `BindLiteral`; datatypes whose constructors use the
        // tag-based `Val::Constructor(tag, _)` scheme
        // (weekday, month, exn, …) fall through to
        // `BindConstructor2` along with user-declared ones.
        let is_builtin = match type_ {
            Type::Data(n, _) => matches!(
                library::BuiltInDatatype::from_name(n.as_str()),
                Some(
                    library::BuiltInDatatype::Option
                        | library::BuiltInDatatype::Either
                        | library::BuiltInDatatype::Order
                        | library::BuiltInDatatype::Descending
                        | library::BuiltInDatatype::Variant
                )
            ),
            _ => true,
        };
        if !is_builtin {
            // User-defined constructor: use BindConstructor2.
            return Code::BindConstructor2(
                tag.expect("user-defined constructor must have a tag"),
                t.clone().map(Box::new),
            );
        }
        if let Some(t) = t {
            Code::BindConstructor(name.to_string(), Box::new(t.clone()))
        } else {
            // Nullary built-in constructor: emit a literal pattern that
            // tests equality against the constructor's runtime Val.
            let val = match name {
                "NONE" => Val::Unit,
                "LESS" => Val::Order(Order(Ordering::Less)),
                "EQUAL" => Val::Order(Order(Ordering::Equal)),
                "GREATER" => Val::Order(Order(Ordering::Greater)),
                "UNIT" => variant::unit(),
                "VARIANT_NONE" => variant::none(),
                _ => {
                    panic!("unsupported nullary built-in constructor {}", name)
                }
            };
            Self::new_bind_literal(&val)
        }
    }

    pub(crate) fn new_bind_list(codes: &[Code]) -> Code {
        codes.iter().for_each(|code| {
            code.assert_supports_eval_mode(&EvalMode::EagerV1)
        });
        Code::BindList(codes.to_vec())
    }

    pub(crate) fn new_bind_literal(val: &Val) -> Code {
        Code::BindLiteral(val.clone())
    }

    pub(crate) fn new_bind_slot(
        frame_def: &Arc<FrameDef>,
        slot: usize,
    ) -> Code {
        assert!(slot < frame_def.bound_vars.len() + frame_def.local_vars.len());
        Code::BindSlot(frame_def.clone(), slot)
    }

    pub(crate) fn new_bind_tuple(codes: &[Code]) -> Code {
        codes.iter().for_each(|code| {
            code.assert_supports_eval_mode(&EvalMode::EagerV1)
        });
        Code::BindTuple(codes.to_vec())
    }

    pub(crate) fn new_bind_with_span(
        pat_code: &Code,
        expr_code: &Code,
        span: Option<Span>,
    ) -> Code {
        Code::Bind(Box::new((pat_code.clone(), expr_code.clone(), span)))
    }

    pub(crate) fn new_constant(type_: &Type, v: Val) -> Code {
        Code::Constant(Rc::new(type_.clone()), v)
    }

    pub(crate) fn new_create_closure(
        frame_def: &Arc<FrameDef>,
        pat_expr_codes: &[(Code, Code)],
        bind_codes: &[Code],
        span: Option<Span>,
    ) -> Code {
        // If there are no refs, you don't need a closure; a fn is enough.
        assert!(!frame_def.bound_vars.is_empty());
        assert_eq!(frame_def.bound_vars.len(), bind_codes.len());

        for (pat_code, _) in pat_expr_codes {
            pat_code.assert_supports_eval_mode(&EvalMode::EagerV1);
        }
        Code::CreateClosure(
            frame_def.clone(),
            pat_expr_codes.into(),
            bind_codes.to_vec(),
            span.map(|s| MorelError::Runtime(BuiltInExn::Match, s)),
        )
    }

    pub(crate) fn new_fn(
        frame_def: &Arc<FrameDef>,
        pat_expr_codes: &[(Code, Code)],
        span: Option<Span>,
    ) -> Code {
        // Check there are no bound variables. If variables are bound, you need
        // a closure, not a fn.
        assert!(frame_def.bound_vars.is_empty());

        // REVIEW A function could also support Eager1 (without environment)
        // if it does not use global variables or have effects. The environment
        // is currently necessary to create a frame.
        for (pat_code, _) in pat_expr_codes {
            pat_code.assert_supports_eval_mode(&EvalMode::EagerV1);
        }
        Code::Fn(
            frame_def.clone(),
            pat_expr_codes.into(),
            span.map(|s| MorelError::Runtime(BuiltInExn::Match, s)),
        )
    }

    pub(crate) fn new_get_local(
        frame_def: &Arc<FrameDef>,
        slot: usize,
    ) -> Code {
        Code::GetLocal(frame_def.clone(), slot)
    }

    pub(crate) fn new_let(match_codes: &[Code], result_code: Code) -> Code {
        Code::Let(match_codes.to_vec(), Box::new(result_code))
    }

    pub(crate) fn new_link(slot: usize, name: &str) -> Code {
        Code::Link(slot, name.to_string())
    }

    pub(crate) fn new_match(codes: &[Code], span: Option<Span>) -> Code {
        assert_eq!(codes.len() % 2, 1);
        codes.iter().enumerate().for_each(|(i, code)| {
            code.assert_supports_eval_mode(if i % 2 == 0 {
                &EvalMode::EagerF0
            } else {
                &EvalMode::EagerV1
            })
        });
        Code::Case(
            codes.to_vec(),
            span.map(|s| MorelError::Runtime(BuiltInExn::Match, s)),
        )
    }

    pub(crate) fn new_native(
        impl_: Impl,
        codes: &[Box<Code>],
        span: &Span,
    ) -> Code {
        match impl_ {
            // lint: sort until '#}' where '##Impl::'
            Impl::Custom(c) => {
                let args = codes.iter().map(|b| *b.clone()).collect();
                Code::NativeCustom(c, args)
            }
            Impl::E0(e0) => {
                assert_eq!(codes.len(), 0);
                Code::Native0(e0)
            }
            Impl::E1(e1) => {
                assert_eq!(codes.len(), 1);
                Code::Native1(e1, codes[0].clone())
            }
            Impl::E2(e2) => {
                let (arg1, gather) = code_or_gather(codes, 1);
                Code::Native2(e2, codes[0].clone(), arg1, gather)
            }
            Impl::E3(e3) => {
                assert_eq!(codes.len(), 3);
                Code::Native3(
                    e3,
                    codes[0].clone(),
                    codes[1].clone(),
                    codes[2].clone(),
                )
            }
            Impl::EF0(ev0) => {
                assert_eq!(codes.len(), 1);
                assert!(matches!(*codes[0], Code::Constant(_, Val::Unit)));
                Code::NativeF0(ev0)
            }
            Impl::EF1(ev1) => {
                assert_eq!(codes.len(), 1);
                let sp = ev1.is_throwing().then(|| span.clone());
                Code::NativeF1(ev1, codes[0].clone(), sp)
            }
            Impl::EF2(ev2) => {
                assert_eq!(codes.len(), 2);
                let sp = ev2.is_throwing().then(|| span.clone());
                Code::NativeF2(ev2, codes[0].clone(), codes[1].clone(), sp)
            }
            Impl::EF3(ev3) => {
                assert_eq!(codes.len(), 3);
                let sp = ev3.is_throwing().then(|| span.clone());
                Code::NativeF3(
                    ev3,
                    codes[0].clone(),
                    codes[1].clone(),
                    codes[2].clone(),
                    sp,
                )
            }
            Impl::EF4(_) => {
                // `EagerF4` is empty after the throwing-variant reorg;
                // retained only so that `Impl::EF4` and `Code::NativeF4`
                // stay usable if new 4-arg built-ins are added later.
                unreachable!("EagerF4 has no variants")
            }
        }
    }

    pub fn new_list(codes: &[Code]) -> Code {
        Self::new_tuple(codes)
    }

    pub fn new_nth(type_: &Type, slot: usize) -> Code {
        assert!(slot < type_.field_types().len());
        Code::Nth(Rc::new(type_.clone()), slot)
    }

    pub fn new_tuple(codes: &[Code]) -> Code {
        Code::Tuple(codes.to_vec())
    }

    pub(crate) fn assert_supports_eval_mode(&self, eval_mode: &EvalMode) {
        assert!(
            self.supports_eval_mode(eval_mode),
            "Code {:?} does not support eval mode {:?}",
            self,
            eval_mode
        );
    }

    fn supports_eval_mode(&self, mode: &EvalMode) -> bool {
        match self {
            // lint: sort until '#}' where '##Code::'
            Code::Apply(_, _) => {
                *mode == EvalMode::Eager0 || *mode == EvalMode::EagerF0
            }
            Code::ApplyClosure(_, _, _) => {
                *mode == EvalMode::Eager0 || *mode == EvalMode::EagerF0
            }
            Code::ApplyConstant(_, _) => {
                *mode == EvalMode::Eager0 || *mode == EvalMode::EagerF0
            }
            Code::Bind(_) => {
                *mode == EvalMode::Eager0 || *mode == EvalMode::EagerF0
            }
            Code::BindAnd(_) => *mode == EvalMode::EagerV1,
            Code::BindCons(_, _) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::Eager1
            }
            Code::BindConstructor(_, _) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::Eager1
            }
            Code::BindConstructor2(_, _) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::Eager1
            }
            Code::BindList(_) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::Eager1
            }
            Code::BindLiteral(_) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::Eager1
            }
            Code::BindSlot(_, _) => *mode == EvalMode::EagerV1,
            Code::BindTuple(_) => *mode == EvalMode::EagerV1,
            Code::BindWildcard => *mode == EvalMode::EagerV1,
            Code::Case(_, _) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::EagerF0
            }
            Code::Check(_) => *mode == EvalMode::EagerF0,
            Code::Compare(_, _, _) => *mode == EvalMode::EagerF0,
            Code::Constant(_, _) => {
                *mode == EvalMode::Eager0 || *mode == EvalMode::EagerF0
            }
            Code::ConstructorWrap(_) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::EagerF0
            }
            Code::CreateClosure(_, _, _, _) => {
                *mode == EvalMode::EagerF0 || *mode == EvalMode::EagerV1
            }
            // A non-capturing lambda is also a value: in a position such as
            // a `case` subject or arm body it is evaluated, not applied,
            // and yields itself as a `Val::Code`.
            Code::ElemSet(_, _, _) => *mode == EvalMode::EagerF0,
            Code::ExtremeBy(_, _, _, _, _) => *mode == EvalMode::EagerF0,
            Code::Fn(_, _, _) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::EagerF0
            }
            Code::FromRowSink(_) => *mode == EvalMode::EagerF0,
            Code::GetLocal(_, _) => *mode == EvalMode::EagerF0,
            Code::Let(_, _) => {
                *mode == EvalMode::Eager0 || *mode == EvalMode::EagerF0
            }
            Code::Link(_, _) => *mode == EvalMode::EagerF0,
            Code::MapElements(_, _, _) => *mode == EvalMode::EagerF0,
            Code::Max(_, _, _) => *mode == EvalMode::EagerF0,
            Code::Min(_, _, _) => *mode == EvalMode::EagerF0,
            Code::Native0(_) => *mode == EvalMode::Eager0,
            Code::Native1(_, _) => {
                *mode == EvalMode::Eager1 || *mode == EvalMode::EagerF0
            }
            Code::Native2(_, _, _, _) => {
                *mode == EvalMode::Eager2 || *mode == EvalMode::EagerF0
            }
            Code::Native3(_, _, _, _) => {
                *mode == EvalMode::Eager3 || *mode == EvalMode::EagerF0
            }
            Code::NativeCustom(_, args) => match args.len() {
                1 => *mode == EvalMode::Eager1 || *mode == EvalMode::EagerF0,
                _ => *mode == EvalMode::Eager2 || *mode == EvalMode::EagerF0,
            },
            Code::NativeF0(_) => *mode == EvalMode::EagerF0,
            Code::NativeF1(_, _, _) => {
                *mode == EvalMode::EagerV1 || *mode == EvalMode::EagerF0
            }
            Code::NativeF2(_, _, _, _) => {
                *mode == EvalMode::EagerV2 || *mode == EvalMode::EagerF0
            }
            Code::NativeF3(_, _, _, _, _) => {
                *mode == EvalMode::EagerV3 || *mode == EvalMode::EagerF0
            }
            Code::Nth(_, _) => {
                *mode == EvalMode::Eager1 || *mode == EvalMode::EagerF0
            }
            Code::Raise(_, _) => {
                *mode == EvalMode::Eager0 || *mode == EvalMode::EagerF0
            }
            Code::RaiseCompileError(_, _) => *mode == EvalMode::EagerF0,
            Code::RaiseIllegalArgument(_, _) => *mode == EvalMode::EagerF0,
            Code::RangeContains(_, _, _) => *mode == EvalMode::EagerF0,
            Code::RangeCsOf(_, _) => *mode == EvalMode::EagerF0,
            Code::RangeDsComplement(_, _) => *mode == EvalMode::EagerF0,
            Code::RangeDsOf(_, _, _) => *mode == EvalMode::EagerF0,
            Code::RangeEnumerate(_, _, _) => *mode == EvalMode::EagerF0,
            Code::RangeFlatten(_, _, _, _) => *mode == EvalMode::EagerF0,
            Code::RecValBindings(_) => *mode == EvalMode::EagerF0,
            Code::SelfRef => *mode == EvalMode::EagerF0,
            Code::TailApply(_, _) => *mode == EvalMode::EagerF0,
            Code::Tuple(_) => *mode == EvalMode::EagerF0,
            Code::ValidatePartialArg1(_, _, _) => *mode == EvalMode::EagerF0,
        }
    }

    pub fn eval_f0(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        match &self {
            // lint: sort until '#}' where '##Code::'
            Code::Apply(fn_code, arg_code) => {
                let fn_ = fn_code.eval_f0(r, f)?;
                let arg = arg_code.eval_f0(r, f)?;
                fn_.apply_f1(r, f, &arg)
            }
            Code::ApplyClosure(fn_code, arg_code, _bind_codes) => {
                let arg = arg_code.eval_f0(r, f)?;
                let fun = fn_code.eval_f0(r, f)?;
                fun.apply_f1(r, f, &arg)
            }
            Code::ApplyConstant(fn_code, arg_code) => {
                // Route through apply_f1 (rather than fn_code.eval_f1
                // directly) so the trampoline there can bounce on
                // tail-call sentinels emitted by the function body.
                let fn_val = fn_code.eval_f0(r, f)?;
                let arg = arg_code.eval_f0(r, f)?;
                fn_val.apply_f1(r, f, &arg)
            }
            Code::Bind(b) => {
                let (pat_code, expr_code, span) = &**b;
                let v = expr_code.eval_f0(r, f)?;
                match pat_code.eval_f1(r, f, &v) {
                    Ok(Val::Bool(true)) => Ok(Val::Unit),
                    Ok(_) => Err(MorelError::Runtime(
                        BuiltInExn::Bind,
                        span.clone().unwrap_or_else(|| Span::new("stdIn")),
                    )),
                    Err(e) => Err(e),
                }
            }
            Code::Case(codes, no_match) => {
                let v = codes[0].eval_f0(r, f)?;
                let mut i = 1;
                while i < codes.len() {
                    let pat = &codes[i];
                    let matched = pat.eval_f1(r, f, &v)?;
                    if matched.expect_bool() {
                        let expr = &codes[i + 1];
                        return expr.eval_f0(r, f);
                    }
                    i += 2;
                }
                Err(no_match.clone().unwrap_or_else(|| {
                    MorelError::Runtime(BuiltInExn::Match, Span::new("stdIn"))
                }))
            }
            Code::Check(check) => {
                let value = check.value.eval_f0(r, f)?;
                let holds = match check.condition.eval_f0(r, f) {
                    Ok(Val::Bool(b)) => b,
                    Ok(_) => false,
                    // A check on a component has already reported, and
                    // said precisely which component and why. Wrapping it
                    // again would bury that.
                    Err(e @ MorelError::Described(..)) => return Err(e),
                    Err(MorelError::EarlyReturn) => {
                        return Err(MorelError::EarlyReturn);
                    }
                    // The condition could not be evaluated, so whether
                    // the value has the type is not false but unknown.
                    // Raise `Constraint` either way -- the value has not
                    // been shown to have the type -- but say which
                    // happened, and say what went wrong.
                    Err(e) => {
                        return Err(MorelError::Described(
                            BuiltInExn::Constraint,
                            format!(
                                "cannot tell whether {} is a valid {}{}; {}",
                                check.render(&value),
                                check.name,
                                check.blamed(),
                                strip_uncaught(&e.to_string()),
                            ),
                            check.span.clone(),
                        ));
                    }
                };
                if holds {
                    return Ok(match check.kind {
                        CheckKind::Check => value,
                        CheckKind::Require | CheckKind::Attempt => {
                            Val::Bool(true)
                        }
                    });
                }
                if check.kind == CheckKind::Attempt {
                    // `asOpt` asks rather than claims, so a value that
                    // does not have the type is an answer, not a
                    // failure.
                    return Ok(Val::Bool(false));
                }
                Err(MorelError::Described(
                    BuiltInExn::Constraint,
                    format!(
                        "{} is not a valid {}{}",
                        check.render(&value),
                        check.name,
                        check.blamed()
                    ),
                    check.span.clone(),
                ))
            }
            Code::Compare(cmp, a_code, b_code) => {
                let a = a_code.eval_f0(r, f)?;
                let b = b_code.eval_f0(r, f)?;
                Ok(Val::Order(Order(cmp.0.compare(&a, &b))))
            }
            Code::Constant(_, c) => Ok(c.clone()),
            Code::ConstructorWrap(_) => Ok(Val::Code(Arc::new(self.clone()))),
            Code::CreateClosure(frame_def, matches, bind_codes, no_match) => {
                // Self-references inside a closure-bound recursive `fun`
                // are emitted as `Code::SelfRef` placeholders by
                // `Compiler::compile_val_decl`. Detect them and build the
                // closure cyclically so the self-slot points back to the
                // same `Arc<ClosureData>` (via a `Weak`, to avoid leaks).
                let mut bound_vals = Vec::with_capacity(bind_codes.len());
                let mut self_slots: Vec<usize> = Vec::new();
                for (i, bc) in bind_codes.iter().enumerate() {
                    if matches!(bc, Code::SelfRef) {
                        self_slots.push(i);
                        bound_vals.push(Val::Unit); // placeholder
                    } else {
                        let v = bc.eval_f0(r, f)?;
                        // Upgrade any captured `Val::ClosureWeak` (a
                        // self-reference inside the enclosing
                        // recursive fn) to a strong `Val::Closure`,
                        // so the new closure can outlive its enclosing
                        // closure's evaluation.
                        let v = if let Val::ClosureWeak(weak) = &v {
                            Val::Closure(weak.upgrade().expect(
                                "self-referential closure already \
                                 dropped while capturing into a new \
                                 closure",
                            ))
                        } else {
                            v
                        };
                        bound_vals.push(v);
                    }
                }
                let frame_def_c = frame_def.clone();
                let matches_c = matches.clone();
                let no_match_c = no_match.clone();
                if self_slots.is_empty() {
                    Ok(Val::Closure(Arc::new(ClosureData {
                        frame_def: frame_def_c,
                        matches: matches_c,
                        bound_vals,
                        no_match: no_match_c,
                    })))
                } else {
                    let arc =
                        Arc::new_cyclic(move |weak: &Weak<ClosureData>| {
                            let mut bv = bound_vals;
                            for slot in &self_slots {
                                bv[*slot] = Val::ClosureWeak(weak.clone());
                            }
                            ClosureData {
                                frame_def: frame_def_c,
                                matches: matches_c,
                                bound_vals: bv,
                                no_match: no_match_c,
                            }
                        });
                    Ok(Val::Closure(arc))
                }
            }
            Code::ElemSet(code, elements, negate) => {
                let v = code.eval_f0(r, f)?;
                Ok(Val::Bool(elements.contains(&v) != *negate))
            }
            Code::ExtremeBy(cmp, greatest, key_code, list_code, span) => {
                let key_fn = key_code.eval_f0(r, f)?;
                let list = list_code.eval_f0(r, f)?;
                let items = list.expect_list();
                let Some((first, rest)) = items.split_first() else {
                    return Err(MorelError::Runtime(
                        BuiltInExn::Empty,
                        span.clone(),
                    ));
                };
                let mut best = first;
                let mut best_key = key_fn.apply_f1(r, f, first)?;
                for element in rest {
                    let key = key_fn.apply_f1(r, f, element)?;
                    let ord = cmp.0.compare(&key, &best_key);
                    if if *greatest { ord.is_gt() } else { ord.is_lt() } {
                        best = element;
                        best_key = key;
                    }
                }
                Ok(best.clone())
            }
            Code::Fn(_, _, _) | Code::Nth(_, _) => {
                // Fn and Nth are practically literals. When evaluated, they
                // return themselves as Val::Code.
                Ok(Val::Code(Arc::new(self.clone())))
            }
            Code::FromRowSink(factory) => {
                // Evaluate a query expression (push-based with row sinks).
                let mut sink = factory.create();
                sink.start(r, f)?;
                // Accept may signal EarlyReturn for short-circuit
                // optimization. This is advisory; if we get it, we can
                // skip remaining rows.
                match sink.accept(r, f) {
                    Ok(()) => {}
                    Err(MorelError::EarlyReturn) => {
                        // Expected for EXISTS queries - not an error.
                    }
                    Err(e) => return Err(e),
                }
                sink.result(r, f)
            }
            Code::GetLocal(frame_def, slot) => {
                // Normal case: the runtime frame matches `frame_def` and
                // we can read directly from the slot.
                if f.has_def(frame_def) {
                    return Ok(f.vals[*slot].clone());
                }
                // Cross-statement fallback: this GetLocal was emitted in
                // a previous statement's compilation context. The frame
                // shape no longer matches at runtime (e.g. when the
                // current statement self-shadows the same name). Look
                // up the binding by name in the shell environment.
                let binding_name = if *slot < frame_def.bound_vars.len() {
                    &frame_def.bound_vars[*slot].id.name
                } else {
                    let local_idx = *slot - frame_def.bound_vars.len();
                    &frame_def.local_vars[local_idx].id.name
                };
                if let Some(v) = r.shell.get_val(binding_name) {
                    return Ok(v.clone());
                }
                panic!(
                    "bad frame in GetLocal({}, {}) and no shell binding for {}",
                    frame_def.description, slot, binding_name
                );
            }
            Code::Let(codes, result_code) => {
                // REVIEW: Could codes and result_code be merged into one vec?
                for code in codes {
                    code.eval_f0(r, f)?;
                }
                result_code.eval_f0(r, f)
            }
            Code::Link(slot, _name) => {
                // Resolve via the shell-wide LinkTable and evaluate the
                // linked code in the current frame so that
                // [`Code::CreateClosure`] (for capturing functions)
                // produces a [`Val::Closure`] with captured bound values
                // before [`Code::TailApply`] wraps it in a tail-call
                // sentinel. For non-capturing [`Code::Fn`] this returns
                // [`Val::Code`].
                let code = r.shell.link_table.borrow().get(*slot);
                if let Some(code) = code {
                    code.eval_f0(r, f)
                } else {
                    panic!("Link slot {} not filled", slot)
                }
            }
            Code::MapElements(elements_code, over_code, scan_slots) => {
                let elements = elements_code.eval_f0(r, f)?;
                let rows = elements.expect_list();
                let mut mapped = Vec::with_capacity(rows.len());
                // Save scan slots so we can restore after mapping.
                let saved: Vec<Val> =
                    scan_slots.iter().map(|&s| f.vals[s].clone()).collect();
                for row in rows {
                    if scan_slots.len() == 1 {
                        // Single scan variable: store the whole
                        // element (which may be a record/tuple).
                        f.vals[scan_slots[0]] = row.clone();
                    } else if let Val::List(fields) = row {
                        // Multiple scan variables: destructure.
                        for (i, v) in fields.iter().enumerate() {
                            if i < scan_slots.len() {
                                f.vals[scan_slots[i]] = v.clone();
                            }
                        }
                    } else if !scan_slots.is_empty() {
                        f.vals[scan_slots[0]] = row.clone();
                    }
                    mapped.push(over_code.eval_f0(r, f)?);
                }
                // Restore scan slots.
                for (i, &s) in scan_slots.iter().enumerate() {
                    f.vals[s] = saved[i].clone();
                }
                Ok(Val::List(Rc::new(mapped)))
            }
            Code::Max(cmp, list_code, span) => {
                let list = list_code.eval_f0(r, f)?;
                let items = list.expect_list();
                if items.is_empty() {
                    return Err(MorelError::Runtime(
                        BuiltInExn::Empty,
                        span.clone(),
                    ));
                }
                Ok(items
                    .iter()
                    .max_by(|a, b| cmp.0.compare(a, b))
                    .unwrap()
                    .clone())
            }
            Code::Min(cmp, list_code, span) => {
                let list = list_code.eval_f0(r, f)?;
                let items = list.expect_list();
                if items.is_empty() {
                    return Err(MorelError::Runtime(
                        BuiltInExn::Empty,
                        span.clone(),
                    ));
                }
                Ok(items
                    .iter()
                    .min_by(|a, b| cmp.0.compare(a, b))
                    .unwrap()
                    .clone())
            }
            Code::Native0(eager) => Ok(eager.apply()),
            Code::Native1(eager, code0) => {
                let v0 = code0.eval_f0(r, f)?;
                Ok(eager.apply(v0))
            }
            Code::Native2(eager, code0, code1, gather) => {
                let v0 = code0.eval_f0(r, f)?;
                // `andalso` and `orelse` evaluate their right operand only
                // if the left does not decide the answer.
                if !*gather {
                    match (eager, &v0) {
                        (Eager2::BoolAndAlso, Val::Bool(false))
                        | (Eager2::BoolOrElse, Val::Bool(true)) => {
                            return Ok(v0);
                        }
                        _ => {}
                    }
                }
                let v1 = code1.eval_f0(r, f)?;
                // If `gather` is set, no real second arg was supplied
                // at the call site; `v0` is a 2-tuple to unpack into
                // the two parameters (`v1` is a unit placeholder).
                if *gather
                    && let Val::List(list) = &v0
                    && list.len() == 2
                {
                    return Ok(eager.apply(list[0].clone(), list[1].clone()));
                }
                Ok(eager.apply(v0, v1))
            }
            Code::Native3(eager, code0, code1, code2) => {
                let v0 = code0.eval_f0(r, f)?;
                let v1 = code1.eval_f0(r, f)?;
                let v2 = code2.eval_f0(r, f)?;
                Ok(eager.apply(v0, v1, v2))
            }
            Code::NativeCustom(custom, args) => {
                let mut vals: Vec<Val> = args
                    .iter()
                    .map(|c| c.eval_f0(r, f))
                    .collect::<Result<_, _>>()?;
                match vals.len() {
                    1 => Ok(custom.apply(vals.remove(0), Val::Unit)),
                    2 => Ok(custom.apply(vals.remove(0), vals.remove(0))),
                    _ => {
                        panic!(
                            "NativeCustom: unexpected arg count {}",
                            vals.len()
                        )
                    }
                }
            }
            Code::NativeF0(eager) => Ok(eager.apply(r, f)),
            Code::NativeF1(eager, code0, span) => {
                let v0 = code0.eval_f0(r, f)?;
                eager.apply(r, f, v0, span.as_ref())
            }
            Code::NativeF2(eager, code0, code1, span) => {
                let v0 = code0.eval_f0(r, f)?;
                let v1 = code1.eval_f0(r, f)?;
                eager.apply(r, f, v0, v1, span.as_ref())
            }
            Code::NativeF3(eager, code0, code1, code2, span) => {
                let v0 = code0.eval_f0(r, f)?;
                let v1 = code1.eval_f0(r, f)?;
                let v2 = code2.eval_f0(r, f)?;
                eager.apply(r, f, v0, v1, v2, span.as_ref())
            }
            Code::Raise(exp_code, span) => {
                let value = exp_code.eval_f0(r, f)?;
                let (exn, payload) = exn_from_val(&value);
                Err(MorelError::Runtime2(exn, payload, span.clone()))
            }
            Code::RaiseCompileError(msg, span) => {
                Err(MorelError::CompileError(msg.clone(), span.clone()))
            }
            Code::RaiseIllegalArgument(msg, span) => {
                Err(MorelError::IllegalArgument(msg.clone(), span.clone()))
            }
            Code::RangeContains(cmp, range_code, value_code) => {
                let range = range_code.eval_f0(r, f)?;
                let value = value_code.eval_f0(r, f)?;
                Ok(Val::Bool(range_contains(&*cmp.0, &range, &value)))
            }
            Code::RangeCsOf(cmp, ranges_code) => {
                let ranges = ranges_code.eval_f0(r, f)?;
                let merged = from_ranges(ranges.expect_list(), &*cmp.0, None);
                Ok(BuiltInFunction::RangeContinuousSet
                    .constructor_val(Val::List(Rc::new(merged))))
            }
            Code::RangeDsComplement(discrete, set_code) => {
                let set = set_code.eval_f0(r, f)?;
                let ranges = match &set {
                    Val::Constructor(RANGE_DISCRETE_SET, inner) => {
                        inner.expect_list()
                    }
                    other => panic!(
                        "Range.complement: expected discrete_set, got {:?}",
                        other
                    ),
                };
                let complemented = complement(ranges, Some(&*discrete.0));
                Ok(BuiltInFunction::RangeDiscreteSet
                    .constructor_val(Val::List(Rc::new(complemented))))
            }
            Code::RangeDsOf(cmp, discrete, ranges_code) => {
                let ranges = ranges_code.eval_f0(r, f)?;
                let merged = from_ranges(
                    ranges.expect_list(),
                    &*cmp.0,
                    Some(&*discrete.0),
                );
                Ok(BuiltInFunction::RangeDiscreteSet
                    .constructor_val(Val::List(Rc::new(merged))))
            }
            Code::RangeEnumerate(cmp, discrete, set_code) => {
                let set = set_code.eval_f0(r, f)?;
                let ranges = match &set {
                    Val::Constructor(RANGE_DISCRETE_SET, inner) => {
                        inner.expect_list()
                    }
                    other => panic!(
                        "Range.toList/toBag: expected discrete_set, got {:?}",
                        other
                    ),
                };
                let out = enumerate_ranges(ranges, &*discrete.0, &*cmp.0);
                Ok(Val::List(Rc::new(out)))
            }
            Code::RangeFlatten(cmp, discrete, list_code, span) => {
                let list = list_code.eval_f0(r, f)?;
                let ranges = list.expect_list();
                let mut out: Vec<Val> = Vec::new();
                for range in ranges {
                    let ord = match range {
                        Val::Constructor(o, _) => *o,
                        other => panic!(
                            "Range.flatten: not a range value: {:?}",
                            other
                        ),
                    };
                    match discrete {
                        None => {
                            // Element type is not discrete: only POINT
                            // ranges are finite.
                            if ord != RANGE_POINT {
                                return Err(MorelError::Runtime(
                                    BuiltInExn::Size,
                                    span.clone(),
                                ));
                            }
                            out.push(
                                Bound::lower(range)
                                    .value
                                    .expect("POINT has a value"),
                            );
                        }
                        Some(d) => {
                            let lo = Bound::lower(range);
                            let hi = Bound::upper(range);
                            // The limit is unset only if the user
                            // unsets it, and then the default applies.
                            let max_len = r
                                .session
                                .config
                                .range_max_length
                                .clone()
                                .unwrap_or_else(|| {
                                    Rc::new(BigInt::from_u128((1 << 24) - 1))
                                });
                            if !enumerate_finite(
                                &lo, &hi, &*d.0, &*cmp.0, &max_len, &mut out,
                            ) {
                                return Err(MorelError::Runtime(
                                    BuiltInExn::Size,
                                    span.clone(),
                                ));
                            }
                        }
                    }
                }
                Ok(Val::List(Rc::new(out)))
            }
            Code::RecValBindings(items) => {
                // Phase 1: allocate one cell per binding and pre-bind
                // it to the let-binder's frame slot. Sibling closures'
                // `bind_codes` will see `Val::RecCell(cell)` when they
                // capture a not-yet-evaluated cross-reference.
                let cells: Vec<Arc<Mutex<Val>>> = items
                    .iter()
                    .map(|_| Arc::new(Mutex::new(Val::Unit)))
                    .collect();
                for (i, (slot, _, _)) in items.iter().enumerate() {
                    f.vals[*slot] = Val::RecCell(cells[i].clone());
                }
                // Phase 2: evaluate each closure expression in order.
                // Once a binding's slot has been overwritten with the
                // closure value, later bindings capture it directly
                // (not via the cell), but the cell is already shared
                // with any earlier closure that captured it.
                for (i, (slot, expr_code, _span)) in items.iter().enumerate() {
                    let v = expr_code.eval_f0(r, f)?;
                    *cells[i].lock().unwrap() = v.clone();
                    f.vals[*slot] = v;
                }
                Ok(Val::Unit)
            }
            Code::SelfRef => panic!(
                "Code::SelfRef should only appear inside Code::CreateClosure's \
                 bind_codes; reaching eval_f0 indicates a compiler bug"
            ),
            Code::TailApply(fn_code, arg_code) => {
                // Tail-call: package fn and arg as a sentinel that the
                // trampoline in `Frame::create_bind_and_eval` will bounce
                // on. Resolve `Val::Code(Link)` here in the current frame,
                // because the trampoline does not have access to the
                // outer frame needed by [`Code::CreateClosure`] to capture
                // its bound values. Also upgrade any `Val::ClosureWeak`
                // (a self-reference inside a closure-bound recursive
                // fn) to a strong `Val::Closure` before stashing it in
                // the TailCall: the trampoline may unwind the owning
                // frame before bouncing, dropping the cyclic Arc and
                // leaving a dangling Weak.
                let mut fn_ = fn_code.eval_f0(r, f)?;
                while let Val::Code(code) = &fn_
                    && let Code::Link(slot, _) = code.as_ref()
                {
                    let inner = r.shell.link_table.borrow().get(*slot);
                    match inner {
                        Some(inner) => fn_ = inner.eval_f0(r, f)?,
                        None => break,
                    }
                }
                if let Val::ClosureWeak(weak) = &fn_ {
                    fn_ = Val::Closure(weak.upgrade().expect(
                        "self-referential closure already dropped \
                         while emitting tail-call",
                    ));
                }
                let arg = arg_code.eval_f0(r, f)?;
                Ok(Val::TailCall(Box::new(fn_), Box::new(arg)))
            }
            Code::Tuple(codes) => {
                let mut values = Vec::with_capacity(codes.capacity());
                for code in codes {
                    values.push(code.eval_f0(r, f)?);
                }
                Ok(Val::List(Rc::new(values)))
            }
            Code::ValidatePartialArg1(func, code, span) => {
                let v = code.eval_f0(r, f)?;
                validate_partial_arg1(*func, &v, span)?;
                Ok(v)
            }
            _ => {
                todo!("eval_f0: {:?}", self)
            }
        }
    }

    pub fn eval_f1(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
        a0: &Val,
    ) -> Result<Val, MorelError> {
        match &self {
            // lint: sort until '#}' where '##Code::'
            Code::Apply(fn_code, arg_code) => {
                let fun = fn_code.eval_f0(r, f)?;
                let arg = arg_code.eval_f0(r, f)?;
                let closure = fun.expect_code().eval_f1(r, f, &arg)?;
                match closure {
                    Val::Closure(data) => Frame::create_bind_and_eval(
                        &data.frame_def,
                        &data.matches,
                        &data.bound_vals,
                        data.no_match.as_ref(),
                        r,
                        a0,
                    ),
                    Val::ClosureWeak(weak) => {
                        let arc = weak
                            .upgrade()
                            .expect("self-referential closure already dropped");
                        Frame::create_bind_and_eval(
                            &arc.frame_def,
                            &arc.matches,
                            &arc.bound_vals,
                            arc.no_match.as_ref(),
                            r,
                            a0,
                        )
                    }
                    _ => panic!("Expected closure"),
                }
            }
            Code::ApplyConstant(_, _) => {
                // Eval the call (which produces a function value such
                // as a Val::Closure), then apply that function to the
                // outer argument `a0`. Reached when an `ApplyConstant`
                // is itself the callee of an outer call — typically
                // `(plus 3) 4` where `plus 3` compiles to
                // `ApplyConstant(plus, 3)` and the outer `_ 4` calls
                // `eval_f1` on that.
                let result = self.eval_f0(r, f)?;
                result.apply_f1(r, f, a0)
            }
            Code::BindAnd(codes) => {
                // Apply each pattern to the same argument; succeed only
                // if all of them succeed.
                for code in codes {
                    let r2 = code.eval_f1(r, f, a0)?;
                    if !r2.expect_bool() {
                        return Ok(Val::Bool(false));
                    }
                }
                Ok(Val::Bool(true))
            }
            Code::BindCons(head_code, tail_code) => {
                let list = a0.expect_list();
                if list.is_empty() {
                    return Ok(Val::Bool(false));
                }
                let head_result = head_code.eval_f1(r, f, &list[0])?;
                if !head_result.expect_bool() {
                    return Ok(Val::Bool(false));
                }
                let tail = Val::List(Rc::new(list[1..].to_vec()));
                let tail_result = tail_code.eval_f1(r, f, &tail)?;
                Ok(tail_result)
            }
            Code::BindConstructor(name, pat_code) => {
                // Built-in value-carrying constructor: dispatch by name to
                // the matching Val variant.
                match (name.as_str(), a0) {
                    ("SOME", Val::Some(a)) => pat_code.eval_f1(r, f, a),
                    ("INL", Val::Inl(a)) => pat_code.eval_f1(r, f, a),
                    ("INR", Val::Inr(a)) => pat_code.eval_f1(r, f, a),
                    // `variant` constructors: each matches a `Val::Variant`
                    // whose inner type is consistent with the constructor.
                    (
                        "BOOL" | "INT" | "REAL" | "CHAR" | "STRING",
                        Val::Variant(boxed),
                    ) if matches!(
                        (name.as_str(), &boxed.0),
                        ("BOOL", Type::Primitive(PrimitiveType::Bool))
                            | ("INT", Type::Primitive(PrimitiveType::Int))
                            | ("REAL", Type::Primitive(PrimitiveType::Real))
                            | ("CHAR", Type::Primitive(PrimitiveType::Char))
                            | (
                                "STRING",
                                Type::Primitive(PrimitiveType::String)
                            )
                    ) =>
                    {
                        pat_code.eval_f1(r, f, &boxed.1)
                    }
                    ("LIST", Val::Variant(boxed)) => {
                        let elem_type = match &boxed.0 {
                            Type::List(t) => t.as_ref(),
                            _ => return Ok(Val::Bool(false)),
                        };
                        let rewrapped =
                            wrap_collection_elements(elem_type, &boxed.1);
                        pat_code.eval_f1(r, f, &rewrapped)
                    }
                    ("BAG", Val::Variant(boxed)) => {
                        let elem_type = match &boxed.0 {
                            Type::Bag(t) => t.as_ref(),
                            _ => return Ok(Val::Bool(false)),
                        };
                        let rewrapped =
                            wrap_collection_elements(elem_type, &boxed.1);
                        pat_code.eval_f1(r, f, &rewrapped)
                    }
                    ("VECTOR", Val::Variant(boxed)) => {
                        let elem_type = match &boxed.0 {
                            Type::Data(n, args)
                                if n == "vector" && !args.is_empty() =>
                            {
                                &args[0]
                            }
                            _ => return Ok(Val::Bool(false)),
                        };
                        let rewrapped =
                            wrap_collection_elements(elem_type, &boxed.1);
                        pat_code.eval_f1(r, f, &rewrapped)
                    }
                    ("VARIANT_SOME", Val::Variant(boxed))
                        if matches!(
                            (&boxed.0, &boxed.1),
                            (Type::Data(n, _), Val::Some(_)) if n == "option"
                        ) =>
                    {
                        if let Val::Some(inner) = &boxed.1 {
                            pat_code.eval_f1(r, f, inner)
                        } else {
                            unreachable!()
                        }
                    }
                    ("RECORD", Val::Variant(boxed)) => {
                        let rewrapped =
                            match wrap_record_pairs(&boxed.0, &boxed.1) {
                                Some(v) => v,
                                None => return Ok(Val::Bool(false)),
                            };
                        pat_code.eval_f1(r, f, &rewrapped)
                    }
                    _ => Ok(Val::Bool(false)),
                }
            }
            Code::BindConstructor2(tag, pat_code) => {
                // Datatype constructor pattern; the tag identifies
                // which constructor we expect.
                match a0 {
                    Val::Constructor(val_tag, inner) if val_tag == tag => {
                        if let Some(pat) = pat_code {
                            pat.eval_f1(r, f, inner)
                        } else {
                            Ok(Val::Bool(true))
                        }
                    }
                    _ => Ok(Val::Bool(false)),
                }
            }
            Code::BindList(codes) => {
                let list = a0.expect_list();
                if list.len() != codes.len() {
                    return Ok(Val::Bool(false));
                }
                Self::eval_all_f1(r, f, codes, list)
            }
            Code::BindLiteral(val) => Ok(Val::Bool(a0 == val)),
            Code::BindSlot(frame_def, slot) => {
                debug_assert!(
                    f.has_def(frame_def),
                    "bad frame in BindSlot(frame '{}', slot {})",
                    frame_def.description,
                    slot
                );
                f.vals[*slot] = a0.clone();
                Ok(Val::Bool(true))
            }
            Code::BindTuple(codes) => {
                let list = a0.expect_list();
                Self::eval_all_f1(r, f, codes, list)
            }
            Code::BindWildcard => Ok(Val::Bool(true)),
            Code::Case(codes, no_match) => {
                let mut i = 1;
                while i < codes.len() {
                    let pat = &codes[i];
                    let matched = pat.eval_f1(r, f, a0)?;
                    if matched.expect_bool() {
                        let expr = &codes[i + 1];
                        return expr.eval_f0(r, f);
                    }
                    i += 2;
                }
                Err(no_match.clone().unwrap_or_else(|| {
                    MorelError::Runtime(BuiltInExn::Match, Span::new("stdIn"))
                }))
            }
            Code::Constant(_, v) => Ok(v.clone()),
            Code::ConstructorWrap(tag) => {
                Ok(Val::Constructor(*tag, Box::new(a0.clone())))
            }
            Code::CreateClosure(frame_def, matches, bind_codes, no_match) => {
                // Build the closure's bound values from the current
                // frame, then immediately apply it to `a0`. This is
                // used by `ValDeclAction`, which wraps an expression
                // in a unit-arg fn and calls eval_f1 — when the
                // wrapped expression captures variables (e.g. a
                // previously-defined `it`), the wrapper compiles to
                // a CreateClosure rather than a plain Fn.
                let values = capture_bound_vals(bind_codes, r, f)?;
                Frame::create_bind_and_eval(
                    frame_def,
                    matches,
                    &values,
                    no_match.as_ref(),
                    r,
                    a0,
                )
            }
            Code::Fn(frame_def, pat_expr_codes, no_match) => {
                Frame::create_and_eval(
                    frame_def,
                    pat_expr_codes,
                    no_match.as_ref(),
                    r,
                    a0,
                )
            }
            Code::Link(slot, name) => {
                // Resolve the link via the shell-wide LinkTable.
                // The slot is an absolute index that was assigned
                // when the recursive binding was compiled and
                // remains valid for the lifetime of the shell
                // (see crate::eval::link_table::LinkTable).
                let code = r.shell.link_table.borrow().get(*slot);
                if let Some(code) = code {
                    return code.eval_f1(r, f, a0);
                }
                // Last-resort fallback: if the slot has somehow
                // not been filled (it should always be, by the
                // time the runtime can reach it), look up the
                // binding by name in the shell environment. This
                // path also catches calls to top-level bindings
                // that the inliner chose not to substitute.
                let val = r.shell.get_val(name).cloned().unwrap_or_else(|| {
                    panic!("link '{}' not found in environment", name)
                });
                val.apply_f1(r, f, a0)
            }
            Code::Nth(type_, slot) => {
                // For `Val::File`, the slots are the file's directory
                // entries — looked up by name (from the field's
                // `Label` in the static type, which the type-resolver
                // populated from the file's current state) and
                // returned as a child `Val::File`. Missing entries
                // surface as `Val::Unit`, matching morel-java's
                // behavior for an unknown / not-yet-expanded child.
                if let Val::File(file) = &a0 {
                    let field_name = match type_.as_ref() {
                        Type::Record(_, fields) => {
                            fields.keys().nth(*slot).map(Label::to_string)
                        }
                        _ => None,
                    };
                    if let Some(name) = field_name {
                        use crate::eval::file::FileState;
                        let child = match &*file.state.borrow() {
                            FileState::Directory { entries } => {
                                entries.get(&Label::from(name.clone())).cloned()
                            }
                            _ => None,
                        };
                        if let Some(c) = child {
                            // Expand on access so successive field
                            // accesses see the widened type.
                            c.expand();
                            // A data file (CSV / CSV.gz) materialises
                            // as a `Val::List` of records here; a
                            // sub-directory stays a `Val::File`.
                            return file_as_val(&c).map_err(|message| {
                                MorelError::Runtime2(
                                    BuiltInExn::Fail,
                                    Some(message),
                                    // The file has no position in the
                                    // program; morel-java's is zero.
                                    Span::new("0.0-0.0"),
                                )
                            });
                        }
                        return Ok(Val::Unit);
                    }
                }
                Ok(a0.expect_list()[*slot].clone())
            }
            _ => {
                todo!("eval: {:?}", self)
            }
        }
    }

    fn eval_all_f1(
        r: &mut EvalEnv,
        f: &mut Frame,
        codes: &[Code],
        list: &[Val],
    ) -> Result<Val, MorelError> {
        for (code, val) in zip(codes, list) {
            let result = code.eval_f1(r, f, val)?;
            if !result.expect_bool() {
                // One match failed. Return false.
                return Ok(result);
            }
        }
        // All matches succeeded. Return true.
        Ok(Val::Bool(true))
    }

    fn write_codes(
        f: &mut Formatter,
        prefix: &str,
        codes: &[Code],
        suffix: &str,
    ) -> FmtResult {
        write!(f, "{}", prefix)?;
        for (i, code) in codes.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", code)?;
        }
        write!(f, "{}", suffix)
    }
}

/// Re-wraps the elements of a homogeneous LIST/BAG/VECTOR variant value
/// as `Val::Variant((elem_type, elem))` so that a constructor pattern
/// (e.g. `LIST (v::vs)`) hands the inner pattern a list of variants
/// rather than raw element values. If the elements are already variants
/// (the heterogeneous case where `elem_type` is `variant`), they are
/// passed through unchanged. Returns the rewritten `Val::List`.
fn wrap_collection_elements(elem_type: &Type, value: &Val) -> Val {
    let items = match value {
        Val::List(items) => items,
        _ => return value.clone(),
    };
    let already_variant = matches!(
        elem_type,
        Type::Data(name, _) if name == "variant"
    );
    if already_variant {
        return value.clone();
    }
    let wrapped: Vec<Val> = items
        .iter()
        .map(|v| match v {
            Val::Variant(_) => v.clone(),
            _ => Val::Variant(Box::new((elem_type.clone(), v.clone()))),
        })
        .collect();
    Val::List(Rc::new(wrapped))
}

/// Re-wraps the fields of a RECORD variant value as the list of
/// `(label, variant)` pairs that the constructor takes. Returns
/// `None` if the variant's inner type isn't a record/tuple, signalling
/// the pattern doesn't match.
fn wrap_record_pairs(inner_type: &Type, value: &Val) -> Option<Val> {
    let values = match value {
        Val::List(items) => items,
        Val::Unit => &Vec::new(),
        _ => return None,
    };
    let pairs: Vec<Val> = match inner_type {
        Type::Record(_, fields) => fields
            .iter()
            .zip(values.iter())
            .map(|((label, field_type), v)| {
                let inner = match v {
                    Val::Variant(_) => v.clone(),
                    _ => Val::Variant(Box::new((
                        (**field_type).clone(),
                        v.clone(),
                    ))),
                };
                Val::List(Rc::new(vec![
                    Val::String((label.to_string()).into()),
                    inner,
                ]))
            })
            .collect(),
        Type::Tuple(types) => types
            .iter()
            .zip(values.iter())
            .enumerate()
            .map(|(i, (field_type, v))| {
                let inner = match v {
                    Val::Variant(_) => v.clone(),
                    _ => Val::Variant(Box::new((
                        (**field_type).clone(),
                        v.clone(),
                    ))),
                };
                Val::List(Rc::new(vec![
                    Val::String(((i + 1).to_string()).into()),
                    inner,
                ]))
            })
            .collect(),
        Type::Primitive(PrimitiveType::Unit) => Vec::new(),
        _ => return None,
    };
    Some(Val::List(Rc::new(pairs)))
}

fn capture_bound_vals(
    bind_codes: &[Code],
    r: &mut EvalEnv,
    f: &mut Frame,
) -> Result<Vec<Val>, MorelError> {
    let mut values = Vec::with_capacity(bind_codes.len());
    for bind_code in bind_codes {
        values.push(bind_code.eval_f0(r, f)?);
    }
    Ok(values)
}

/// Returns the code for the 2nd arg of an `Eager2` call plus a
/// `gather` flag.
///
/// Compile sometimes provides only one code for a 2-arg `Eager2`
/// built-in — e.g. from `f over e` aggregates, or when a single
/// record-typed arg must be unpacked into two parameters at runtime
/// (as in `Real.fromManExp {exp, man}`). In that case, synthesize
/// a cheap `Val::Unit` placeholder and set `gather = true` so that
/// `Code::Native2`'s evaluator unpacks `v0`'s tuple elements into
/// `a0, a1`.
/// Implements `Range.contains r x` for the given range value `r` and
/// element `x`, using `cmp` to compare `x` against the range's bounds.
pub(crate) fn range_contains(
    cmp: &dyn Comparator,
    range: &Val,
    value: &Val,
) -> bool {
    let (ord, inner) = match range {
        Val::Constructor(ord, inner) => (*ord, inner.as_ref()),
        _ => panic!("Range.contains: not a range value: {:?}", range),
    };
    match ord {
        RANGE_ALL => true,
        RANGE_POINT => cmp.compare(value, inner).is_eq(),
        RANGE_AT_LEAST => cmp.compare(value, inner).is_ge(),
        RANGE_GREATER_THAN => cmp.compare(value, inner).is_gt(),
        RANGE_AT_MOST => cmp.compare(value, inner).is_le(),
        RANGE_LESS_THAN => cmp.compare(value, inner).is_lt(),
        RANGE_CLOSED => {
            let pair = inner.expect_list();
            cmp.compare(value, &pair[0]).is_ge()
                && cmp.compare(value, &pair[1]).is_le()
        }
        RANGE_OPEN => {
            let pair = inner.expect_list();
            cmp.compare(value, &pair[0]).is_gt()
                && cmp.compare(value, &pair[1]).is_lt()
        }
        RANGE_CLOSED_OPEN => {
            let pair = inner.expect_list();
            cmp.compare(value, &pair[0]).is_ge()
                && cmp.compare(value, &pair[1]).is_lt()
        }
        RANGE_OPEN_CLOSED => {
            let pair = inner.expect_list();
            cmp.compare(value, &pair[0]).is_gt()
                && cmp.compare(value, &pair[1]).is_le()
        }
        RANGE_CONTINUOUS_SET | RANGE_DISCRETE_SET => {
            // The wrapper carries a normalized `Val::List` of ranges;
            // binary-search it.
            set_contains(inner.expect_list(), value, cmp)
        }
        _ => {
            panic!("Range.contains: unknown range constructor tag {}", ord)
        }
    }
}

fn code_or_gather(codes: &[Box<Code>], n: usize) -> (Box<Code>, bool) {
    if codes.len() == n + 1 {
        (codes[n].clone(), false)
    } else {
        assert_eq!(codes.len(), n);
        (
            Box::new(Code::new_constant(
                &Type::Primitive(PrimitiveType::Unit),
                Val::Unit,
            )),
            true,
        )
    }
}

impl Display for Code {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        match self {
            // lint: sort until '#}' where '##Self::'
            Self::Apply(fn_code, arg_code) => {
                write!(f, "apply(fn {} arg {})", fn_code, arg_code)
            }
            Self::ApplyClosure(fn_code, arg_code, _) => {
                write!(f, "applyClosure(fn {} arg {})", fn_code, arg_code)
            }
            Self::ApplyConstant(fn_code, arg_code) => {
                write!(f, "apply(fn {} arg {})", fn_code, arg_code)
            }
            Self::Bind(v) => write!(f, "bind({} = {})", v.0, v.1),
            Self::BindAnd(codes) => {
                Self::write_codes(f, "bindAnd(", codes, ")")
            }
            Self::BindCons(head, tail) => {
                write!(f, "bindCons({}, {})", head, tail)
            }
            Self::BindConstructor(name, inner) => {
                write!(f, "bindCon({}, {})", name, inner)
            }
            Self::BindConstructor2(tag, _) => {
                write!(f, "bindCon2(#{})", tag)
            }
            Self::BindList(codes) => {
                Self::write_codes(f, "bindList(", codes, ")")
            }
            Self::BindLiteral(v) => write!(f, "{}", v),
            Self::BindSlot(_, slot) => write!(f, "bind({})", slot),
            Self::BindTuple(codes) => {
                Self::write_codes(f, "bindTuple(", codes, ")")
            }
            Self::BindWildcard => write!(f, "_"),
            Self::Case(codes, _) => Self::write_codes(f, "case(", codes, ")"),
            Self::Check(check) => write!(
                f,
                "check(condition {} value {} {} {})",
                check.condition, check.value, check.name, check.blame
            ),
            Self::Compare(_, a, b) => write!(f, "compare({}, {})", a, b),
            Self::Constant(_, v) => match v {
                Val::Char(c) => write!(f, "constant({})", c),
                Val::Fn(fun) => {
                    write!(f, "constant({})", plan_label(&format!("{:?}", fun)))
                }
                Val::Real(x) => {
                    write!(f, "constant({})", real_plan_constant(*x))
                }
                Val::String(s) => write!(f, "constant({})", s),
                Val::Unit => write!(f, "constant([NONE])"),
                // Plans render integers Java-style (`-1`), not with morel's
                // unary-minus spelling (`~1`) that `Val`'s own `Display` uses.
                Val::Int(i) => write!(f, "constant({})", i),
                Val::List(_) | Val::Some(_) => {
                    write!(f, "constant({})", plan_value(v))
                }
                _ => write!(f, "constant({})", v),
            },
            Self::ConstructorWrap(tag) => {
                write!(f, "conWrap(#{})", tag)
            }
            Self::CreateClosure(_, matches, bind_codes, _) => {
                write!(f, "createClosure(captures(")?;
                let mut first = true;
                for c in bind_codes {
                    if !first {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", c)?;
                    first = false;
                }
                write!(f, "), body(")?;
                if let Some((_, body)) = matches.first() {
                    write!(f, "{}", body)?;
                }
                write!(f, "))")
            }
            Self::ElemSet(code, elements, negate) => write!(
                f,
                "{}({}, set {})",
                if *negate { "notElemSet" } else { "elemSet" },
                code,
                plan_value(&Val::List(Rc::new(elements.list.clone())))
            ),
            Self::ExtremeBy(_, greatest, key, code, _) => write!(
                f,
                "{}({}, {})",
                if *greatest { "maxBy" } else { "minBy" },
                key,
                code
            ),
            Self::Fn(_, matches, _) => {
                write!(f, "fn(")?;
                let mut first = true;
                for (pat, expr) in matches.iter() {
                    if first {
                        first = false;
                    } else {
                        write!(f, ", ")?;
                    }
                    write!(f, "{} => {}", pat, expr)?;
                }
                write!(f, ")")
            }
            Self::FromRowSink(factory) => {
                write!(f, "from(sink ")?;
                factory.create().fmt_plan(f)?;
                write!(f, ")")
            }
            Self::GetLocal(_, slot) => write!(f, "get({})", slot),
            Self::Let(codes, result_code) => {
                Self::write_codes(f, "let(", codes, "")?;
                write!(f, " in {})", result_code)
            }
            Self::Link(slot, name) => write!(f, "link({}, {})", slot, name),
            Self::MapElements(elements_code, over_code, _slots) => {
                write!(f, "mapElements({}, {})", elements_code, over_code)
            }
            Self::Max(_, code, _) => write!(f, "max({})", code),
            Self::Min(_, code, _) => write!(f, "min({})", code),
            Self::Native0(eager) => {
                write!(f, "apply(fnValue {})", plan_label(&eager.to_string()))
            }
            Self::Native1(eager, code0) => {
                write!(f, "apply(fnValue {}, argCode {})", eager.plan(), code0)
            }
            Self::Native2(eager, code0, code1, _gather) => {
                write!(
                    f,
                    "apply2(fnValue {}, {}, {})",
                    eager.plan(),
                    code0,
                    code1,
                )
            }
            Self::Native3(eager, code0, code1, code2) => {
                write!(
                    f,
                    "apply3(fnValue {}, {}, {}, {})",
                    eager.plan(),
                    code0,
                    code1,
                    code2
                )
            }
            Self::NativeCustom(custom, codes) => Self::write_codes(
                f,
                &format!(
                    "apply(fnValue {}, argCode tuple(",
                    plan_label(&custom.to_string())
                ),
                codes,
                "))",
            ),
            Self::NativeF0(eager) => {
                write!(f, "apply0(fnValue {})", eager.plan(),)
            }
            Self::NativeF1(eager, code0, _span) => {
                // The span is threaded for error reporting; morel-java does
                // not surface it in the plan, so it is dropped here.
                write!(f, "apply(fnValue {}, argCode {})", eager.plan(), code0)
            }
            Self::NativeF2(eager, code0, code1, _span) => {
                write!(
                    f,
                    "apply2(fnValue {}, {}, {})",
                    eager.plan(),
                    code0,
                    code1,
                )
            }
            Self::NativeF3(eager, code0, code1, code2, _span) => {
                write!(
                    f,
                    "apply3(fnValue {}, {}, {}, {})",
                    eager.plan(),
                    code0,
                    code1,
                    code2,
                )
            }
            Self::Nth(_, slot) => write!(f, "nth:{}", slot),
            Self::Raise(code, _) => write!(f, "raise({})", code),
            Self::RaiseCompileError(msg, _) => {
                write!(f, "raiseCompileError({})", msg)
            }
            Self::RaiseIllegalArgument(msg, _) => {
                write!(f, "raiseIllegalArgument({})", msg)
            }
            Self::RangeContains(_, range_code, code) => {
                write!(f, "rangeContains({}, {})", range_code, code)
            }
            Self::RangeCsOf(_, code) => write!(f, "rangeCsOf({})", code),
            Self::RangeDsComplement(_, code) => {
                write!(f, "rangeDsComplement({})", code)
            }
            Self::RangeDsOf(_, _, code) => write!(f, "rangeDsOf({})", code),
            Self::RangeEnumerate(_, _, code) => {
                write!(f, "rangeEnumerate({})", code)
            }
            Self::RangeFlatten(_, _, code, _) => {
                write!(f, "rangeFlatten({})", code)
            }
            Self::RecValBindings(items) => {
                write!(f, "recValBindings(")?;
                for (i, (slot, code, _)) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "slot {}: {}", slot, code)?;
                }
                write!(f, ")")
            }
            Self::SelfRef => write!(f, "self"),
            Self::TailApply(fn_code, arg_code) => {
                write!(f, "tailApply({}, {})", fn_code, arg_code)
            }
            Self::Tuple(codes) => {
                // morel-java's describer prints a node with no arguments as
                // its bare name, so an empty tuple is `tuple`, not `tuple()`.
                if codes.is_empty() {
                    write!(f, "tuple")
                } else {
                    Self::write_codes(f, "tuple(", codes, ")")
                }
            }
            Self::ValidatePartialArg1(func, code, _span) => {
                write!(f, "validate({}, {})", func.full_name(), code)
            }
        }
    }
}

/// Stack frame for evaluating [Code].
pub struct Frame<'a> {
    pub vals: &'a mut [Val],
    /// Identity of the [`FrameDef`] this frame was created for, or
    /// `None` for placeholder frames that are not associated with any
    /// particular function activation. Compared by [`Arc::ptr_eq`] in
    /// `has_def` so that a length match alone never causes a false
    /// positive.
    pub frame_def: Option<Arc<FrameDef>>,
}

impl<'a> Frame<'a> {
    /// Returns whether this frame was created for the given [`FrameDef`].
    pub(crate) fn has_def(&self, frame_def: &Arc<FrameDef>) -> bool {
        match &self.frame_def {
            Some(fd) => Arc::ptr_eq(fd, frame_def),
            None => false,
        }
    }
}

impl<'a> Frame<'a> {
    /// Creates a frame, binds an argument to one of several patterns,
    /// and executes the corresponding expression.
    ///
    /// This is the implementation of a function call.
    fn create_and_eval(
        frame_def: &Arc<FrameDef>,
        matches: &[(Code, Code)],
        no_match: Option<&MorelError>,
        r: &mut EvalEnv,
        arg: &Val,
    ) -> Result<Val, MorelError> {
        assert!(frame_def.bound_vars.is_empty());
        let mut val_vec: Vec<Val> =
            vec![Val::Char('a'); frame_def.local_vars.len()];
        let result =
            Self::eval(frame_def, &mut val_vec, matches, no_match, r, arg)?;
        Self::trampoline(r, result)
    }

    pub(crate) fn create_bind_and_eval(
        frame_def: &Arc<FrameDef>,
        matches: &[(Code, Code)],
        bound_vals: &[Val],
        no_match: Option<&MorelError>,
        r: &mut EvalEnv,
        arg: &Val,
    ) -> Result<Val, MorelError> {
        let mut val_vec: Vec<Val> = bound_vals
            .iter()
            .cloned()
            .chain(repeat_n(Val::Unit, frame_def.local_vars.len()))
            .collect();
        let result =
            Self::eval(frame_def, &mut val_vec, matches, no_match, r, arg)?;
        Self::trampoline(r, result)
    }

    /// Bounces on [`Val::TailCall`] sentinels until a real value (or
    /// error) is produced. Each bounce performs ONE body evaluation
    /// (without further trampolining), so a chain of tail-recursive
    /// calls — including mutual recursion — executes in O(1) Rust
    /// stack space.
    fn trampoline(
        r: &mut EvalEnv,
        mut current: Val,
    ) -> Result<Val, MorelError> {
        while let Val::TailCall(fn_box, arg_box) = current {
            current = Self::dispatch_no_trampoline(r, &fn_box, &arg_box)?;
        }
        Ok(current)
    }

    /// Dispatches a single function application step WITHOUT
    /// trampolining: returns whatever the body produces, including a
    /// [`Val::TailCall`] sentinel. Used inside [`Self::trampoline`]
    /// so that bouncing on tail calls does not introduce additional
    /// trampoline layers (which would defeat the O(1) stack guarantee).
    fn dispatch_no_trampoline(
        r: &mut EvalEnv,
        fn_val: &Val,
        arg: &Val,
    ) -> Result<Val, MorelError> {
        match fn_val {
            Val::Closure(data) => {
                let mut val_vec: Vec<Val> = data
                    .bound_vals
                    .iter()
                    .cloned()
                    .chain(repeat_n(Val::Unit, data.frame_def.local_vars.len()))
                    .collect();
                Self::eval(
                    &data.frame_def,
                    &mut val_vec,
                    &data.matches,
                    data.no_match.as_ref(),
                    r,
                    arg,
                )
            }
            Val::ClosureWeak(weak) => {
                let arc = weak
                    .upgrade()
                    .expect("self-referential closure already dropped");
                Self::dispatch_no_trampoline(r, &Val::Closure(arc), arg)
            }
            Val::RecCell(cell) => {
                let v = cell.lock().unwrap().clone();
                Self::dispatch_no_trampoline(r, &v, arg)
            }
            Val::Code(code) => match code.as_ref() {
                Code::Fn(frame_def, matches, no_match) => {
                    let mut val_vec: Vec<Val> =
                        vec![Val::Char('a'); frame_def.local_vars.len()];
                    Self::eval(
                        frame_def,
                        &mut val_vec,
                        matches,
                        no_match.as_ref(),
                        r,
                        arg,
                    )
                }
                Code::Link(slot, _name) => {
                    let inner = r.shell.link_table.borrow().get(*slot);
                    if let Some(inner) = inner {
                        Self::dispatch_no_trampoline(r, &Val::Code(inner), arg)
                    } else {
                        panic!("Link slot {} not filled", slot)
                    }
                }
                _ => {
                    let mut local_vec: Vec<Val> = Vec::new();
                    let mut frame = Frame {
                        vals: &mut local_vec,
                        frame_def: None,
                    };
                    code.eval_f1(r, &mut frame, arg)
                }
            },
            _ => {
                let mut local_vec: Vec<Val> = Vec::new();
                let mut frame = Frame {
                    vals: &mut local_vec,
                    frame_def: None,
                };
                fn_val.apply_f1(r, &mut frame, arg)
            }
        }
    }

    fn eval(
        frame_def: &Arc<FrameDef>,
        val_vec: &mut [Val],
        matches: &[(Code, Code)],
        no_match: Option<&MorelError>,
        r: &mut EvalEnv,
        arg: &Val,
    ) -> Result<Val, MorelError> {
        for (pat_code, expr_code) in matches {
            let mut frame = Frame {
                vals: &mut val_vec[..],
                frame_def: Some(frame_def.clone()),
            };
            match pat_code.eval_f1(r, &mut frame, arg) {
                Ok(Val::Bool(true)) => {
                    // We got a match, and value(s) were bound to the frame.
                    // Now evaluate the expression.
                    return expr_code.eval_f0(r, &mut frame);
                }
                Ok(_) => {
                    // This one did not match.
                    // Carry on to the next pattern-expression pair.
                }
                Err(e) => return Err(e),
            }
        }
        Err(no_match.cloned().unwrap_or_else(|| {
            MorelError::Runtime(BuiltInExn::Match, Span::new("stdIn"))
        }))
    }

    pub(crate) fn assign(&mut self, ordinal: usize, a0: &Val) {
        self.vals[ordinal] = a0.clone();
    }
}

/// Evaluation environment for [Code].
///
/// Function parameters holding an evaluation environment are typically named
/// `r`.
pub struct EvalEnv<'a> {
    pub session: &'a Session,
    pub shell: &'a Kernel,
    effects: &'a mut Vec<Effect>,
}

impl<'a> EvalEnv<'a> {
    pub(crate) fn new(
        session: &'a Session,
        shell: &'a Kernel,
        effects: &'a mut Vec<Effect>,
    ) -> Self {
        EvalEnv {
            session,
            shell,
            effects,
        }
    }
}

impl EvalEnv<'_> {
    /// Returns the effects emitted so far, which have not been applied.
    pub fn pending_effects(&self) -> &[Effect] {
        self.effects
    }

    /// Emits an effect to be applied later.
    pub fn emit_effect(&mut self, effect: Effect) {
        self.effects.push(effect);
    }
}

/// Implementation of a function is an [Eager2] or ...
#[derive(Copy, Clone, PartialEq, Debug)]
pub enum Impl {
    // lint: sort until '#}'
    Custom(Custom),
    E0(Eager0),
    E1(Eager1),
    E2(Eager2),
    E3(Eager3),
    EF0(EagerF0),
    EF1(EagerF1),
    EF2(EagerF2),
    EF3(EagerF3),
    EF4(EagerF4),
}

/// Returns the type of a structure, as `Sys.env` writes it, with each
/// aggregate that has a variant for each type of element, such as `avg`,
/// and each member with several forms, such as `Range.contains`, written
/// as all of them, `avg:multi(int bag -> real,int list -> real, ...)`, as
/// morel-java writes an overloaded member.
fn multi(structure: &str, record_type: &str) -> String {
    let mut s = record_type.to_string();
    let members = library::STRUCTURE_OVERLOADS
        .iter()
        .filter(|(s, _, _)| *s == structure)
        .map(|(_, m, fs)| {
            (*m, fs.iter().map(|f| (*f.get_type()).clone()).collect())
        });
    for (name, types) in
        library::aggregate_overloads().into_iter().chain(members)
    {
        let Some(first) = types.first() else {
            continue;
        };
        let all: Vec<String> = types.iter().map(|t| format!("{}", t)).collect();
        for (before, after) in [("{", ","), ("{", "}"), (" ", ","), (" ", "}")]
        {
            let from = format!("{}{}:{}{}", before, name, first, after);
            let to =
                format!("{}{}:multi({}){}", before, name, all.join(","), after);
            s = s.replace(&from, &to);
        }
    }
    s
}

/// The elements of a constant collection, for [`Code::ElemSet`]: a set
/// to look values up in, and the collection, in its order, to print.
#[derive(Debug)]
pub struct ElemSet {
    set: HashSet<Val>,
    list: Vec<Val>,
}

impl ElemSet {
    /// Creates a set of the elements of a collection.
    #[allow(clippy::mutable_key_type)] // a constant never holds RecCell
    pub(crate) fn new(list: &[Val]) -> Self {
        // An empty list and the unit are equal, as `=` compares them.
        let norm = |v: &Val| match v {
            Val::List(items) if items.is_empty() => Val::Unit,
            other => other.clone(),
        };
        ElemSet {
            set: list.iter().map(norm).collect(),
            list: list.to_vec(),
        }
    }

    /// Returns whether a value is an element.
    fn contains(&self, v: &Val) -> bool {
        match v {
            Val::List(items) if items.is_empty() => {
                self.set.contains(&Val::Unit)
            }
            _ => self.set.contains(v),
        }
    }
}

impl PartialEq for ElemSet {
    fn eq(&self, other: &Self) -> bool {
        self.list == other.list
    }
}

/// Function implementation that takes no arguments (constants).
#[derive(Copy, Clone, PartialEq, Debug, strum_macros::Display)]
pub enum Eager0 {
    // lint: sort until '#}'
    BoolFalse,
    BoolTrue,
    CharMaxChar,
    CharMaxOrd,
    CharMinChar,
    DecimalMaxFinite,
    DecimalMinPos,
    DecimalPrecision,
    DecimalRadix,
    ExnBind,
    ExnChr,
    ExnConstraint,
    ExnDiv,
    ExnDomain,
    ExnEmpty,
    ExnMatch,
    ExnOverflow,
    ExnSize,
    ExnSpan,
    ExnSubscript,
    ExnUnequalLengths,
    ExnUnordered,
    IntMaxInt,
    IntMinInt,
    IntPrecision,
    ListNil,
    MathE,
    MathPi,
    MonthApr,
    MonthAug,
    MonthDec,
    MonthFeb,
    MonthJan,
    MonthJul,
    MonthJun,
    MonthMar,
    MonthMay,
    MonthNov,
    MonthOct,
    MonthSep,
    OptionNone,
    OrderEqual,
    OrderGreater,
    OrderLess,
    PpEmpty,
    PpHardLine,
    PpLine,
    PpLineBreak,
    PpSoftBreak,
    PpSoftLine,
    RangeAll,
    RealMaxFinite,
    RealMinNormalPos,
    RealMinPos,
    RealNegInf,
    RealPosInf,
    RealPrecision,
    RealRadix,
    StringCvtRadixBin,
    StringCvtRadixDec,
    StringCvtRadixHex,
    StringCvtRadixOct,
    StringCvtRealfmtExact,
    StringMaxSize,
    TimeZeroTime,
    VariantNone,
    VariantUnit,
    VectorMaxLen,
    WeekdayFri,
    WeekdayMon,
    WeekdaySat,
    WeekdaySun,
    WeekdayThu,
    WeekdayTue,
    WeekdayWed,
    WordWordSize,
    ZAttempt,
    ZCheck,
    ZRequire,
}

impl Eager0 {
    pub(crate) fn apply(&self) -> Val {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::Eager0::*;

        match &self {
            // lint: sort until '#}' where '##[A-Z]'
            BoolFalse => Val::Bool(false),
            BoolTrue => Val::Bool(true),
            CharMaxChar => Val::Char(Char::MAX_CHAR),
            CharMaxOrd => Val::Int(Char::MAX_ORD),
            CharMinChar => Val::Char(Char::MIN_CHAR),
            DecimalMaxFinite => Val::Decimal(decimal::Decimal::max_finite()),
            DecimalMinPos => Val::Decimal(decimal::Decimal::min_pos()),
            DecimalPrecision => Val::Int(decimal::PRECISION as i32),
            DecimalRadix => Val::Int(10),
            // `$check` is compiled, never evaluated as a value: the
            // compiler turns an application of it into the check itself,
            // because it needs the value's type to quote it in the
            // message. The registry still wants an implementation.
            ExnBind => BuiltInFunction::ExnBind.nullary_constructor_val(),
            ExnChr => BuiltInFunction::ExnChr.nullary_constructor_val(),
            ExnConstraint => {
                BuiltInFunction::ExnConstraint.nullary_constructor_val()
            }
            ExnDiv => BuiltInFunction::ExnDiv.nullary_constructor_val(),
            ExnDomain => BuiltInFunction::ExnDomain.nullary_constructor_val(),
            ExnEmpty => BuiltInFunction::ExnEmpty.nullary_constructor_val(),
            ExnMatch => BuiltInFunction::ExnMatch.nullary_constructor_val(),
            ExnOverflow => {
                BuiltInFunction::ExnOverflow.nullary_constructor_val()
            }
            ExnSize => BuiltInFunction::ExnSize.nullary_constructor_val(),
            ExnSpan => BuiltInFunction::ExnSpan.nullary_constructor_val(),
            ExnSubscript => {
                BuiltInFunction::ExnSubscript.nullary_constructor_val()
            }
            ExnUnequalLengths => {
                BuiltInFunction::ExnUnequalLengths.nullary_constructor_val()
            }
            ExnUnordered => {
                BuiltInFunction::ExnUnordered.nullary_constructor_val()
            }
            IntMaxInt => Val::Some(Box::new(Val::Int(i32::MAX))),
            IntMinInt => Val::Some(Box::new(Val::Int(i32::MIN))),
            IntPrecision => Val::Some(Box::new(Val::Int(32))),
            ListNil => Val::List(Rc::new(vec![])),
            MathE => Val::Real(Math::E),
            MathPi => Val::Real(Math::PI),
            MonthApr => BuiltInFunction::MonthApr.nullary_constructor_val(),
            MonthAug => BuiltInFunction::MonthAug.nullary_constructor_val(),
            MonthDec => BuiltInFunction::MonthDec.nullary_constructor_val(),
            MonthFeb => BuiltInFunction::MonthFeb.nullary_constructor_val(),
            MonthJan => BuiltInFunction::MonthJan.nullary_constructor_val(),
            MonthJul => BuiltInFunction::MonthJul.nullary_constructor_val(),
            MonthJun => BuiltInFunction::MonthJun.nullary_constructor_val(),
            MonthMar => BuiltInFunction::MonthMar.nullary_constructor_val(),
            MonthMay => BuiltInFunction::MonthMay.nullary_constructor_val(),
            MonthNov => BuiltInFunction::MonthNov.nullary_constructor_val(),
            MonthOct => BuiltInFunction::MonthOct.nullary_constructor_val(),
            MonthSep => BuiltInFunction::MonthSep.nullary_constructor_val(),
            OptionNone => Val::Unit,
            OrderEqual => Val::Order(Order(Ordering::Equal)),
            OrderGreater => Val::Order(Order(Ordering::Greater)),
            OrderLess => Val::Order(Order(Ordering::Less)),
            PpEmpty => Val::Doc(Rc::new(lindig::empty())),
            PpHardLine => Val::Doc(Rc::new(lindig::hard_line())),
            PpLine => Val::Doc(Rc::new(lindig::line())),
            PpLineBreak => Val::Doc(Rc::new(lindig::line_break())),
            PpSoftBreak => Val::Doc(Rc::new(lindig::soft_break())),
            PpSoftLine => Val::Doc(Rc::new(lindig::soft_line())),
            RangeAll => BuiltInFunction::RangeAll.nullary_constructor_val(),
            RealMaxFinite => Val::Real(f32::MAX),
            RealMinNormalPos => Val::Real(f32::MIN_POSITIVE),
            // Smallest denormalized positive (2^-149)
            RealMinPos => Val::Real(1.4e-45_f32),
            RealNegInf => Val::Real(f32::NEG_INFINITY),
            RealPosInf => Val::Real(f32::INFINITY),
            RealPrecision => Val::Int(24), // IEEE 754 single precision
            RealRadix => Val::Int(2),
            StringCvtRadixBin => {
                BuiltInFunction::StringCvtRadixBin.nullary_constructor_val()
            }
            StringCvtRadixDec => {
                BuiltInFunction::StringCvtRadixDec.nullary_constructor_val()
            }
            StringCvtRadixHex => {
                BuiltInFunction::StringCvtRadixHex.nullary_constructor_val()
            }
            StringCvtRadixOct => {
                BuiltInFunction::StringCvtRadixOct.nullary_constructor_val()
            }
            StringCvtRealfmtExact => {
                BuiltInFunction::StringCvtRealfmtExact.nullary_constructor_val()
            }
            StringMaxSize => Val::Int(i32::MAX),
            TimeZeroTime => time::zero_time(),
            VariantNone => variant::none(),
            VariantUnit => variant::unit(),
            VectorMaxLen => Val::Int(Vector::max_len()),
            WeekdayFri => BuiltInFunction::WeekdayFri.nullary_constructor_val(),
            WeekdayMon => BuiltInFunction::WeekdayMon.nullary_constructor_val(),
            WeekdaySat => BuiltInFunction::WeekdaySat.nullary_constructor_val(),
            WeekdaySun => BuiltInFunction::WeekdaySun.nullary_constructor_val(),
            WeekdayThu => BuiltInFunction::WeekdayThu.nullary_constructor_val(),
            WeekdayTue => BuiltInFunction::WeekdayTue.nullary_constructor_val(),
            WeekdayWed => BuiltInFunction::WeekdayWed.nullary_constructor_val(),
            WordWordSize => Val::Int(word::WORD_SIZE),
            ZAttempt | ZCheck | ZRequire => Val::Unit,
        }
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::E0(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }
}

/// Function implementation that takes no arguments and an evaluation
/// environment.
#[derive(Copy, Clone, PartialEq, Debug, strum_macros::Display)]
#[allow(clippy::enum_variant_names)]
pub enum EagerF0 {
    // lint: sort until '#}'
    DateLocalOffset,
    SysClearEnv,
    SysColorSchemes,
    SysDeduceColorScheme,
    SysEnv,
    SysFile,
    SysPlan,
    SysShowAll,
    TimeNow,
}

/// Returns the width a plan's lines wrap at, which is the session's
/// `lineWidth`.
fn line_width(r: &EvalEnv) -> usize {
    r.shell.config.line_width.unwrap_or(79) as usize
}

impl EagerF0 {
    fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    fn apply(&self, r: &mut EvalEnv, _f: &mut Frame) -> Val {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::EagerF0::*;

        match &self {
            // lint: sort until '#}' where '##[A-Z]'
            DateLocalOffset => date::local_offset(r.session),
            SysClearEnv => {
                // Reset the session environment to the initial state.
                // Emit an effect to clear the environment.
                r.emit_effect(Effect::ClearEnv);
                Val::Unit
            }
            SysColorSchemes => {
                use crate::eval::color_scheme::{Category, builtins};
                // One record per built-in scheme, fields in alphabetical
                // (record) order: comment, constant, error, identifier,
                // keyword, name, numeric, string, symbol, typeVar.
                let vals: Vec<Val> = builtins()
                    .iter()
                    .map(|scheme| {
                        let s = |c: Category| {
                            Val::String((scheme.spec(c).to_string()).into())
                        };
                        Val::List(Rc::new(vec![
                            s(Category::Comment),
                            s(Category::Constant),
                            s(Category::Error),
                            s(Category::Identifier),
                            s(Category::Keyword),
                            Val::String((scheme.name.to_string()).into()),
                            s(Category::Numeric),
                            s(Category::String),
                            s(Category::Symbol),
                            s(Category::TypeVar),
                        ]))
                    })
                    .collect();
                Val::List(Rc::new(vals))
            }
            SysDeduceColorScheme => {
                Val::String((r.session.color_scheme().name.to_string()).into())
            }
            SysEnv => {
                // Return a list of (name, type) pairs for all variables in
                // the environment, including built-in structures.
                let mut pairs: Vec<(String, String)> = Vec::new();

                // Compile the `excludeStructures` regex; structures whose
                // name matches it (by default the synthetic `Test`
                // structure) are hidden from the environment. An empty
                // regex disables filtering.
                let exclude = r.session.excluded_structures.clone();

                // Add all built-in structures.
                for record in BuiltInRecord::iter() {
                    let name = record.name();
                    if exclude.as_ref().is_some_and(|re| re.is_match(name)) {
                        continue;
                    }
                    if let Some(ty) = record.get_type() {
                        pairs.push((
                            name.to_string(),
                            multi(name, &format!("{}", ty)),
                        ));
                    }
                }

                // Add the constructors, and the globals: a top-level
                // built-in such as `abs` or `op +`, and a structure member
                // under its global name -- `length` for `List.length`,
                // `op /` for `Real./`, `only` for `Bag.only` and
                // `List.only`. A name bound more than once is listed
                // once, with the type of the first in table order. A
                // user's binding then shadows a built-in of its name.
                let mut env: BTreeMap<String, String> =
                    pairs.into_iter().collect();
                for f in BuiltInFunction::iter() {
                    // A hidden structure's globals are hidden with it.
                    if let Some(p) = f.parent()
                        && exclude.as_ref().is_some_and(|re| re.is_match(p))
                    {
                        continue;
                    }
                    // An aggregate with a variant for each type of
                    // element is listed under its first variant.
                    if f.overload_rank() > 0
                        && f.overloaded_name().is_some_and(|n| {
                            library::aggregate_overloads().contains_key(n)
                        })
                    {
                        continue;
                    }
                    let names = if f.is_constructor() {
                        vec![f.name()]
                    } else {
                        f.global_names()
                    };
                    let t = f.get_type();
                    // A nullary constructor of a datatype, `NONE`, is
                    // bound to a value of the datatype, `'a option`,
                    // not to a scheme; `nil` is a value of a built-in
                    // type, and keeps its `forall`.
                    let t = match t.as_ref() {
                        Type::Forall(inner, _)
                            if f.is_nullary_constructor()
                                && f.datatype().is_some_and(|d| {
                                    library::BuiltInDatatype::from_name(d)
                                        .is_some()
                                }) =>
                        {
                            format!("{}", inner)
                        }
                        _ => format!("{}", t),
                    };
                    for name in names {
                        env.entry(name.to_string())
                            .or_insert_with(|| t.clone());
                    }
                }
                for (name, (ty, _is_con)) in &r.session.type_bindings {
                    env.insert(name.clone(), format!("{}", ty));
                }
                let pairs: Vec<(String, String)> = env.into_iter().collect();

                // Convert to Val::List of tuples (represented as lists).
                let vals: Vec<Val> = pairs
                    .into_iter()
                    .map(|(name, ty)| {
                        Val::List(Rc::new(vec![
                            Val::String((name).into()),
                            Val::String((ty).into()),
                        ]))
                    })
                    .collect();
                Val::List(Rc::new(vals))
            }
            // Returns the session's progressive root `File`, cached
            // so successive references share state and accumulated
            // expansion.
            SysFile => Val::File(r.session.file()),
            SysPlan => {
                let s = if let Some(c) = r.session.code.as_ref() {
                    if let Code::Fn(_, matches, _) = c.deref()
                        && matches.len() == 1
                    {
                        format!("{}", matches[0].1)
                    } else {
                        format!("{}", c)
                    }
                } else {
                    "".to_string()
                };
                Val::String((s).into())
            }
            SysShowAll => {
                // Return a list of (property_name, value) pairs.
                // A property of morel-rust's own is not listed, so that
                // the list is morel-java's.
                let props = Prop::all();
                let vals: Vec<Val> = props
                    .iter()
                    .filter(|prop| !prop.is_port_only())
                    .map(|prop| {
                        let name = prop.camel_name().to_string();
                        Val::List(Rc::new(vec![
                            Val::String((name).into()),
                            shown_val(r, *prop),
                        ]))
                    })
                    .collect();
                Val::List(Rc::new(vals))
            }
            TimeNow => time::now(r.session),
        }
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::EF0(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }
}

/// Function implementation that takes one argument and an evaluation
/// environment.
///
/// The environment is not required for evaluating arguments -- the arguments
/// are eagerly evaluated before the function is called -- but allows the
/// implementation to have side effects such as modifying the state of the
/// session.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, strum_macros::Display)]
pub enum EagerF1 {
    // lint: sort until '#}'
    BagHd,
    BagOnly,
    BagTl,
    BoolFromString,
    CharChr,
    CharPred,
    CharSucc,
    DatalogExecute,
    DatalogValidate,
    DateDate,
    DateFromTimeLocal,
    DecimalCeil,
    DecimalDecimal,
    DecimalFloor,
    DecimalFromReal,
    DecimalFromString,
    DecimalRound,
    DecimalTrunc,
    IntAbs,
    InteractUse,
    InteractUseSilently,
    ListHd,
    ListLast,
    ListOnly,
    ListTl,
    OptionValOf,
    RealCeil,
    RealCheckFloat,
    RealFloor,
    RealFromString,
    RealRound,
    RealSign,
    RealTrunc,
    RelationalAvg,
    RelationalAvgOpt,
    RelationalAvgSome,
    RelationalCountSome,
    RelationalMax,
    RelationalMaxOpt,
    RelationalMaxSome,
    RelationalMin,
    RelationalMinOpt,
    RelationalMinSome,
    RelationalOnly,
    RelationalStddevPop,
    RelationalStddevPopOpt,
    RelationalStddevPopSome,
    RelationalStddevSamp,
    RelationalStddevSampOpt,
    RelationalStddevSampSome,
    RelationalSum,
    RelationalSumDecimal,
    RelationalSumOpt,
    RelationalSumOptDecimal,
    RelationalSumOptInt,
    RelationalSumOptReal,
    RelationalSumSome,
    RelationalVarPop,
    RelationalVarPopOpt,
    RelationalVarPopSome,
    RelationalVarSamp,
    RelationalVarSampOpt,
    RelationalVarSampSome,
    StringFromString,
    SysParseTree,
    SysPlanEx,
    SysPlanOf,
    SysShow,
    SysUnset,
    TestTick,
    TestTicks,
    TestZeroTicks,
    TimeFromReal,
    VariantConstant,
    VariantConstruct,
    VariantParse,
}

// 'Interact' sorts after 'Int*' but before 'L*' as a name; here the
// enum has no Int* variants so the order is fine.

impl EagerF1 {
    fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::EF1(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }

    /// Returns true if this function may raise a built-in exception
    /// whose error message references a source span. Such functions
    /// need a `Span` attached to their `Code` node so the exception
    /// path can construct a `MorelError` without allocating on the
    /// happy path.
    fn is_throwing(&self) -> bool {
        LIBRARY.with(|lib| lib.eager_f1_throws.contains(self))
    }

    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    pub(crate) fn apply(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
        a0: Val,
        span: Option<&Span>,
    ) -> Result<Val, MorelError> {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::EagerF1::*;

        // A built-in applied as a value -- passed to `o`, say, rather than
        // called -- has no call site to carry a span, so what it raises is
        // blamed on the statement. Without this the built-ins that take a
        // span for their own errors panic on the way to succeeding.
        let statement = Span::new("stdIn");
        let span: &Span = span.unwrap_or(&statement);

        match &self {
            // lint: sort until '#}' where '##[A-Z]'
            BagHd => List::hd(a0.expect_list(), span),
            BagOnly | ListOnly | RelationalOnly => {
                Relational::only(a0.expect_list(), span)
            }
            BagTl => List::tl(a0.expect_list(), span),
            BoolFromString => string_cvt::scan_str(
                r,
                f,
                string_cvt::bool_scan,
                a0.expect_string(),
            ),
            CharChr => Char::chr(a0.expect_int(), span),
            CharPred => Char::pred(a0.expect_char(), span),
            CharSucc => Char::succ(a0.expect_char(), span),
            DatalogExecute => {
                let dir = r
                    .session
                    .config
                    .directory
                    .as_ref()
                    .map(|d| d.as_path().to_path_buf());
                Ok(datalog_execute(a0.expect_string(), dir.as_deref()))
            }
            DatalogValidate => {
                let dir = r
                    .session
                    .config
                    .directory
                    .as_ref()
                    .map(|d| d.as_path().to_path_buf());
                Ok(Val::String(
                    (datalog_validate(a0.expect_string(), dir.as_deref()))
                        .into(),
                ))
            }
            DateDate => date::make_date(a0.expect_list(), span, r.session),
            DateFromTimeLocal => {
                Ok(date::from_time_local(a0.expect_time(), r.session))
            }
            DecimalCeil => decimal_to_int(
                a0.expect_decimal(),
                decimal::RoundMode::Ceil,
                span,
            ),
            DecimalDecimal => match decimal::parse_exact(a0.expect_string()) {
                Some(d) => Ok(Val::Decimal(d)),
                None => {
                    Err(MorelError::Runtime(BuiltInExn::Domain, span.clone()))
                }
            },
            DecimalFloor => decimal_to_int(
                a0.expect_decimal(),
                decimal::RoundMode::Floor,
                span,
            ),
            DecimalFromReal => {
                let r = a0.expect_real();
                if r.is_nan() {
                    Err(MorelError::Runtime(BuiltInExn::Domain, span.clone()))
                } else if r.is_infinite() {
                    Err(MorelError::Runtime(BuiltInExn::Overflow, span.clone()))
                } else {
                    // The shortest decimal that converts back to `r`.
                    let text = format!("{:E}", r);
                    match decimal::parse_exact(&text) {
                        Some(d) => Ok(Val::Decimal(d)),
                        None => Err(MorelError::Runtime(
                            BuiltInExn::Overflow,
                            span.clone(),
                        )),
                    }
                }
            }
            DecimalFromString => {
                match decimal::parse_prefix(a0.expect_string()) {
                    None => Ok(Val::Unit),
                    Some(None) => Err(MorelError::Runtime(
                        BuiltInExn::Overflow,
                        span.clone(),
                    )),
                    Some(Some(d)) => Ok(Val::Some(Box::new(Val::Decimal(d)))),
                }
            }
            DecimalRound => decimal_to_int(
                a0.expect_decimal(),
                decimal::RoundMode::HalfEven,
                span,
            ),
            DecimalTrunc => decimal_to_int(
                a0.expect_decimal(),
                decimal::RoundMode::Trunc,
                span,
            ),
            IntAbs => {
                let i = a0.expect_int();
                if i == i32::MIN {
                    Err(MorelError::Runtime(BuiltInExn::Overflow, span.clone()))
                } else {
                    Ok(Val::Int(i.abs()))
                }
            }
            InteractUse => {
                let path = a0.expect_string();
                r.emit_effect(Effect::EmitLine(format!("[opening {}]", path)));
                r.emit_effect(Effect::UseFile(
                    path.to_string(),
                    false,
                    span.clone(),
                ));
                Ok(Val::Unit)
            }
            InteractUseSilently => {
                let path = a0.expect_string();
                r.emit_effect(Effect::EmitLine(format!("[opening {}]", path)));
                r.emit_effect(Effect::UseFile(
                    path.to_string(),
                    true,
                    span.clone(),
                ));
                Ok(Val::Unit)
            }
            ListHd => List::hd(a0.expect_list(), span),
            ListLast => List::last(a0.expect_list(), span),
            ListTl => List::tl(a0.expect_list(), span),
            OptionValOf => Opt::val_of(&a0, span),
            RealCeil => Real::ceil(a0.expect_real(), span),
            RealCheckFloat => Real::check_float(a0.expect_real(), span),
            RealFloor => Real::floor(a0.expect_real(), span),
            RealFromString => string_cvt::scan_str(
                r,
                f,
                string_cvt::real_scan,
                a0.expect_string(),
            ),
            RealRound => Real::round(a0.expect_real(), span),
            RealSign => Real::sign(a0.expect_real(), span),
            RealTrunc => Real::trunc(a0.expect_real(), span),
            RelationalAvg => Relational::statistic(
                Stat::Avg,
                Form::Plain,
                a0.expect_list(),
                span,
            ),
            RelationalAvgOpt => Relational::statistic(
                Stat::Avg,
                Form::Opt,
                a0.expect_list(),
                span,
            ),
            RelationalAvgSome => Relational::statistic(
                Stat::Avg,
                Form::Some,
                a0.expect_list(),
                span,
            ),
            RelationalCountSome => Ok(Relational::count_some(a0.expect_list())),
            RelationalMax => Relational::max(a0.expect_list(), span),
            RelationalMaxOpt => {
                Relational::extreme(true, Form::Opt, a0.expect_list(), span)
            }
            RelationalMaxSome => {
                Relational::extreme(true, Form::Some, a0.expect_list(), span)
            }
            RelationalMin => Relational::min(a0.expect_list(), span),
            RelationalMinOpt => {
                Relational::extreme(false, Form::Opt, a0.expect_list(), span)
            }
            RelationalMinSome => {
                Relational::extreme(false, Form::Some, a0.expect_list(), span)
            }
            RelationalStddevPop => Relational::statistic(
                Stat::StddevPop,
                Form::Plain,
                a0.expect_list(),
                span,
            ),
            RelationalStddevPopOpt => Relational::statistic(
                Stat::StddevPop,
                Form::Opt,
                a0.expect_list(),
                span,
            ),
            RelationalStddevPopSome => Relational::statistic(
                Stat::StddevPop,
                Form::Some,
                a0.expect_list(),
                span,
            ),
            RelationalStddevSamp => Relational::statistic(
                Stat::StddevSamp,
                Form::Plain,
                a0.expect_list(),
                span,
            ),
            RelationalStddevSampOpt => Relational::statistic(
                Stat::StddevSamp,
                Form::Opt,
                a0.expect_list(),
                span,
            ),
            RelationalStddevSampSome => Relational::statistic(
                Stat::StddevSamp,
                Form::Some,
                a0.expect_list(),
                span,
            ),
            RelationalSum => {
                // `sum` is `'a bag -> 'a` where `'a` is numeric; dispatch
                // on the element type, for the calls whose type the
                // resolver could not settle -- a `compute sum over`
                // reaches here rather than `sum$int` and its companions.
                // An empty bag sums to `0` (int).
                let items = a0.expect_list();
                match items.first() {
                    Some(Val::Decimal(_)) => decimal_sum_val(items, span),
                    Some(Val::Real(_)) => {
                        Ok(Val::Real(items.iter().map(Val::expect_real).sum()))
                    }
                    _ => Ok(Val::Int(items.iter().map(Val::expect_int).sum())),
                }
            }
            RelationalSumDecimal => decimal_sum_val(a0.expect_list(), span),
            RelationalSumOpt
            | RelationalSumOptDecimal
            | RelationalSumOptInt
            | RelationalSumOptReal => {
                Relational::sum_form(Form::Opt, a0.expect_list(), span)
            }
            RelationalSumSome => {
                Relational::sum_form(Form::Some, a0.expect_list(), span)
            }
            RelationalVarPop => Relational::statistic(
                Stat::VarPop,
                Form::Plain,
                a0.expect_list(),
                span,
            ),
            RelationalVarPopOpt => Relational::statistic(
                Stat::VarPop,
                Form::Opt,
                a0.expect_list(),
                span,
            ),
            RelationalVarPopSome => Relational::statistic(
                Stat::VarPop,
                Form::Some,
                a0.expect_list(),
                span,
            ),
            RelationalVarSamp => Relational::statistic(
                Stat::VarSamp,
                Form::Plain,
                a0.expect_list(),
                span,
            ),
            RelationalVarSampOpt => Relational::statistic(
                Stat::VarSamp,
                Form::Opt,
                a0.expect_list(),
                span,
            ),
            RelationalVarSampSome => Relational::statistic(
                Stat::VarSamp,
                Form::Some,
                a0.expect_list(),
                span,
            ),
            StringFromString => string_cvt::scan_str(
                r,
                f,
                string_cvt::string_scan,
                a0.expect_string(),
            ),
            SysParseTree => {
                // Parse the argument as a top-level Morel statement and
                // return an S-expression dump of the resulting AST. Empty
                // input round-trips to "()". A parse error raises `Fail`.
                let source = a0.expect_string();
                if source.trim().is_empty() {
                    Ok(Val::String(("()".to_string()).into()))
                } else {
                    match parse_statement(source) {
                        Ok(stmt) => {
                            Ok(Val::String((ast_dumper_dump(&stmt)).into()))
                        }
                        Err(_) => Err(MorelError::Runtime(
                            BuiltInExn::Fail,
                            span.clone(),
                        )),
                    }
                }
            }
            SysPlanEx => {
                // Re-plan the most recently executed expression at the
                // requested optimizer phase. As in morel-java, a phase
                // that is not an integer, such as "~1" or "core", returns
                // the declaration before any inlining; an integer, such
                // as "-1" or "3", the declaration after the inlining
                // passes up to that one, "-1" meaning all of them.
                // Intermediate-pass replanning is not yet supported, so
                // every integer yields the post-inline form.
                let phase = a0.expect_string();
                let target_pass = phase.parse::<i32>();
                let s = match target_pass {
                    Ok(_) => print_inlined(|| {
                        r.session
                            .post_inline_decl
                            .as_ref()
                            .map(|d| plan_decl(d, line_width(r)))
                            .unwrap_or_default()
                    }),
                    // A named phase, such as "core", or "~1", is the
                    // declaration the resolver made, printed as a plan is.
                    Err(_) => r
                        .session
                        .pre_inline_decl
                        .as_ref()
                        .map(|d| plan_decl(d, line_width(r)))
                        .unwrap_or_default(),
                };
                Ok(Val::String((s).into()))
            }
            SysPlanOf => {
                // `Sys.planOf e` is expanded by the resolver, where the
                // expression is still to hand. This runs only where it
                // is used as a value rather than applied -- passed to
                // `map`, say -- and by then the expression is gone.
                Ok(Val::String(
                    "Sys.planOf must be applied to an expression".into(),
                ))
            }
            SysShow => {
                // Return the property's value, as a string.
                let prop_name = a0.expect_string();
                let prop = lookup_prop("show", prop_name, span)?;
                Ok(shown_val(r, prop))
            }
            SysUnset => {
                let prop_name = a0.expect_string();
                lookup_prop("unset", prop_name, span)?;
                r.emit_effect(Effect::UnsetShellProp(prop_name.to_string()));
                Ok(Val::Unit)
            }
            TestTick | TestTicks => {
                // Each raises `Fail` until `Test.zeroTicks` has been
                // called, so that a test cannot count calls made before
                // it began.
                let Some(ticks) = r.session.ticks.get() else {
                    return Err(MorelError::Runtime2(
                        BuiltInExn::Fail,
                        Some("call Test.zeroTicks first".to_string()),
                        span.clone(),
                    ));
                };
                if matches!(self, TestTick) {
                    r.session.ticks.set(Some(ticks + 1));
                    Ok(a0.clone())
                } else {
                    Ok(Val::Int(ticks))
                }
            }
            TestZeroTicks => {
                r.session.ticks.set(Some(0));
                Ok(Val::Unit)
            }
            TimeFromReal => time::from_real(a0.expect_real(), span),
            VariantConstant => fail(variant::constant(a0), span),
            VariantConstruct => fail(variant::construct(a0), span),
            VariantParse => fail(variant::parse(a0), span),
        }
    }
}

/// Function implementation that takes one argument.
/// The argument is eagerly evaluated before the function is called.
#[derive(Copy, Clone, PartialEq, Debug, strum_macros::Display)]
pub enum Eager1 {
    // lint: sort until '#}'
    Bag,
    BagConcat,
    BagFromList,
    BagGetItem,
    BagLength,
    BagNull,
    BagToList,
    BoolNot,
    BoolToString,
    CharFromCString,
    CharFromInt,
    CharFromString,
    CharIsAlpha,
    CharIsAlphaNum,
    CharIsAscii,
    CharIsCntrl,
    CharIsDigit,
    CharIsGraph,
    CharIsHexDigit,
    CharIsLower,
    CharIsOctDigit,
    CharIsPrint,
    CharIsPunct,
    CharIsSpace,
    CharIsUpper,
    CharOrd,
    CharToCString,
    CharToLower,
    CharToString,
    CharToUpper,
    DatalogTranslate,
    DateDay,
    DateFromString,
    DateFromTimeUniv,
    DateHour,
    DateIsDst,
    DateMinute,
    DateMonthFn,
    DateSecond,
    DateToString,
    DateToTime,
    DateWeekDay,
    DateYear,
    DateYearDay,
    DecimalAbs,
    DecimalFromInt,
    DecimalNegate,
    DecimalRealCeil,
    DecimalRealFloor,
    DecimalRealRound,
    DecimalRealTrunc,
    DecimalSign,
    DecimalToReal,
    DecimalToString,
    DescendingDesc,
    EitherAsLeft,
    EitherAsRight,
    EitherInl,
    EitherInr,
    EitherIsLeft,
    EitherIsRight,
    EitherPartition,
    EitherProj,
    ExnFail,
    FnId,
    GeneralExnMessage,
    GeneralExnName,
    GeneralIgnore,
    IntFromInt,
    IntFromLarge,
    IntFromString,
    IntNegate,
    IntSign,
    IntToInt,
    IntToLarge,
    IntToString,
    LPUnzip,
    ListConcat,
    ListExcept,
    ListGetItem,
    ListIntersect,
    ListLength,
    ListNull,
    ListRev,
    MathAcos,
    MathAsin,
    MathAtan,
    MathCos,
    MathCosh,
    MathExp,
    MathLn,
    MathLog10,
    MathSin,
    MathSinh,
    MathSqrt,
    MathTan,
    MathTanh,
    OptionIsSome,
    OptionJoin,
    OptionSome,
    PpAlign,
    PpBraces,
    PpBrackets,
    PpCat,
    PpEncloseSep,
    PpFillCat,
    PpFillSep,
    PpGroup,
    PpHcat,
    PpHsep,
    PpParens,
    PpSep,
    PpText,
    PpVcat,
    PpVsep,
    RangeAtLeast,
    RangeAtMost,
    RangeClosed,
    RangeClosedOpen,
    RangeContinuousSet,
    RangeCsComplement,
    RangeCsOf,
    RangeCsRanges,
    RangeDiscreteSet,
    RangeDsComplement,
    RangeDsOf,
    RangeDsRanges,
    RangeFlatten,
    RangeGreaterThan,
    RangeLessThan,
    RangeOpen,
    RangeOpenClosed,
    RangePoint,
    RangeToBag,
    RangeToList,
    RealAbs,
    RealFromInt,
    RealIsFinite,
    RealIsNan,
    RealIsNormal,
    RealNegate,
    RealRealCeil,
    RealRealFloor,
    RealRealMod,
    RealRealRound,
    RealRealTrunc,
    RealSignBit,
    RealSplit,
    RealToManExp,
    RealToString,
    RelationalCount,
    RelationalEmpty,
    RelationalNonEmpty,
    RelationalSumInt,
    RelationalSumReal,
    StringConcat,
    StringCvtRealfmtFix,
    StringCvtRealfmtGen,
    StringCvtRealfmtSci,
    StringExplode,
    StringFromCString,
    StringImplode,
    StringSize,
    StringStr,
    StringToCString,
    StringToString,
    TestBagSum,
    TestFoo,
    TestHighlight,
    TestListSum,
    TestOverCountBag,
    TestOverCountList,
    TestOverSum,
    TimeFromMicroseconds,
    TimeFromMilliseconds,
    TimeFromNanoseconds,
    TimeFromSeconds,
    TimeFromString,
    TimeToMicroseconds,
    TimeToMilliseconds,
    TimeToNanoseconds,
    TimeToReal,
    TimeToSeconds,
    TimeToString,
    VariantBag,
    VariantBool,
    VariantChar,
    VariantInt,
    VariantList,
    VariantPrint,
    VariantReal,
    VariantRecord,
    VariantSome,
    VariantString,
    VariantVector,
    Vector,
    VectorConcat,
    VectorFromList,
    VectorLength,
    WordFromInt,
    WordFromString,
    WordIdentity,
    WordNotb,
    WordOpNegate,
    WordToInt,
    WordToString,
}

impl Eager1 {
    pub(crate) fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    pub(crate) fn apply(&self, a0: Val) -> Val {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::Eager1::*;

        match &self {
            // lint: sort until '#}' where '##[A-Z]'
            Bag => a0, // as BagFromList
            BagConcat => Val::List(Rc::new(List::concat(a0.expect_list()))),
            BagFromList => a0, // Already a Val::List
            BagGetItem => List::get_item(a0.expect_list()),
            BagLength => Val::Int(List::length(a0.expect_list())),
            BagNull => Val::Bool(List::null(a0.expect_list())),
            BagToList => a0, // Already a Val::List

            BoolNot => Val::Bool(Bool::not(a0.expect_bool())),
            BoolToString => {
                Val::String((Bool::to_string(a0.expect_bool())).into())
            }
            CharFromCString => Char::from_c_string(a0.expect_string()),
            CharFromInt => Char::from_int(a0.expect_int()),
            CharFromString => Char::from_string(a0.expect_string()),
            CharIsAlpha => Val::Bool(Char::is_alpha(a0.expect_char())),
            CharIsAlphaNum => Val::Bool(Char::is_alpha_num(a0.expect_char())),
            CharIsAscii => Val::Bool(Char::is_ascii(a0.expect_char())),
            CharIsCntrl => Val::Bool(Char::is_cntrl(a0.expect_char())),
            CharIsDigit => Val::Bool(Char::is_digit(a0.expect_char())),
            CharIsGraph => Val::Bool(Char::is_graph(a0.expect_char())),
            CharIsHexDigit => Val::Bool(Char::is_hex_digit(a0.expect_char())),
            CharIsLower => Val::Bool(Char::is_lower(a0.expect_char())),
            CharIsOctDigit => Val::Bool(Char::is_oct_digit(a0.expect_char())),
            CharIsPrint => Val::Bool(Char::is_print(a0.expect_char())),
            CharIsPunct => Val::Bool(Char::is_punct(a0.expect_char())),
            CharIsSpace => Val::Bool(Char::is_space(a0.expect_char())),
            CharIsUpper => Val::Bool(Char::is_upper(a0.expect_char())),
            CharOrd => Val::Int(Char::ord(a0.expect_char())),
            CharToCString => {
                Val::String((Char::to_c_string(a0.expect_char())).into())
            }
            CharToLower => Val::Char(Char::to_lower(a0.expect_char())),
            CharToString => {
                Val::String((Char::to_string(a0.expect_char())).into())
            }
            CharToUpper => Val::Char(Char::to_upper(a0.expect_char())),
            DatalogTranslate => match datalog_translate(a0.expect_string()) {
                Some(s) => Val::Some(Box::new(Val::String((s).into()))),
                None => Val::Unit,
            },
            DateDay => {
                let (n, o) = a0.expect_date();
                date::day(n, o)
            }
            DateFromString => date::from_string(a0.expect_string()),
            DateFromTimeUniv => date::from_time_univ(a0.expect_time()),
            DateHour => {
                let (n, o) = a0.expect_date();
                date::hour(n, o)
            }
            DateIsDst => {
                let (n, o) = a0.expect_date();
                date::is_dst(n, o)
            }
            DateMinute => {
                let (n, o) = a0.expect_date();
                date::minute(n, o)
            }
            DateMonthFn => {
                let (n, o) = a0.expect_date();
                date::month(n, o)
            }
            DateSecond => {
                let (n, o) = a0.expect_date();
                date::second(n, o)
            }
            DateToString => {
                let (n, o) = a0.expect_date();
                date::to_string(n, o)
            }
            DateToTime => {
                let (n, o) = a0.expect_date();
                date::to_time(n, o)
            }
            DateWeekDay => {
                let (n, o) = a0.expect_date();
                date::week_day(n, o)
            }
            DateYear => {
                let (n, o) = a0.expect_date();
                date::year(n, o)
            }
            DateYearDay => {
                let (n, o) = a0.expect_date();
                date::year_day(n, o)
            }
            DecimalAbs => Val::Decimal(a0.expect_decimal().abs()),
            DecimalFromInt => {
                Val::Decimal(decimal::Decimal::from_i32(a0.expect_int()))
            }
            DecimalNegate => Val::Decimal(a0.expect_decimal().negate()),
            DecimalRealCeil => Val::Decimal(
                a0.expect_decimal().round_to_int(decimal::RoundMode::Ceil),
            ),
            DecimalRealFloor => Val::Decimal(
                a0.expect_decimal().round_to_int(decimal::RoundMode::Floor),
            ),
            DecimalRealRound => Val::Decimal(
                a0.expect_decimal()
                    .round_to_int(decimal::RoundMode::HalfEven),
            ),
            DecimalRealTrunc => Val::Decimal(
                a0.expect_decimal().round_to_int(decimal::RoundMode::Trunc),
            ),
            DecimalSign => Val::Int(a0.expect_decimal().signum()),
            DecimalToReal => Val::Real(a0.expect_decimal().to_f32()),
            DecimalToString => {
                Val::String(a0.expect_decimal().to_string().into())
            }
            DescendingDesc => {
                BuiltInFunction::DescendingDesc.constructor_val(a0)
            }
            EitherAsLeft => Either::as_left(&a0),
            EitherAsRight => Either::as_right(&a0),
            EitherInl => Val::Inl(Box::new(a0)),
            EitherInr => Val::Inr(Box::new(a0)),
            EitherIsLeft => Val::Bool(Either::is_left(&a0)),
            EitherIsRight => Val::Bool(Either::is_right(&a0)),
            EitherPartition => Either::partition(a0.expect_list()),
            EitherProj => Either::proj(&a0),
            ExnFail => BuiltInFunction::ExnFail.constructor_val(a0),
            FnId => a0,
            GeneralExnMessage => {
                let (exn, payload) = exn_from_val(&a0);
                let message = if let Some(explain) = exn.explain() {
                    explain.to_string()
                } else if let Some(p) = payload {
                    format!("{}: {}", exn, p)
                } else {
                    exn.to_string()
                };
                Val::String((message).into())
            }
            GeneralExnName => {
                let (exn, _) = exn_from_val(&a0);
                Val::String((exn.to_string()).into())
            }
            GeneralIgnore => Val::Unit,
            IntFromInt => a0,
            IntFromLarge => a0,
            IntFromString => match Int::from_string(a0.expect_string()) {
                Some(n) => Val::Some(Box::new(Val::Int(n))),
                None => Val::Unit,
            },
            IntNegate => Val::Int(-a0.expect_int()),
            IntSign => Val::Int(Int::sign(a0.expect_int())),
            IntToInt => a0,
            IntToLarge => a0,
            IntToString => {
                Val::String((Int::_to_string(a0.expect_int())).into())
            }
            LPUnzip => ListPair::unzip(a0.expect_list()),
            ListConcat => Val::List(Rc::new(List::concat(a0.expect_list()))),
            ListExcept => Val::List(Rc::new(List::except(a0.expect_list()))),
            ListGetItem => List::get_item(a0.expect_list()),
            ListIntersect => {
                Val::List(Rc::new(List::intersect(a0.expect_list())))
            }
            ListLength => Val::Int(List::length(a0.expect_list())),
            ListNull => Val::Bool(List::null(a0.expect_list())),
            ListRev => Val::List(Rc::new(List::rev(a0.expect_list()))),
            MathAcos => Val::Real(Math::acos(a0.expect_real())),
            MathAsin => Val::Real(Math::asin(a0.expect_real())),
            MathAtan => Val::Real(Math::atan(a0.expect_real())),
            MathCos => Val::Real(Math::cos(a0.expect_real())),
            MathCosh => Val::Real(Math::cosh(a0.expect_real())),
            MathExp => Val::Real(Math::exp(a0.expect_real())),
            MathLn => Val::Real(Math::ln(a0.expect_real())),
            MathLog10 => Val::Real(Math::log10(a0.expect_real())),
            MathSin => Val::Real(Math::sin(a0.expect_real())),
            MathSinh => Val::Real(Math::sinh(a0.expect_real())),
            MathSqrt => Val::Real(Math::sqrt(a0.expect_real())),
            MathTan => Val::Real(Math::tan(a0.expect_real())),
            MathTanh => Val::Real(Math::tanh(a0.expect_real())),
            OptionIsSome => Val::Bool(Opt::is_some(&a0)),
            OptionJoin => Opt::join(&a0),
            OptionSome => Val::Some(Box::new(a0)),
            PpAlign => Val::Doc(Rc::new(lindig::align(a0.expect_doc()))),
            PpBraces => Val::Doc(Rc::new(lindig::braces(a0.expect_doc()))),
            PpBrackets => Val::Doc(Rc::new(lindig::brackets(a0.expect_doc()))),
            PpCat => Val::Doc(Rc::new(lindig::cat(a0.expect_doc_list()))),
            PpEncloseSep => {
                let args = a0.expect_list();
                Val::Doc(Rc::new(lindig::enclose_sep(
                    args[0].expect_doc(),
                    args[1].expect_doc(),
                    &args[2].expect_doc(),
                    args[3].expect_doc_list(),
                )))
            }
            PpFillCat => {
                Val::Doc(Rc::new(lindig::fill_cat(a0.expect_doc_list())))
            }
            PpFillSep => {
                Val::Doc(Rc::new(lindig::fill_sep(a0.expect_doc_list())))
            }
            PpGroup => Val::Doc(Rc::new(lindig::group(a0.expect_doc()))),
            PpHcat => Val::Doc(Rc::new(lindig::hcat(a0.expect_doc_list()))),
            PpHsep => Val::Doc(Rc::new(lindig::hsep(a0.expect_doc_list()))),
            PpParens => Val::Doc(Rc::new(lindig::parens(a0.expect_doc()))),
            PpSep => Val::Doc(Rc::new(lindig::sep(a0.expect_doc_list()))),
            PpText => Val::Doc(Rc::new(lindig::text(a0.expect_string()))),
            PpVcat => Val::Doc(Rc::new(lindig::vcat(a0.expect_doc_list()))),
            PpVsep => Val::Doc(Rc::new(lindig::vsep(a0.expect_doc_list()))),
            RangeAtLeast => BuiltInFunction::RangeAtLeast.constructor_val(a0),
            RangeAtMost => BuiltInFunction::RangeAtMost.constructor_val(a0),
            RangeClosed => BuiltInFunction::RangeClosed.constructor_val(a0),
            RangeClosedOpen => {
                BuiltInFunction::RangeClosedOpen.constructor_val(a0)
            }
            RangeContinuousSet => {
                BuiltInFunction::RangeContinuousSet.constructor_val(a0)
            }
            RangeCsComplement => {
                // Continuous complement: no Discrete needed, so the
                // Eager1 fallback handles every call directly.
                let inner = match a0 {
                    Val::Constructor(RANGE_CONTINUOUS_SET, inner) => {
                        inner.expect_list().to_vec()
                    }
                    other => panic!(
                        "Range.complement: expected continuous_set, got {:?}",
                        other
                    ),
                };
                let complemented = complement(&inner, None);
                BuiltInFunction::RangeContinuousSet
                    .constructor_val(Val::List(Rc::new(complemented)))
            }
            RangeCsOf => {
                // Fallback when the compiler did not intercept the
                // call (e.g. partial application). Uses
                // `NaturalComparator`, which is correct for primitive
                // element types but wrong for `descending` and other
                // non-natural orderings.
                let merged =
                    from_ranges(a0.expect_list(), &NaturalComparator, None);
                BuiltInFunction::RangeContinuousSet
                    .constructor_val(Val::List(Rc::new(merged)))
            }
            RangeCsRanges => {
                // `ranges : 'a continuous_set -> 'a range list`. The
                // wrapper stores a Val::List of ranges; just unwrap it.
                match a0 {
                    Val::Constructor(RANGE_CONTINUOUS_SET, inner) => *inner,
                    other => panic!(
                        "Range.ranges: expected continuous_set, got {:?}",
                        other
                    ),
                }
            }
            RangeDiscreteSet => {
                BuiltInFunction::RangeDiscreteSet.constructor_val(a0)
            }
            RangeDsComplement => {
                // Fallback for partial application. Direct calls go
                // through Code::RangeDsComplement which carries
                // a `Discrete`; without type information we cannot build
                // one here, so panic clearly.
                panic!(
                    "Range.complement on discrete_set: partial application is \
                     not supported; invoke with a concrete discrete_set \
                     argument"
                )
            }
            RangeDsOf => {
                // Fallback when the compiler did not intercept the
                // call. Without type information we cannot validate
                // discreteness or merge step-adjacent ranges; wrap the
                // input as-is. The compile intercept is the correct
                // path for all direct calls.
                BuiltInFunction::RangeDiscreteSet.constructor_val(a0)
            }
            RangeDsRanges => {
                // `ranges : 'a discrete_set -> 'a range list`. The
                // wrapper stores a Val::List of ranges; just unwrap it.
                match a0 {
                    Val::Constructor(RANGE_DISCRETE_SET, inner) => *inner,
                    other => panic!(
                        "Range.ranges: expected discrete_set, got {:?}",
                        other
                    ),
                }
            }
            RangeFlatten => {
                // Fallback for partial application. Without type info we
                // cannot build a `Discrete`; panic clearly. The compile
                // intercept covers every direct call.
                panic!(
                    "Range.flatten: partial application is not supported; \
                     invoke with a concrete range list argument"
                )
            }
            RangeGreaterThan => {
                BuiltInFunction::RangeGreaterThan.constructor_val(a0)
            }
            RangeLessThan => BuiltInFunction::RangeLessThan.constructor_val(a0),
            RangeOpen => BuiltInFunction::RangeOpen.constructor_val(a0),
            RangeOpenClosed => {
                BuiltInFunction::RangeOpenClosed.constructor_val(a0)
            }
            RangePoint => BuiltInFunction::RangePoint.constructor_val(a0),
            RangeToBag | RangeToList => {
                // Fallback for partial application. Without type info
                // we cannot build a `Discrete`; panic clearly. The
                // compile intercept covers every direct call.
                panic!(
                    "Range.toList/toBag: partial application is not supported; \
                     invoke with a concrete discrete_set argument"
                )
            }
            RealAbs => Val::Real(Real::abs(a0.expect_real())),
            RealFromInt => Val::Real(Real::from_int(a0.expect_int())),
            RealIsFinite => Val::Bool(Real::is_finite(a0.expect_real())),
            RealIsNan => Val::Bool(Real::is_nan(a0.expect_real())),
            RealIsNormal => Val::Bool(Real::is_normal(a0.expect_real())),
            RealNegate => Val::Real(-a0.expect_real()),
            RealRealCeil => Val::Real(Real::real_ceil(a0.expect_real())),
            RealRealFloor => Val::Real(Real::real_floor(a0.expect_real())),
            RealRealMod => Val::Real(Real::real_mod(a0.expect_real())),
            RealRealRound => Val::Real(Real::real_round(a0.expect_real())),
            RealRealTrunc => Val::Real(Real::real_trunc(a0.expect_real())),
            RealSignBit => Val::Bool(Real::sign_bit(a0.expect_real())),
            RealSplit => Real::split(a0.expect_real()),
            RealToManExp => Real::to_man_exp(a0.expect_real()),
            RealToString => {
                Val::String((Real::to_string(a0.expect_real())).into())
            }
            RelationalCount => Val::Int(a0.expect_list().len() as i32),
            RelationalEmpty => Val::Bool(a0.expect_list().is_empty()),
            RelationalNonEmpty => Val::Bool(!a0.expect_list().is_empty()),
            RelationalSumInt => {
                Val::Int(a0.expect_list().iter().map(Val::expect_int).sum())
            }
            RelationalSumReal => {
                Val::Real(a0.expect_list().iter().map(Val::expect_real).sum())
            }
            StringConcat => {
                let strings = a0.expect_list();
                Val::String((Str::concat(strings)).into())
            }
            StringCvtRealfmtFix => {
                BuiltInFunction::StringCvtRealfmtFix.constructor_val(a0)
            }
            StringCvtRealfmtGen => {
                BuiltInFunction::StringCvtRealfmtGen.constructor_val(a0)
            }
            StringCvtRealfmtSci => {
                BuiltInFunction::StringCvtRealfmtSci.constructor_val(a0)
            }
            StringExplode => {
                let s = a0.expect_string();
                Val::List(Rc::new(Str::explode(s)))
            }
            StringFromCString => Str::from_c_string(a0.expect_string()),
            StringImplode => {
                let chars = a0.expect_list();
                Val::String((Str::implode(chars)).into())
            }
            StringSize => Val::Int(a0.expect_string().len() as i32),
            StringStr => {
                let c = a0.expect_char();
                Val::String((c.to_string()).into())
            }
            StringToCString => {
                Val::String((Str::to_c_string(a0.expect_string())).into())
            }
            StringToString => {
                Val::String((Str::to_string_escaped(a0.expect_string())).into())
            }
            TestBagSum | TestListSum | TestOverSum => {
                // Sum the (numeric) collection, like `Relational.sum`.
                let items = a0.expect_list();
                if matches!(items.first(), Some(Val::Real(_))) {
                    Val::Real(items.iter().map(Val::expect_real).sum())
                } else {
                    Val::Int(items.iter().map(Val::expect_int).sum())
                }
            }
            TestFoo => Val::Int(a0.expect_int() + 1),
            TestHighlight => {
                Val::String(highlight_concise(a0.expect_string()).into())
            }
            TestOverCountBag => Val::Int(a0.expect_list().len() as i32),
            TestOverCountList => Val::Int(a0.expect_list().len() as i32 + 1000),
            TimeFromMicroseconds => time::from_microseconds(a0.expect_int()),
            TimeFromMilliseconds => time::from_milliseconds(a0.expect_int()),
            TimeFromNanoseconds => time::from_nanoseconds(a0.expect_int()),
            TimeFromSeconds => time::from_seconds(a0.expect_int()),
            TimeFromString => time::from_string(a0.expect_string()),
            TimeToMicroseconds => time::to_microseconds(a0.expect_time()),
            TimeToMilliseconds => time::to_milliseconds(a0.expect_time()),
            TimeToNanoseconds => time::to_nanoseconds(a0.expect_time()),
            TimeToReal => time::to_real(a0.expect_time()),
            TimeToSeconds => time::to_seconds(a0.expect_time()),
            TimeToString => time::to_string(a0.expect_time()),
            VariantBag => variant::bag(a0),
            VariantBool => Val::Variant(Box::new((
                Type::Primitive(PrimitiveType::Bool),
                a0,
            ))),
            VariantChar => Val::Variant(Box::new((
                Type::Primitive(PrimitiveType::Char),
                a0,
            ))),
            VariantInt => Val::Variant(Box::new((
                Type::Primitive(PrimitiveType::Int),
                a0,
            ))),
            VariantList => variant::list(a0),
            VariantPrint => variant::print(a0),
            VariantReal => Val::Variant(Box::new((
                Type::Primitive(PrimitiveType::Real),
                a0,
            ))),
            VariantRecord => variant::record(a0),
            VariantSome => variant::some(a0),
            VariantString => Val::Variant(Box::new((
                Type::Primitive(PrimitiveType::String),
                a0,
            ))),
            VariantVector => variant::vector(a0),
            Vector => a0, // as VectorFromList
            VectorConcat => {
                use crate::eval::vector::Vector as VectorOps;
                VectorOps::concat(a0.expect_list())
            }
            VectorFromList => a0, // Already a Val::List
            VectorLength => {
                use crate::eval::vector::Vector as VectorOps;
                Val::Int(VectorOps::length(a0.expect_list()))
            }
            // `Word.fromInt`/`fromLargeInt`: sign-extend the 32-bit int to
            // the 64-bit word.
            WordFromInt => Val::Word(a0.expect_int() as i64 as u64),
            WordFromString => match word::from_string(a0.expect_string()) {
                Some(w) => Val::Some(Box::new(Val::Word(w))),
                None => Val::Unit,
            },
            // `Word.toLarge`/`fromLarge`/... : identity on our single
            // 64-bit word type.
            WordIdentity => a0,
            WordNotb => Val::Word(!a0.expect_word()),
            WordOpNegate => Val::Word(a0.expect_word().wrapping_neg()),
            // `Word.toInt`/`toIntX`/`toLargeInt`/`toLargeIntX`: truncate to
            // the low 32 bits, as morel-java's `(int)(long) w`.
            WordToInt => Val::Int(a0.expect_word() as i32),
            WordToString => {
                Val::String((word::to_string(a0.expect_word())).into())
            }
        }
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::E1(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }
}

/// Function implementation that takes two arguments.
/// The arguments are eagerly evaluated before the function is called.
#[derive(Copy, Clone, PartialEq, Debug, strum_macros::Display)]
pub enum Eager2 {
    // lint: sort until '#}'
    BagAt,
    BoolAndAlso,
    BoolEq,
    BoolGt,
    BoolImplies,
    BoolLt,
    BoolNe,
    BoolOrElse,
    CharCompare,
    CharContains,
    CharEq,
    CharGe,
    CharGt,
    CharLe,
    CharLt,
    CharNe,
    CharNotContains,
    DateCompare,
    DateFmt,
    DecimalCompare,
    DecimalFmt,
    DecimalGe,
    DecimalGt,
    DecimalLe,
    DecimalLt,
    DecimalMax,
    DecimalMin,
    FnConst,
    FnEqual,
    FnNotEqual,
    GeneralBefore,
    IntCompare,
    IntEq,
    IntFmt,
    IntGe,
    IntGt,
    IntLe,
    IntLt,
    IntMax,
    IntMin,
    IntMinus,
    IntNe,
    IntPlus,
    IntQuot,
    IntRem,
    IntSameSign,
    IntTimes,
    LPZip,
    ListAt,
    ListCons,
    ListElem,
    ListNotElem,
    ListRevAppend,
    MathAtan2,
    MathPow,
    OptionGetOpt,
    PpBeside,
    PpHang,
    PpIndent,
    PpNest,
    PpPack,
    PpPunctuate,
    PpRender,
    RangeContains,
    RealCopySign,
    RealDivide,
    RealEq,
    RealFmt,
    RealFromManExp,
    RealGe,
    RealGt,
    RealLe,
    RealLt,
    RealMax,
    RealMin,
    RealMinus,
    RealNe,
    RealPlus,
    RealRem,
    RealSameSign,
    RealTimes,
    RealUnordered,
    RelationalCompare,
    StringCaret,
    StringCompare,
    StringEq,
    StringGe,
    StringGt,
    StringIsPrefix,
    StringIsSubstring,
    StringIsSuffix,
    StringLe,
    StringLt,
    StringNe,
    TimeAdd,
    TimeCompare,
    TimeGe,
    TimeGt,
    TimeLe,
    TimeLt,
    TimeSub,
    WordAndb,
    WordArithShiftRight,
    WordCompare,
    WordFmt,
    WordMax,
    WordMin,
    WordOpGe,
    WordOpGt,
    WordOpLe,
    WordOpLt,
    WordOpMinus,
    WordOpPlus,
    WordOpTimes,
    WordOrb,
    WordShiftLeft,
    WordShiftRight,
    WordXorb,
}

impl Eager2 {
    fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    pub(crate) fn apply(&self, a0: Val, a1: Val) -> Val {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::Eager2::*;

        match &self {
            // lint: sort until '#}' where '##[A-Z]'
            BagAt => Val::List(Rc::new(List::append(
                a0.expect_list(),
                a1.expect_list(),
            ))),
            BoolAndAlso => Val::Bool(a0.expect_bool() && a1.expect_bool()),
            BoolEq => Val::Bool(a0.expect_bool() == a1.expect_bool()),
            BoolGt => Val::Bool(a0.expect_bool() & !a1.expect_bool()),
            BoolImplies => {
                Val::Bool(Bool::implies(a0.expect_bool(), a1.expect_bool()))
            }
            BoolLt => Val::Bool(!a0.expect_bool() & a1.expect_bool()),
            BoolNe => Val::Bool(a0.expect_bool() != a1.expect_bool()),
            BoolOrElse => Val::Bool(a0.expect_bool() || a1.expect_bool()),
            CharCompare => {
                Val::Order(Char::compare(a0.expect_char(), a1.expect_char()))
            }
            CharContains => {
                Val::Bool(Char::contains(a0.expect_string(), a1.expect_char()))
            }
            CharEq => Val::Bool(a0.expect_char() == a1.expect_char()),
            CharGe => Val::Bool(a0.expect_char() >= a1.expect_char()),
            CharGt => Val::Bool(a0.expect_char() > a1.expect_char()),
            CharLe => Val::Bool(a0.expect_char() <= a1.expect_char()),
            CharLt => Val::Bool(a0.expect_char() < a1.expect_char()),
            CharNe => Val::Bool(a0.expect_char() != a1.expect_char()),
            CharNotContains => Val::Bool(Char::not_contains(
                a0.expect_string(),
                a1.expect_char(),
            )),
            DateCompare => {
                let (n0, _) = a0.expect_date();
                let (n1, _) = a1.expect_date();
                date::compare(n0, n1)
            }
            DateFmt => {
                let (n, o) = a1.expect_date();
                date::fmt(a0.expect_string(), n, o)
            }
            DecimalCompare => {
                Val::Order(Order(a0.expect_decimal().cmp(a1.expect_decimal())))
            }
            DecimalFmt => {
                let (kind, n) = real::parse_fmt_spec(&a0);
                Val::String(a1.expect_decimal().fmt_style(kind, n).into())
            }
            DecimalGe => Val::Bool(a0.expect_decimal() >= a1.expect_decimal()),
            DecimalGt => Val::Bool(a0.expect_decimal() > a1.expect_decimal()),
            DecimalLe => Val::Bool(a0.expect_decimal() <= a1.expect_decimal()),
            DecimalLt => Val::Bool(a0.expect_decimal() < a1.expect_decimal()),
            DecimalMax => Val::Decimal(
                a0.expect_decimal().max(a1.expect_decimal()).clone(),
            ),
            DecimalMin => Val::Decimal(
                a0.expect_decimal().min(a1.expect_decimal()).clone(),
            ),
            FnConst => a0,
            FnEqual => Val::Bool(a0 == a1),
            FnNotEqual => Val::Bool(a0 != a1),
            // `a before b` evaluates both, returns the first.
            GeneralBefore => a0,
            IntCompare => {
                Val::Order(Int::compare(a0.expect_int(), a1.expect_int()))
            }
            IntEq => Val::Bool(a0.expect_int() == a1.expect_int()),
            IntFmt => Val::String((Int::fmt(&a0, a1.expect_int())).into()),
            IntGe => Val::Bool(a0.expect_int() >= a1.expect_int()),
            IntGt => Val::Bool(a0.expect_int() > a1.expect_int()),
            IntLe => Val::Bool(a0.expect_int() <= a1.expect_int()),
            IntLt => Val::Bool(a0.expect_int() < a1.expect_int()),
            IntMax => Val::Int(a0.expect_int().max(a1.expect_int())),
            IntMin => Val::Int(a0.expect_int().min(a1.expect_int())),
            IntMinus => Val::Int(a0.expect_int() - a1.expect_int()),
            IntNe => Val::Bool(a0.expect_int() != a1.expect_int()),
            IntPlus => Val::Int(a0.expect_int() + a1.expect_int()),
            IntQuot => {
                let n1 = a0.expect_int();
                let n2 = a1.expect_int();
                Val::Int(n1 / n2) // Truncation towards zero
            }
            IntRem => {
                let n1 = a0.expect_int();
                let n2 = a1.expect_int();
                Val::Int(n1 - (n1 / n2) * n2) // Remainder after quot
            }
            IntSameSign => {
                let n1 = a0.expect_int();
                let n2 = a1.expect_int();
                Val::Bool((n1 >= 0 && n2 >= 0) || (n1 < 0 && n2 < 0))
            }
            IntTimes => Val::Int(a0.expect_int() * a1.expect_int()),
            LPZip => ListPair::zip(a0.expect_list(), a1.expect_list()),
            ListAt => Val::List(Rc::new(List::append(
                a0.expect_list(),
                a1.expect_list(),
            ))),
            ListCons => Val::List(Rc::new(List::cons(&a0, a1.expect_list()))),
            ListElem => Val::Bool(a1.expect_list().iter().any(|x| x == &a0)),
            ListNotElem => Val::Bool(a1.expect_list().iter().all(|x| x != &a0)),
            ListRevAppend => Val::List(Rc::new(List::rev_append(
                a0.expect_list(),
                a1.expect_list(),
            ))),
            MathAtan2 => {
                let y = a0.expect_real();
                let x = a1.expect_real();
                Val::Real(Math::atan2(y, x))
            }
            MathPow => {
                let x = a0.expect_real();
                let y = a1.expect_real();
                Val::Real(Math::pow(x, y))
            }
            OptionGetOpt => Opt::get_opt(&a0, &a1),
            PpBeside => Val::Doc(Rc::new(lindig::beside(
                a0.expect_doc(),
                a1.expect_doc(),
            ))),
            PpHang => Val::Doc(Rc::new(lindig::hang(
                a0.expect_int(),
                a1.expect_doc(),
            ))),
            PpIndent => Val::Doc(Rc::new(lindig::indent(
                a0.expect_int(),
                a1.expect_doc(),
            ))),
            PpNest => Val::Doc(Rc::new(lindig::nest(
                a0.expect_int(),
                a1.expect_doc(),
            ))),
            PpPack => Val::Doc(Rc::new(lindig::pack(
                &a0.expect_doc(),
                &a1.expect_doc_list(),
            ))),
            PpPunctuate => Val::List(
                lindig::punctuate(&a0.expect_doc(), a1.expect_doc_list())
                    .into_iter()
                    .map(|d| Val::Doc(Rc::new(d)))
                    .collect::<Vec<_>>()
                    .into(),
            ),
            PpRender => Val::String(
                (lindig::render(a0.expect_int(), a1.expect_doc())).into(),
            ),
            RangeContains => {
                Val::Bool(range_contains(&NaturalComparator, &a0, &a1))
            }
            RealCopySign => {
                Val::Real(Real::copy_sign(a0.expect_real(), a1.expect_real()))
            }
            RealDivide => Val::Real(a0.expect_real() / a1.expect_real()),
            RealEq => Val::Bool(real_eq(a0.expect_real(), a1.expect_real())),
            RealFmt => Val::String((Real::fmt(&a0, a1.expect_real())).into()),
            RealFromManExp => {
                // Type: {exp:int, man:real} -> real
                // Record fields are passed in order: a0 = exp, a1 = man
                Val::Real(Real::from_man_exp(a1.expect_real(), a0.expect_int()))
            }
            RealGe => Val::Bool(a0.expect_real() >= a1.expect_real()),
            RealGt => Val::Bool(a0.expect_real() > a1.expect_real()),
            RealLe => Val::Bool(a0.expect_real() <= a1.expect_real()),
            RealLt => Val::Bool(a0.expect_real() < a1.expect_real()),
            RealMax => Val::Real(Real::max(a0.expect_real(), a1.expect_real())),
            RealMin => Val::Real(Real::min(a0.expect_real(), a1.expect_real())),
            RealMinus => Val::Real(a0.expect_real() - a1.expect_real()),
            RealNe => Val::Bool(!real_eq(a0.expect_real(), a1.expect_real())),
            RealPlus => Val::Real(a0.expect_real() + a1.expect_real()),
            RealRem => Val::Real(Real::rem(a0.expect_real(), a1.expect_real())),
            RealSameSign => {
                Val::Bool(Real::same_sign(a0.expect_real(), a1.expect_real()))
            }
            RealTimes => Val::Real(a0.expect_real() * a1.expect_real()),
            RealUnordered => {
                Val::Bool(Real::unordered(a0.expect_real(), a1.expect_real()))
            }
            RelationalCompare => Relational::compare(&a0, &a1),
            StringCaret => Val::String(Rc::from(format!(
                "{}{}",
                a0.expect_string(),
                a1.expect_string()
            ))),
            StringCompare => {
                Val::Order(Str::compare(a0.expect_string(), a1.expect_string()))
            }
            StringEq => Val::Bool(a0.expect_string() == a1.expect_string()),
            StringGe => Val::Bool(a0.expect_string() >= a1.expect_string()),
            StringGt => Val::Bool(a0.expect_string() > a1.expect_string()),
            StringIsPrefix => Val::Bool(Str::is_prefix(
                a0.expect_string(),
                a1.expect_string(),
            )),
            StringIsSubstring => Val::Bool(Str::is_substring(
                a0.expect_string(),
                a1.expect_string(),
            )),
            StringIsSuffix => Val::Bool(Str::is_suffix(
                a0.expect_string(),
                a1.expect_string(),
            )),
            StringLe => Val::Bool(a0.expect_string() <= a1.expect_string()),
            StringLt => Val::Bool(a0.expect_string() < a1.expect_string()),
            StringNe => Val::Bool(a0.expect_string() != a1.expect_string()),
            TimeAdd => {
                Val::Time(a0.expect_time().wrapping_add(a1.expect_time()))
            }
            TimeCompare => {
                use crate::eval::order::Order;
                Val::Order(Order(a0.expect_time().cmp(&a1.expect_time())))
            }
            TimeGe => Val::Bool(a0.expect_time() >= a1.expect_time()),
            TimeGt => Val::Bool(a0.expect_time() > a1.expect_time()),
            TimeLe => Val::Bool(a0.expect_time() <= a1.expect_time()),
            TimeLt => Val::Bool(a0.expect_time() < a1.expect_time()),
            TimeSub => {
                Val::Time(a0.expect_time().wrapping_sub(a1.expect_time()))
            }
            WordAndb => Val::Word(a0.expect_word() & a1.expect_word()),
            WordArithShiftRight => Val::Word(word::arith_shift_right(
                a0.expect_word(),
                a1.expect_word(),
            )),
            WordCompare => {
                Val::Order(Order(a0.expect_word().cmp(&a1.expect_word())))
            }
            WordFmt => Val::String((word::fmt(&a0, a1.expect_word())).into()),
            WordMax => Val::Word(a0.expect_word().max(a1.expect_word())),
            WordMin => Val::Word(a0.expect_word().min(a1.expect_word())),
            WordOpGe => Val::Bool(a0.expect_word() >= a1.expect_word()),
            WordOpGt => Val::Bool(a0.expect_word() > a1.expect_word()),
            WordOpLe => Val::Bool(a0.expect_word() <= a1.expect_word()),
            WordOpLt => Val::Bool(a0.expect_word() < a1.expect_word()),
            WordOpMinus => {
                Val::Word(a0.expect_word().wrapping_sub(a1.expect_word()))
            }
            WordOpPlus => {
                Val::Word(a0.expect_word().wrapping_add(a1.expect_word()))
            }
            WordOpTimes => {
                Val::Word(a0.expect_word().wrapping_mul(a1.expect_word()))
            }
            WordOrb => Val::Word(a0.expect_word() | a1.expect_word()),
            WordShiftLeft => {
                Val::Word(word::shift_left(a0.expect_word(), a1.expect_word()))
            }
            WordShiftRight => {
                Val::Word(word::shift_right(a0.expect_word(), a1.expect_word()))
            }
            WordXorb => Val::Word(a0.expect_word() ^ a1.expect_word()),
        }
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::E2(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }
}

/// Function implementation that takes two arguments and an evaluation
/// environment.
///
/// The environment is not required for evaluating arguments -- the arguments
/// are eagerly evaluated before the function is called -- but allows the
/// implementation to have side effects such as modifying the state of the
/// session.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, strum_macros::Display)]
pub enum EagerF2 {
    // lint: sort until '#}'
    BagAll,
    BagApp,
    BagDrop,
    BagExists,
    BagFilter,
    BagFind,
    BagMap,
    BagMapPartial,
    BagNth,
    BagPartition,
    BagTabulate,
    BagTake,
    BoolScan,
    CharScan,
    DateScan,
    DecimalDivide,
    DecimalMinus,
    DecimalPlus,
    DecimalRem,
    DecimalTimes,
    EitherApp,
    EitherAppLeft,
    EitherAppRight,
    EitherMap,
    EitherMapLeft,
    EitherMapRight,
    FnApply,
    FnFlip,
    FnO,
    FnUncurry,
    IntDiv,
    IntMod,
    LPAll,
    LPAllEq,
    LPApp,
    LPAppEq,
    LPExists,
    LPMap,
    LPMapEq,
    LPZipEq,
    ListAll,
    ListApp,
    ListCollate,
    ListDrop,
    ListExists,
    ListFilter,
    ListFind,
    ListMap,
    ListMapPartial,
    ListMapi,
    ListNth,
    ListPartition,
    ListTabulate,
    ListTake,
    OptionApp,
    OptionCompose,
    OptionComposePartial,
    OptionFilter,
    OptionMap,
    OptionMapPartial,
    RealCompare,
    RealScan,
    RelationalIterate,
    RelationalMaxBy,
    RelationalMinBy,
    StringCollate,
    StringConcatWith,
    StringCvtScanString,
    StringCvtSkipWs,
    StringFields,
    StringMap,
    StringScan,
    StringSub,
    StringTokens,
    StringTranslate,
    SysSet,
    TimeFmt,
    TimeScan,
    VectorAll,
    VectorApp,
    VectorAppi,
    VectorCollate,
    VectorExists,
    VectorFind,
    VectorFindi,
    VectorMap,
    VectorMapi,
    VectorSub,
    VectorTabulate,
    WordDiv,
    WordMod,
}

impl EagerF2 {
    fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::EF2(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }

    /// See [`EagerF1::is_throwing`].
    pub(crate) fn is_throwing(&self) -> bool {
        LIBRARY.with(|lib| lib.eager_f2_throws.contains(self))
    }

    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    pub(crate) fn apply(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
        a0: Val,
        a1: Val,
        span: Option<&Span>,
    ) -> Result<Val, MorelError> {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::EagerF2::*;

        match &self {
            // lint: sort until '#}' where '##[A-Z]'
            // Bag functions use List implementations
            BagAll => Ok(Val::Bool(List::all(r, f, &a0, a1.expect_list())?)),
            BagApp => {
                List::app(r, f, &a0, a1.expect_list())?;
                Ok(Val::Unit)
            }
            BagDrop => {
                List::drop(a0.expect_list(), a1.expect_int(), span.unwrap())
            }
            BagExists => {
                Ok(Val::Bool(List::exists(r, f, &a0, a1.expect_list())?))
            }
            BagFilter => List::filter(r, f, &a0, a1.expect_list()),
            BagFind => List::find(r, f, &a0, a1.expect_list()),
            BagMap => List::map(r, f, &a0, a1.expect_list()),
            BagMapPartial => List::map_partial(r, f, &a0, a1.expect_list()),
            BagNth => {
                List::nth(a0.expect_list(), a1.expect_int(), span.unwrap())
            }
            BagPartition => List::partition(r, f, &a0, a1.expect_list()),
            BagTabulate => {
                List::tabulate(r, f, a0.expect_int(), &a1, span.unwrap())
            }
            BagTake => {
                List::take(a0.expect_list(), a1.expect_int(), span.unwrap())
            }
            BoolScan => string_cvt::bool_scan(r, f, &a0, &a1),
            CharScan => string_cvt::char_scan(r, f, &a0, &a1),
            DateScan => string_cvt::date_scan(r, f, &a0, &a1),
            DecimalDivide => decimal_div(
                a0.expect_decimal(),
                a1.expect_decimal(),
                false,
                span.unwrap(),
            ),
            DecimalMinus => decimal_result(
                decimal::sub(a0.expect_decimal(), a1.expect_decimal()),
                span.unwrap(),
            ),
            DecimalPlus => decimal_result(
                decimal::add(a0.expect_decimal(), a1.expect_decimal()),
                span.unwrap(),
            ),
            DecimalRem => decimal_div(
                a0.expect_decimal(),
                a1.expect_decimal(),
                true,
                span.unwrap(),
            ),
            DecimalTimes => decimal_result(
                decimal::mul(a0.expect_decimal(), a1.expect_decimal()),
                span.unwrap(),
            ),
            EitherApp => {
                let tuple = a0.expect_list();
                Either::app(r, f, &tuple[0], &tuple[1], &a1)?;
                Ok(Val::Unit)
            }
            EitherAppLeft => {
                Either::app_left(r, f, &a0, &a1)?;
                Ok(Val::Unit)
            }
            EitherAppRight => {
                Either::app_right(r, f, &a0, &a1)?;
                Ok(Val::Unit)
            }
            EitherMap => {
                let tuple = a0.expect_list();
                Either::map(r, f, &tuple[0], &tuple[1], &a1)
            }
            EitherMapLeft => Either::map_left(r, f, &a0, &a1),
            EitherMapRight => Either::map_right(r, f, &a0, &a1),
            // Fn.apply (f, x) — tupled call: a0 = f, a1 = x.
            FnApply => a0.apply_f1(r, f, &a1),
            // Fn.flip f (b, a) — curried 2-arg: a0 = f, a1 = (b, a).
            // Result is f (a, b).
            FnFlip => {
                let tuple = a1.expect_list();
                let swapped = Val::List(Rc::new(vec![
                    tuple[1].clone(),
                    tuple[0].clone(),
                ]));
                a0.apply_f1(r, f, &swapped)
            }
            // Fn.o (f, g) x — curried 2-arg: a0 = (f, g), a1 = x.
            // Result is f (g x).
            FnO => {
                let pair = a0.expect_list();
                let inner = pair[1].apply_f1(r, f, &a1)?;
                pair[0].apply_f1(r, f, &inner)
            }
            // Fn.uncurry f (x, y) — curried 2-arg: a0 = f, a1 = (x, y).
            // Result is f x y.
            FnUncurry => {
                let tuple = a1.expect_list();
                let g = a0.apply_f1(r, f, &tuple[0])?;
                g.apply_f1(r, f, &tuple[1])
            }
            IntDiv => Int::div_checked(
                a0.expect_int(),
                a1.expect_int(),
                span.unwrap(),
            ),
            IntMod => Int::mod_checked(
                a0.expect_int(),
                a1.expect_int(),
                span.unwrap(),
            ),
            LPAll => {
                let tuple = a1.expect_list();
                let result = ListPair::all(
                    r,
                    f,
                    &a0,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                )?;
                Ok(Val::Bool(result))
            }
            LPAllEq => {
                let tuple = a1.expect_list();
                let l1 = tuple[0].expect_list();
                let l2 = tuple[1].expect_list();
                let result = ListPair::all_eq(r, f, &a0, l1, l2)?;
                Ok(Val::Bool(result))
            }
            LPApp => {
                let tuple = a1.expect_list();
                ListPair::app(
                    r,
                    f,
                    &a0,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                )?;
                Ok(Val::Unit)
            }
            LPAppEq => {
                let tuple = a1.expect_list();
                ListPair::app_eq(
                    r,
                    f,
                    &a0,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                    span.unwrap(),
                )?;
                Ok(Val::Unit)
            }
            LPExists => {
                let tuple = a1.expect_list();
                let result = ListPair::exists(
                    r,
                    f,
                    &a0,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                )?;
                Ok(Val::Bool(result))
            }
            LPMap => {
                let tuple = a1.expect_list();
                ListPair::map(
                    r,
                    f,
                    &a0,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                )
            }
            LPMapEq => {
                let tuple = a1.expect_list();
                ListPair::map_eq(
                    r,
                    f,
                    &a0,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                    span.unwrap(),
                )
            }
            LPZipEq => ListPair::zip_eq(
                a0.expect_list(),
                a1.expect_list(),
                span.unwrap(),
            ),
            ListAll => Ok(Val::Bool(List::all(r, f, &a0, a1.expect_list())?)),
            ListApp => {
                List::app(r, f, &a0, a1.expect_list())?;
                Ok(Val::Unit)
            }
            ListCollate => {
                let tuple = a1.expect_list();
                let list1 = tuple[0].expect_list();
                let list2 = tuple[1].expect_list();
                Ok(Val::Order(List::collate(r, f, &a0, list1, list2)?))
            }
            ListDrop => {
                List::drop(a0.expect_list(), a1.expect_int(), span.unwrap())
            }
            ListExists => {
                Ok(Val::Bool(List::exists(r, f, &a0, a1.expect_list())?))
            }
            ListFilter => List::filter(r, f, &a0, a1.expect_list()),
            ListFind => List::find(r, f, &a0, a1.expect_list()),
            ListMap => List::map(r, f, &a0, a1.expect_list()),
            ListMapPartial => List::map_partial(r, f, &a0, a1.expect_list()),
            ListMapi => List::mapi(r, f, &a0, a1.expect_list()),
            ListNth => {
                List::nth(a0.expect_list(), a1.expect_int(), span.unwrap())
            }
            ListPartition => List::partition(r, f, &a0, a1.expect_list()),
            ListTabulate => {
                List::tabulate(r, f, a0.expect_int(), &a1, span.unwrap())
            }
            ListTake => {
                List::take(a0.expect_list(), a1.expect_int(), span.unwrap())
            }
            OptionApp => Opt::app(r, f, &a0, &a1),
            OptionCompose => {
                let tuple = a0.expect_list();
                Opt::compose(r, f, &tuple[0], &tuple[1], &a1)
            }
            OptionComposePartial => {
                let tuple = a0.expect_list();
                Opt::compose_partial(r, f, &tuple[0], &tuple[1], &a1)
            }
            OptionFilter => Opt::filter(r, f, &a0, &a1),
            OptionMap => Opt::map(r, f, &a0, &a1),
            OptionMapPartial => Opt::map_partial(r, f, &a0, &a1),
            RealCompare => {
                Real::compare(a0.expect_real(), a1.expect_real(), span.unwrap())
            }
            // Relational.iterate initial update
            //
            // Computes a fixed point. Calls `update (allList, newList)` on
            // each iteration. Subtracts already-seen elements (semi-naive
            // evaluation) so cyclic graphs terminate. Stops when no
            // genuinely new elements appear.
            RealScan => string_cvt::real_scan(r, f, &a0, &a1),
            RelationalIterate => {
                let mut list: Vec<Val> = a0.expect_list().to_vec();
                let mut new_list: Vec<Val> = list.clone();
                loop {
                    let pair = Val::List(Rc::new(vec![
                        Val::List(Rc::new(list.clone())),
                        Val::List(Rc::new(new_list.clone())),
                    ]));
                    let next = a1.apply_f1(r, f, &pair)?;
                    let next_vec = next.expect_list().to_vec();
                    let mut genuinely_new: Vec<Val> = Vec::new();
                    for v in next_vec {
                        if !list.contains(&v) && !genuinely_new.contains(&v) {
                            genuinely_new.push(v);
                        }
                    }
                    if genuinely_new.is_empty() {
                        return Ok(Val::List(Rc::new(list)));
                    }
                    list.extend(genuinely_new.iter().cloned());
                    new_list = genuinely_new;
                }
            }
            RelationalMaxBy => Relational::extreme_by(
                r,
                f,
                &a0,
                a1.expect_list(),
                true,
                span.unwrap(),
            ),
            RelationalMinBy => Relational::extreme_by(
                r,
                f,
                &a0,
                a1.expect_list(),
                false,
                span.unwrap(),
            ),
            StringCollate => {
                let tuple = a1.expect_list();
                if tuple.len() != 2 {
                    panic!("Expected tuple of 2 strings");
                }
                let s1 = tuple[0].expect_string();
                let s2 = tuple[1].expect_string();
                Ok(Val::Order(Str::collate(r, f, &a0, s1, s2)?))
            }
            StringConcatWith => {
                let sep = a0.expect_string();
                let strings = a1.expect_list();
                Ok(Val::String((Str::concat_with(sep, strings)).into()))
            }
            StringCvtScanString => {
                string_cvt::scan_string(r, f, &a0, a1.expect_string())
            }
            StringCvtSkipWs => string_cvt::skip_ws(r, f, &a0, &a1),
            StringFields => {
                let s = a1.expect_string();
                Str::fields(r, f, &a0, s)
            }
            StringMap => {
                let s = a1.expect_string();
                Str::map(r, f, &a0, s)
            }
            StringScan => string_cvt::string_scan(r, f, &a0, &a1),
            StringSub => {
                Str::sub(a0.expect_string(), a1.expect_int(), span.unwrap())
            }
            StringTokens => {
                let s = a1.expect_string();
                Str::tokens(r, f, &a0, s)
            }
            StringTranslate => {
                let s = a1.expect_string();
                Str::translate(r, f, &a0, s)
            }
            SysSet => {
                let prop_name = a0.expect_string();
                let span = span.unwrap();
                lookup_prop("set", prop_name, span)?;
                r.emit_effect(Effect::SetShellProp(
                    prop_name.to_string(),
                    a1,
                    span.clone(),
                ));
                Ok(Val::Unit)
            }
            TimeFmt => {
                time::fmt(a0.expect_int(), a1.expect_time(), span.unwrap())
            }
            TimeScan => string_cvt::time_scan(r, f, &a0, &a1, span.unwrap()),
            VectorAll => Ok(Val::Bool(List::all(r, f, &a0, a1.expect_list())?)),
            VectorApp => {
                Vector::app(r, f, &a0, a1.expect_list())?;
                Ok(Val::Unit)
            }
            VectorAppi => {
                Vector::appi(r, f, &a0, a1.expect_list())?;
                Ok(Val::Unit)
            }
            VectorCollate => {
                let tuple = a1.expect_list();
                let vec1 = tuple[0].expect_list();
                let vec2 = tuple[1].expect_list();
                Ok(Val::Order(List::collate(r, f, &a0, vec1, vec2)?))
            }
            VectorExists => {
                Ok(Val::Bool(List::exists(r, f, &a0, a1.expect_list())?))
            }
            VectorFind => List::find(r, f, &a0, a1.expect_list()),
            VectorFindi => Vector::findi(r, f, &a0, a1.expect_list()),
            VectorMap => List::map(r, f, &a0, a1.expect_list()),
            VectorMapi => Vector::mapi(r, f, &a0, a1.expect_list()),
            VectorSub => {
                Vector::sub(a0.expect_list(), a1.expect_int(), span.unwrap())
            }
            VectorTabulate => {
                List::tabulate(r, f, a0.expect_int(), &a1, span.unwrap())
            }
            WordDiv => {
                word::div(a0.expect_word(), a1.expect_word(), span.unwrap())
            }
            WordMod => {
                word::r#mod(a0.expect_word(), a1.expect_word(), span.unwrap())
            }
        }
    }
}

/// Function implementation that takes three arguments (one function, two
/// values). The arguments are eagerly evaluated before the function is called
/// -- but allows the implementation to have side effects such as modifying the
/// state of the session.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, strum_macros::Display)]
pub enum EagerF3 {
    // lint: sort until '#}'
    BagFold,
    EitherFold,
    FnCurry,
    FnRepeat,
    IntScan,
    LPFoldl,
    LPFoldlEq,
    LPFoldr,
    LPFoldrEq,
    ListFoldl,
    ListFoldr,
    StringCvtDropl,
    StringCvtSplitl,
    StringCvtTakel,
    StringExtract,
    StringSubstring,
    VectorFoldl,
    VectorFoldli,
    VectorFoldr,
    VectorFoldri,
    VectorUpdate,
    WordScan,
}

impl EagerF3 {
    fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::EF3(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }

    /// See [`EagerF1::is_throwing`].
    fn is_throwing(&self) -> bool {
        #[allow(clippy::enum_glob_use)]
        use EagerF3::*;
        matches!(
            self,
            LPFoldlEq
                | LPFoldrEq
                | StringExtract
                | StringSubstring
                | VectorUpdate
        )
    }

    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    fn apply(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
        a0: Val,
        a1: Val,
        a2: Val,
        span: Option<&Span>,
    ) -> Result<Val, MorelError> {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::EagerF3::*;

        match &self {
            BagFold => List::foldl(r, f, &a0, &a1, a2.expect_list()),
            IntScan => string_cvt::int_scan(r, f, &a0, &a1, &a2),
            WordScan => string_cvt::word_scan(r, f, &a0, &a1, &a2),
            StringCvtDropl => Ok(string_cvt::splitl(r, f, &a0, &a1, &a2)?.1),
            StringCvtSplitl => {
                let (prefix, rest) = string_cvt::splitl(r, f, &a0, &a1, &a2)?;
                Ok(Val::List(Rc::new(vec![Val::String(prefix.into()), rest])))
            }
            StringCvtTakel => Ok(Val::String(
                string_cvt::splitl(r, f, &a0, &a1, &a2)?.0.into(),
            )),
            EitherFold => {
                let tuple = a0.expect_list();
                Either::fold(r, f, &tuple[0], &tuple[1], &a1, &a2)
            }
            // Fn.curry f x y: a0 = f, a1 = x, a2 = y. Result is f (x, y).
            FnCurry => {
                let tuple = Val::List(Rc::new(vec![a1, a2]));
                a0.apply_f1(r, f, &tuple)
            }
            // Fn.repeat n f x: a0 = n, a1 = f, a2 = x. Apply f to x n times.
            // Domain exception if n < 0.
            FnRepeat => {
                let n = a0.expect_int();
                if n < 0 {
                    return Err(MorelError::Runtime(
                        BuiltInExn::Domain,
                        Span::new("stdIn"),
                    ));
                }
                let mut acc = a2;
                for _ in 0..n {
                    acc = a1.apply_f1(r, f, &acc)?;
                }
                Ok(acc)
            }
            ListFoldl => List::foldl(r, f, &a0, &a1, a2.expect_list()),
            ListFoldr => List::foldr(r, f, &a0, &a1, a2.expect_list()),
            LPFoldl => {
                let tuple = a2.expect_list();
                ListPair::foldl(
                    r,
                    f,
                    &a0,
                    &a1,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                )
            }
            LPFoldlEq => {
                let tuple = a2.expect_list();
                ListPair::foldl_eq(
                    r,
                    f,
                    &a0,
                    &a1,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                    span.unwrap(),
                )
            }
            LPFoldr => {
                let tuple = a2.expect_list();
                ListPair::foldr(
                    r,
                    f,
                    &a0,
                    &a1,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                )
            }
            LPFoldrEq => {
                let tuple = a2.expect_list();
                ListPair::foldr_eq(
                    r,
                    f,
                    &a0,
                    &a1,
                    tuple[0].expect_list(),
                    tuple[1].expect_list(),
                    span.unwrap(),
                )
            }
            StringExtract => {
                let s = a0.expect_string();
                let i = a1.expect_int();
                let j = match a2 {
                    Val::Unit => None,
                    Val::Some(v) => Some(v.expect_int()),
                    _ => panic!("Expected int option"),
                };
                Str::extract(s, i, j, span.unwrap())
            }
            StringSubstring => Str::substring(
                a0.expect_string(),
                a1.expect_int(),
                a2.expect_int(),
                span.unwrap(),
            ),
            VectorFoldl => List::foldl(r, f, &a0, &a1, a2.expect_list()),
            VectorFoldli => Vector::foldli(r, f, &a0, &a1, a2.expect_list()),
            VectorFoldr => List::foldr(r, f, &a0, &a1, a2.expect_list()),
            VectorFoldri => Vector::foldri(r, f, &a0, &a1, a2.expect_list()),
            VectorUpdate => Vector::update(
                a0.expect_list(),
                a1.expect_int(),
                a2,
                span.unwrap(),
            ),
        }
    }
}

/// Function implementation that takes four arguments, the fourth being a span.
/// The arguments are eagerly evaluated before the function is called.
#[derive(Copy, Clone, PartialEq, Debug, strum_macros::Display)]
pub enum EagerF4 {
    // lint: sort until '#}'
}

impl EagerF4 {
    fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::EF4(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }

    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    fn apply(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
        a0: Val,
        a1: Val,
        a2: Val,
        a3: Val,
        span: Option<&Span>,
    ) -> Result<Val, MorelError> {
        let _ = (r, f, a0, a1, a2, a3, span);
        match *self {}
    }
}

/// Function implementation that takes three arguments.
/// The arguments are eagerly evaluated before the function is called.
#[derive(Copy, Clone, PartialEq, Debug, strum_macros::Display)]
pub enum Eager3 {
    // lint: sort until '#}'
    StringCvtPadLeft,
    StringCvtPadRight,
}

impl Eager3 {
    fn plan(&self) -> String {
        plan_label(&self.to_string())
    }

    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    fn apply(&self, a0: Val, a1: Val, a2: Val) -> Val {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::Eager3::*;

        match self {
            // lint: sort until '#}' where '##[A-Z]'
            StringCvtPadLeft => Val::String(
                (Str::pad_left(
                    a0.expect_char(),
                    a1.expect_int(),
                    a2.expect_string().to_string(),
                ))
                .into(),
            ),
            StringCvtPadRight => Val::String(
                (Str::pad_right(
                    a0.expect_char(),
                    a1.expect_int(),
                    a2.expect_string().to_string(),
                ))
                .into(),
            ),
        }
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::E3(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }
}

/// Built-in functions that have a custom implementation.
#[allow(clippy::enum_variant_names)]
#[derive(Copy, Clone, PartialEq, Debug, strum_macros::Display)]
pub enum Custom {
    // lint: sort until '#}'
    GAbs,
    GDiv,
    GDivide,
    GEq,
    GGe,
    GGt,
    GLe,
    GLt,
    GMinus,
    GMod,
    GNe,
    GNegate,
    GPlus,
    GTimes,
}

impl Custom {
    // Passing Val by value is OK because it is small.
    #[allow(clippy::needless_pass_by_value)]
    pub(crate) fn apply(&self, a0: Val, a1: Val) -> Val {
        #[allow(clippy::enum_glob_use)]
        use crate::eval::code::Custom::*;

        // Normalize empty list (empty record {}) to Unit so that
        // {} == () is true.
        fn norm(v: Val) -> Val {
            match v {
                Val::List(ref items) if items.is_empty() => Val::Unit,
                other => other,
            }
        }

        /// Lexicographic comparison for tuple/list values.
        /// Returns negative, zero, positive.
        fn lex_compare(a: &[Val], b: &[Val]) -> i32 {
            for (x, y) in a.iter().zip(b.iter()) {
                let c = compare_val(x, y);
                if c != 0 {
                    return c;
                }
            }
            a.len() as i32 - b.len() as i32
        }
        fn compare_val(a: &Val, b: &Val) -> i32 {
            match (a, b) {
                (Val::Int(x), Val::Int(y)) => x.cmp(y) as i32,
                (Val::Real(x), Val::Real(y)) => match x.partial_cmp(y) {
                    Some(o) => o as i32,
                    None => 0,
                },
                (Val::Bool(x), Val::Bool(y)) => x.cmp(y) as i32,
                (Val::Char(x), Val::Char(y)) => x.cmp(y) as i32,
                (Val::String(x), Val::String(y)) => x.cmp(y) as i32,
                (Val::List(x), Val::List(y)) => lex_compare(x, y),
                _ => 0,
            }
        }
        match &self {
            // lint: sort until '#}' where '##[A-Z]'
            GAbs => match a0 {
                Val::Int(x) => Val::Int(x.abs()),
                Val::Real(x) => Val::Real(x.abs()),
                _ => panic!("Type error in abs"),
            },
            GDiv => match (a0, a1) {
                (Val::Int(x), Val::Int(y)) => Val::Int(Int::div(x, y)),
                (Val::Word(x), Val::Word(y)) => Val::Word(x / y),
                _ => panic!("Type error in div operation"),
            },
            GDivide => match (a0, a1) {
                (Val::Real(x), Val::Real(y)) => Val::Real(x / y),
                // A decimal `/` is specialized to `Decimal./` while
                // resolving, because it can overflow and divide by zero
                // and this dispatcher cannot fail.
                _ => panic!("Type error in / operation"),
            },
            GEq => Val::Bool(norm(a0) == norm(a1)),
            GGe => Val::Bool(matches!(
                partial_compare(&a0, &a1), Some(c) if c.is_ge()
            )),
            GGt => Val::Bool(matches!(
                partial_compare(&a0, &a1), Some(c) if c.is_gt()
            )),
            GLe => Val::Bool(matches!(
                partial_compare(&a0, &a1), Some(c) if c.is_le()
            )),
            GLt => Val::Bool(matches!(
                partial_compare(&a0, &a1), Some(c) if c.is_lt()
            )),
            GMinus => match (a0, a1) {
                (Val::Int(x), Val::Int(y)) => Val::Int(x - y),
                (Val::Real(x), Val::Real(y)) => Val::Real(x - y),
                _ => panic!("Type error in - operation"),
            },
            GMod => match (a0, a1) {
                (Val::Int(x), Val::Int(y)) => Val::Int(Int::_mod(x, y)),
                (Val::Word(x), Val::Word(y)) => Val::Word(x % y),
                _ => panic!("Type error in mod operation"),
            },
            GNe => Val::Bool(norm(a0) != norm(a1)),
            GNegate => match a0 {
                Val::Int(_) => Eager1::IntNegate.apply(a0),
                Val::Real(_) => Eager1::RealNegate.apply(a0),
                _ => panic!("Type error in ~ operation"),
            },
            GPlus => match (a0, a1) {
                (Val::Int(x), Val::Int(y)) => Val::Int(x + y),
                (Val::Real(x), Val::Real(y)) => Val::Real(x + y),
                _ => panic!("Type error in + operation"),
            },
            GTimes => match (a0, a1) {
                (Val::Int(x), Val::Int(y)) => Val::Int(x * y),
                (Val::Real(x), Val::Real(y)) => Val::Real(x * y),
                _ => panic!("Type error in * operation"),
            },
        }
    }

    fn implements(&self, b: &mut LibBuilder, f: BuiltInFunction) {
        if b.fn_impls.insert(f, Impl::Custom(*self)).is_some() {
            panic!("Already implemented {:?}", f);
        }
    }
}

/// The label a native function shows in plan dumps, matching morel-java's
/// `Codes.BaseApplicable.name()`: the built-in's structure-qualified name
/// (`List.map`, `Int.+`), or its bare name for operators (`elem`, `+`, `=`).
/// The label is sourced from the built-in's strum props via
/// [`BuiltInFunction::full_name`], keyed by the eager impl's variant name.
///
/// A few eager impls are shared or renamed and so do not name a built-in
/// directly: the shift impls carry a different variant name, and
/// `WordIdentity` backs several word conversions (`Word.toLarge`,
/// `Word.fromLarge`, ...) that are identity at runtime — the `Code` node no
/// longer records which, so it borrows one representative label.
/// Renders a real constant as it appears in a plan dump: always with a
/// decimal point (`13.0`, `-0.0`), and `Infinity`/`-Infinity`/`NaN` for
/// the special values, rather than morel's `13`/`inf`/`nan` value form.
/// Returns a value inside a constant as a plan writes it, as morel-java
/// writes it: a list, record or tuple as `[a, b]`, its elements written
/// the same way; `SOME x` as `[SOME, x]` and `NONE` as `[NONE]`; a string
/// or a character without quotes; a time as its nanoseconds.
fn plan_value(v: &Val) -> String {
    match v {
        Val::List(items) => {
            let items: Vec<String> = items.iter().map(plan_value).collect();
            format!("[{}]", items.join(", "))
        }
        Val::Some(x) => format!("[SOME, {}]", plan_value(x)),
        Val::Unit => "[NONE]".to_string(),
        Val::Char(c) => c.to_string(),
        Val::String(s) => s.to_string(),
        Val::Int(i) => i.to_string(),
        Val::Real(x) => real_plan_constant(*x),
        Val::Time(t) => t.to_string(),
        other => format!("{}", other),
    }
}

fn real_plan_constant(x: f32) -> String {
    if x.is_nan() {
        return "NaN".to_string();
    }
    if x.is_infinite() {
        return if x < 0.0 { "-Infinity" } else { "Infinity" }.to_string();
    }
    let s = format!("{}", x);
    if s.contains(['.', 'e', 'E']) {
        s.replace('e', "E")
    } else {
        format!("{}.0", s)
    }
}

fn plan_label(variant: &str) -> String {
    // Internal overload instances whose label is a `structure.name$type`
    // form that does not follow from a structure `p` prop.
    match variant {
        "RelationalSumDecimal" => {
            return "Relational.sum$decimal".to_string();
        }
        "RelationalSumInt" => return "Relational.sum$int".to_string(),
        "RelationalSumReal" => return "Relational.sum$real".to_string(),
        "RelationalSumOptDecimal" => {
            return "Relational.sumOpt$decimal".to_string();
        }
        "RelationalSumOptInt" => return "Relational.sumOpt$int".to_string(),
        "RelationalSumOptReal" => return "Relational.sumOpt$real".to_string(),
        _ => {}
    }
    let variant = match variant {
        "WordShiftLeft" => "WordOpShiftLeft",
        "WordShiftRight" => "WordOpShiftRight",
        "WordArithShiftRight" => "WordOpShiftRightArith",
        "WordIdentity" => "WordToLarge",
        // The comparison operators are polymorphic in morel-java (`op <`,
        // `op =`, ...) and so render bare in plans. morel-rust specializes
        // them per type at runtime (`IntLt`, `RealEq`, ...); map those back
        // to the polymorphic variant (`GLt`, `GEq`, ...) whose props give
        // the bare label.
        "IntEq" | "RealEq" | "StringEq" | "CharEq" | "BoolEq" => "GEq",
        "IntNe" | "RealNe" | "StringNe" | "CharNe" | "BoolNe" => "GNe",
        "IntLt" | "RealLt" | "StringLt" | "CharLt" => "GLt",
        "IntGt" | "RealGt" | "StringGt" | "CharGt" => "GGt",
        "IntLe" | "RealLe" | "StringLe" | "CharLe" => "GLe",
        "IntGe" | "RealGe" | "StringGe" | "CharGe" => "GGe",
        // A `bag [...]` literal is `Bag.fromList (...)`, and `Bag.hd`/`Bag.tl`
        // are the `List` functions, as morel-java's plans show.
        "Bag" => "BagFromList",
        "BagHd" => "ListHd",
        "BagTl" => "ListTl",
        other => other,
    };
    // The implementation shared by the variants of an overloaded
    // aggregate, `RelationalAvg`, is labelled as its first variant is,
    // `Relational.avg`.
    let first_variant = format!("{}IntBag", variant);
    let variant = if BuiltInFunction::from_str(variant).is_err()
        && BuiltInFunction::from_str(&first_variant).is_ok()
    {
        first_variant.as_str()
    } else {
        variant
    };
    BuiltInFunction::from_str(variant).map_or_else(
        |_| variant.to_string(),
        |b| {
            // A global operator's canonical name is `op +`; a plan shows
            // it bare, as morel-java's does.
            let full_name = b.full_name();
            match full_name.strip_prefix("op ") {
                Some(bare) => bare.to_string(),
                None => full_name,
            }
        },
    )
}

pub struct Lib {
    pub fn_map: BTreeMap<BuiltInFunction, (Rc<Type>, Impl)>,
    pub structure_map: BTreeMap<BuiltInRecord, (Rc<Type>, Val)>,
    pub name_to_built_in: HashMap<String, BuiltIn>,
    /// Set of `EagerF1` variants whose corresponding `BuiltInFunction`
    /// has a `throws` strum prop; populated once at startup so
    /// `EagerF1::is_throwing` is an O(1) hash lookup.
    pub eager_f1_throws: HashSet<EagerF1>,
    pub eager_f2_throws: HashSet<EagerF2>,
    /// Pool of canonical interned `Rc<Type>` values; see `intern`.
    pool: RefCell<HashSet<Rc<Type>>>,
}

impl Lib {
    /// Looks up a name (function or structure).
    pub fn lookup(&self, name: &str) -> Option<BuiltIn> {
        self.name_to_built_in.get(name).copied()
    }

    /// Returns the declared type of a built-in function.
    pub fn fn_type(&self, f: BuiltInFunction) -> &Rc<Type> {
        &self.fn_map.get(&f).expect("fn type").0
    }

    /// Returns the implementation of a built-in function.
    pub fn fn_impl(&self, f: BuiltInFunction) -> Impl {
        self.fn_map.get(&f).expect("fn impl").1
    }

    /// Returns the type of a built-in structure (record), if any.
    pub fn structure_type(&self, r: BuiltInRecord) -> Option<&Rc<Type>> {
        self.structure_map.get(&r).map(|(t, _)| t)
    }

    /// Returns the value of a built-in structure (record), if any.
    pub fn structure_val(&self, r: BuiltInRecord) -> Option<&Val> {
        self.structure_map.get(&r).map(|(_, v)| v)
    }

    /// Interns a `Type`, returning the canonical `Rc<Type>`.
    pub fn intern(&self, t: Type) -> Rc<Type> {
        let mut pool = self.pool.borrow_mut();
        if let Some(existing) = pool.get(&t) {
            return Rc::clone(existing);
        }
        let rc = Rc::new(t);
        pool.insert(Rc::clone(&rc));
        rc
    }
}

#[derive(Default)]
struct LibBuilder {
    fn_impls: BTreeMap<BuiltInFunction, Impl>,
}

thread_local! {
    pub static LIBRARY: Lib = build_library();
}

fn build_library() -> Lib {
    #[allow(clippy::enum_glob_use)]
    use crate::compile::library::BuiltInFunction::*;

    let mut b: LibBuilder = Default::default();
    // lint: sort until '^$' erase '^.*, '
    Eager1::Bag.implements(&mut b, Bag);
    EagerF2::BagAll.implements(&mut b, BagAll);
    EagerF2::BagApp.implements(&mut b, BagApp);
    Eager2::BagAt.implements(&mut b, BagAt);
    Eager1::BagConcat.implements(&mut b, BagConcat);
    EagerF2::BagDrop.implements(&mut b, BagDrop);
    EagerF2::BagExists.implements(&mut b, BagExists);
    EagerF2::BagFilter.implements(&mut b, BagFilter);
    EagerF2::BagFind.implements(&mut b, BagFind);
    EagerF3::BagFold.implements(&mut b, BagFold);
    Eager1::BagFromList.implements(&mut b, BagFromList);
    Eager1::BagGetItem.implements(&mut b, BagGetItem);
    EagerF1::BagHd.implements(&mut b, BagHd);
    Eager1::BagLength.implements(&mut b, BagLength);
    EagerF2::BagMap.implements(&mut b, BagMap);
    EagerF2::BagMapPartial.implements(&mut b, BagMapPartial);
    Eager0::ListNil.implements(&mut b, BagNil);
    EagerF2::BagNth.implements(&mut b, BagNth);
    Eager1::BagNull.implements(&mut b, BagNull);
    EagerF1::BagOnly.implements(&mut b, BagOnly);
    EagerF2::BagPartition.implements(&mut b, BagPartition);
    EagerF2::BagTabulate.implements(&mut b, BagTabulate);
    EagerF2::BagTake.implements(&mut b, BagTake);
    EagerF1::BagTl.implements(&mut b, BagTl);
    Eager1::BagToList.implements(&mut b, BagToList);
    Eager2::BoolAndAlso.implements(&mut b, BoolAndAlso);
    Eager2::BoolEq.implements(&mut b, BoolEq);
    Eager0::BoolFalse.implements(&mut b, BoolFalse);
    EagerF1::BoolFromString.implements(&mut b, BoolFromString);
    Eager2::BoolGt.implements(&mut b, BoolGt);
    Eager2::BoolImplies.implements(&mut b, BoolImplies);
    Eager2::BoolLt.implements(&mut b, BoolLt);
    Eager2::BoolNe.implements(&mut b, BoolNe);
    Eager1::BoolNot.implements(&mut b, BoolNot);
    Eager2::BoolOrElse.implements(&mut b, BoolOrElse);
    EagerF2::BoolScan.implements(&mut b, BoolScan);
    Eager1::BoolToString.implements(&mut b, BoolToString);
    Eager0::BoolTrue.implements(&mut b, BoolTrue);
    EagerF1::CharChr.implements(&mut b, CharChr);
    Eager2::CharCompare.implements(&mut b, CharCompare);
    Eager2::CharContains.implements(&mut b, CharContains);
    Eager2::CharEq.implements(&mut b, CharEq);
    Eager1::CharFromCString.implements(&mut b, CharFromCString);
    Eager1::CharFromInt.implements(&mut b, CharFromInt);
    Eager1::CharFromString.implements(&mut b, CharFromString);
    Eager2::CharGe.implements(&mut b, CharGe);
    Eager2::CharGt.implements(&mut b, CharGt);
    Eager1::CharIsAlpha.implements(&mut b, CharIsAlpha);
    Eager1::CharIsAlphaNum.implements(&mut b, CharIsAlphaNum);
    Eager1::CharIsAscii.implements(&mut b, CharIsAscii);
    Eager1::CharIsCntrl.implements(&mut b, CharIsCntrl);
    Eager1::CharIsDigit.implements(&mut b, CharIsDigit);
    Eager1::CharIsGraph.implements(&mut b, CharIsGraph);
    Eager1::CharIsHexDigit.implements(&mut b, CharIsHexDigit);
    Eager1::CharIsLower.implements(&mut b, CharIsLower);
    Eager1::CharIsOctDigit.implements(&mut b, CharIsOctDigit);
    Eager1::CharIsPrint.implements(&mut b, CharIsPrint);
    Eager1::CharIsPunct.implements(&mut b, CharIsPunct);
    Eager1::CharIsSpace.implements(&mut b, CharIsSpace);
    Eager1::CharIsUpper.implements(&mut b, CharIsUpper);
    Eager2::CharLe.implements(&mut b, CharLe);
    Eager2::CharLt.implements(&mut b, CharLt);
    Eager0::CharMaxChar.implements(&mut b, CharMaxChar);
    Eager0::CharMaxOrd.implements(&mut b, CharMaxOrd);
    Eager0::CharMinChar.implements(&mut b, CharMinChar);
    Eager2::CharNe.implements(&mut b, CharNe);
    Eager2::CharNotContains.implements(&mut b, CharNotContains);
    Eager1::CharOrd.implements(&mut b, CharOrd);
    EagerF1::CharPred.implements(&mut b, CharPred);
    EagerF2::CharScan.implements(&mut b, CharScan);
    EagerF1::CharSucc.implements(&mut b, CharSucc);
    Eager1::CharToCString.implements(&mut b, CharToCString);
    Eager1::CharToLower.implements(&mut b, CharToLower);
    Eager1::CharToString.implements(&mut b, CharToString);
    Eager1::CharToUpper.implements(&mut b, CharToUpper);
    EagerF1::DatalogExecute.implements(&mut b, DatalogExecute);
    Eager1::DatalogTranslate.implements(&mut b, DatalogTranslate);
    EagerF1::DatalogValidate.implements(&mut b, DatalogValidate);
    Eager2::DateCompare.implements(&mut b, DateCompare);
    EagerF1::DateDate.implements(&mut b, DateDate);
    Eager1::DateDay.implements(&mut b, DateDay);
    Eager2::DateFmt.implements(&mut b, DateFmt);
    Eager1::DateFromString.implements(&mut b, DateFromString);
    EagerF1::DateFromTimeLocal.implements(&mut b, DateFromTimeLocal);
    Eager1::DateFromTimeUniv.implements(&mut b, DateFromTimeUniv);
    Eager1::DateHour.implements(&mut b, DateHour);
    Eager1::DateIsDst.implements(&mut b, DateIsDst);
    EagerF0::DateLocalOffset.implements(&mut b, DateLocalOffset);
    Eager1::DateMinute.implements(&mut b, DateMinute);
    Eager1::DateMonthFn.implements(&mut b, DateMonthFn);
    EagerF2::DateScan.implements(&mut b, DateScan);
    Eager1::DateSecond.implements(&mut b, DateSecond);
    Eager1::DateToString.implements(&mut b, DateToString);
    Eager1::DateToTime.implements(&mut b, DateToTime);
    Eager1::DateWeekDay.implements(&mut b, DateWeekDay);
    Eager1::DateYear.implements(&mut b, DateYear);
    Eager1::DateYearDay.implements(&mut b, DateYearDay);
    Eager1::DecimalAbs.implements(&mut b, DecimalAbs);
    EagerF1::DecimalCeil.implements(&mut b, DecimalCeil);
    Eager2::DecimalCompare.implements(&mut b, DecimalCompare);
    EagerF1::DecimalDecimal.implements(&mut b, DecimalDecimal);
    EagerF2::DecimalDivide.implements(&mut b, DecimalDivide);
    EagerF1::DecimalFloor.implements(&mut b, DecimalFloor);
    Eager2::DecimalFmt.implements(&mut b, DecimalFmt);
    Eager1::DecimalFromInt.implements(&mut b, DecimalFromInt);
    EagerF1::DecimalFromReal.implements(&mut b, DecimalFromReal);
    EagerF1::DecimalFromString.implements(&mut b, DecimalFromString);
    Eager2::DecimalGe.implements(&mut b, DecimalGe);
    Eager2::DecimalGt.implements(&mut b, DecimalGt);
    Eager2::DecimalLe.implements(&mut b, DecimalLe);
    Eager2::DecimalLt.implements(&mut b, DecimalLt);
    Eager2::DecimalMax.implements(&mut b, DecimalMax);
    Eager0::DecimalMaxFinite.implements(&mut b, DecimalMaxFinite);
    Eager2::DecimalMin.implements(&mut b, DecimalMin);
    Eager0::DecimalMinPos.implements(&mut b, DecimalMinPos);
    EagerF2::DecimalMinus.implements(&mut b, DecimalMinus);
    Eager1::DecimalNegate.implements(&mut b, DecimalNegate);
    EagerF2::DecimalPlus.implements(&mut b, DecimalPlus);
    Eager0::DecimalPrecision.implements(&mut b, DecimalPrecision);
    Eager0::DecimalRadix.implements(&mut b, DecimalRadix);
    Eager1::DecimalRealCeil.implements(&mut b, DecimalRealCeil);
    Eager1::DecimalRealFloor.implements(&mut b, DecimalRealFloor);
    Eager1::DecimalRealRound.implements(&mut b, DecimalRealRound);
    Eager1::DecimalRealTrunc.implements(&mut b, DecimalRealTrunc);
    EagerF2::DecimalRem.implements(&mut b, DecimalRem);
    EagerF1::DecimalRound.implements(&mut b, DecimalRound);
    Eager1::DecimalSign.implements(&mut b, DecimalSign);
    EagerF2::DecimalTimes.implements(&mut b, DecimalTimes);
    Eager1::DecimalToReal.implements(&mut b, DecimalToReal);
    Eager1::DecimalToString.implements(&mut b, DecimalToString);
    EagerF1::DecimalTrunc.implements(&mut b, DecimalTrunc);
    Eager1::DescendingDesc.implements(&mut b, DescendingDesc);
    EagerF2::EitherApp.implements(&mut b, EitherApp);
    EagerF2::EitherAppLeft.implements(&mut b, EitherAppLeft);
    EagerF2::EitherAppRight.implements(&mut b, EitherAppRight);
    Eager1::EitherAsLeft.implements(&mut b, EitherAsLeft);
    Eager1::EitherAsRight.implements(&mut b, EitherAsRight);
    EagerF3::EitherFold.implements(&mut b, EitherFold);
    Eager1::EitherInl.implements(&mut b, EitherInl);
    Eager1::EitherInr.implements(&mut b, EitherInr);
    Eager1::EitherIsLeft.implements(&mut b, EitherIsLeft);
    Eager1::EitherIsRight.implements(&mut b, EitherIsRight);
    EagerF2::EitherMap.implements(&mut b, EitherMap);
    EagerF2::EitherMapLeft.implements(&mut b, EitherMapLeft);
    EagerF2::EitherMapRight.implements(&mut b, EitherMapRight);
    Eager1::EitherPartition.implements(&mut b, EitherPartition);
    Eager1::EitherProj.implements(&mut b, EitherProj);
    Eager0::ExnBind.implements(&mut b, ExnBind);
    Eager0::ExnChr.implements(&mut b, ExnChr);
    Eager0::ExnConstraint.implements(&mut b, ExnConstraint);
    Eager0::ExnDiv.implements(&mut b, ExnDiv);
    Eager0::ExnDomain.implements(&mut b, ExnDomain);
    Eager0::ExnEmpty.implements(&mut b, ExnEmpty);
    Eager1::ExnFail.implements(&mut b, ExnFail);
    Eager0::ExnMatch.implements(&mut b, ExnMatch);
    Eager0::ExnOverflow.implements(&mut b, ExnOverflow);
    Eager0::ExnSize.implements(&mut b, ExnSize);
    Eager0::ExnSpan.implements(&mut b, ExnSpan);
    Eager0::ExnSubscript.implements(&mut b, ExnSubscript);
    Eager0::ExnUnequalLengths.implements(&mut b, ExnUnequalLengths);
    Eager0::ExnUnordered.implements(&mut b, ExnUnordered);
    EagerF2::FnApply.implements(&mut b, FnApply);
    Eager2::FnConst.implements(&mut b, FnConst);
    EagerF3::FnCurry.implements(&mut b, FnCurry);
    Eager2::FnEqual.implements(&mut b, FnEqual);
    EagerF2::FnFlip.implements(&mut b, FnFlip);
    Eager1::FnId.implements(&mut b, FnId);
    Eager2::FnNotEqual.implements(&mut b, FnNotEqual);
    EagerF2::FnO.implements(&mut b, FnO);
    EagerF3::FnRepeat.implements(&mut b, FnRepeat);
    EagerF2::FnUncurry.implements(&mut b, FnUncurry);
    Custom::GAbs.implements(&mut b, GAbs);
    Custom::GDiv.implements(&mut b, GDiv);
    Custom::GDivide.implements(&mut b, GDivide);
    Custom::GEq.implements(&mut b, GEq);
    Custom::GGe.implements(&mut b, GGe);
    Custom::GGt.implements(&mut b, GGt);
    Custom::GLe.implements(&mut b, GLe);
    Custom::GLt.implements(&mut b, GLt);
    Custom::GMinus.implements(&mut b, GMinus);
    Custom::GMod.implements(&mut b, GMod);
    Custom::GNe.implements(&mut b, GNe);
    Custom::GNegate.implements(&mut b, GNegate);
    Custom::GPlus.implements(&mut b, GPlus);
    Custom::GTimes.implements(&mut b, GTimes);
    Eager2::GeneralBefore.implements(&mut b, GeneralBefore);
    Eager1::GeneralExnMessage.implements(&mut b, GeneralExnMessage);
    Eager1::GeneralExnName.implements(&mut b, GeneralExnName);
    Eager1::GeneralIgnore.implements(&mut b, GeneralIgnore);
    EagerF2::FnO.implements(&mut b, GeneralO);
    EagerF1::IntAbs.implements(&mut b, IntAbs);
    Eager2::IntCompare.implements(&mut b, IntCompare);
    EagerF2::IntDiv.implements(&mut b, IntDiv);
    Eager2::IntEq.implements(&mut b, IntEq);
    Eager2::IntFmt.implements(&mut b, IntFmt);
    Eager1::IntFromInt.implements(&mut b, IntFromInt);
    Eager1::IntFromLarge.implements(&mut b, IntFromLarge);
    Eager1::IntFromString.implements(&mut b, IntFromString);
    Eager2::IntGe.implements(&mut b, IntGe);
    Eager2::IntGt.implements(&mut b, IntGt);
    Eager2::IntLe.implements(&mut b, IntLe);
    Eager2::IntLt.implements(&mut b, IntLt);
    Eager2::IntMax.implements(&mut b, IntMax);
    Eager0::IntMaxInt.implements(&mut b, IntMaxInt);
    Eager2::IntMin.implements(&mut b, IntMin);
    Eager0::IntMinInt.implements(&mut b, IntMinInt);
    Eager2::IntMinus.implements(&mut b, IntMinus);
    EagerF2::IntMod.implements(&mut b, IntMod);
    Eager2::IntNe.implements(&mut b, IntNe);
    Eager1::IntNegate.implements(&mut b, IntNegate);
    Eager2::IntPlus.implements(&mut b, IntPlus);
    Eager0::IntPrecision.implements(&mut b, IntPrecision);
    Eager2::IntQuot.implements(&mut b, IntQuot);
    Eager2::IntRem.implements(&mut b, IntRem);
    Eager2::IntSameSign.implements(&mut b, IntSameSign);
    EagerF3::IntScan.implements(&mut b, IntScan);
    Eager1::IntSign.implements(&mut b, IntSign);
    Eager2::IntTimes.implements(&mut b, IntTimes);
    Eager1::IntToInt.implements(&mut b, IntToInt);
    Eager1::IntToLarge.implements(&mut b, IntToLarge);
    Eager1::IntToString.implements(&mut b, IntToString);
    EagerF1::InteractUse.implements(&mut b, InteractUse);
    EagerF1::InteractUseSilently.implements(&mut b, InteractUseSilently);
    EagerF2::LPAll.implements(&mut b, LPAll);
    EagerF2::LPAllEq.implements(&mut b, LPAllEq);
    EagerF2::LPApp.implements(&mut b, LPApp);
    EagerF2::LPAppEq.implements(&mut b, LPAppEq);
    EagerF2::LPExists.implements(&mut b, LPExists);
    EagerF3::LPFoldl.implements(&mut b, LPFoldl);
    EagerF3::LPFoldlEq.implements(&mut b, LPFoldlEq);
    EagerF3::LPFoldr.implements(&mut b, LPFoldr);
    EagerF3::LPFoldrEq.implements(&mut b, LPFoldrEq);
    EagerF2::LPMap.implements(&mut b, LPMap);
    EagerF2::LPMapEq.implements(&mut b, LPMapEq);
    Eager1::LPUnzip.implements(&mut b, LPUnzip);
    Eager2::LPZip.implements(&mut b, LPZip);
    EagerF2::LPZipEq.implements(&mut b, LPZipEq);
    EagerF2::ListAll.implements(&mut b, ListAll);
    EagerF2::ListApp.implements(&mut b, ListApp);
    Eager2::ListAt.implements(&mut b, ListAt);
    EagerF2::ListCollate.implements(&mut b, ListCollate);
    Eager1::ListConcat.implements(&mut b, ListConcat);
    Eager2::ListCons.implements(&mut b, ListCons);
    EagerF2::ListDrop.implements(&mut b, ListDrop);
    Eager2::ListElem.implements(&mut b, ListElem);
    Eager1::ListExcept.implements(&mut b, ListExcept);
    EagerF2::ListExists.implements(&mut b, ListExists);
    EagerF2::ListFilter.implements(&mut b, ListFilter);
    EagerF2::ListFind.implements(&mut b, ListFind);
    EagerF3::ListFoldl.implements(&mut b, ListFoldl);
    EagerF3::ListFoldr.implements(&mut b, ListFoldr);
    Eager1::ListGetItem.implements(&mut b, ListGetItem);
    EagerF1::ListHd.implements(&mut b, ListHd);
    Eager1::ListIntersect.implements(&mut b, ListIntersect);
    EagerF1::ListLast.implements(&mut b, ListLast);
    Eager1::ListLength.implements(&mut b, ListLength);
    EagerF2::ListMap.implements(&mut b, ListMap);
    EagerF2::ListMapPartial.implements(&mut b, ListMapPartial);
    EagerF2::ListMapi.implements(&mut b, ListMapi);
    Eager0::ListNil.implements(&mut b, ListNil);
    Eager2::ListNotElem.implements(&mut b, ListNotElem);
    EagerF2::ListNth.implements(&mut b, ListNth);
    Eager1::ListNull.implements(&mut b, ListNull);
    EagerF1::ListOnly.implements(&mut b, ListOnly);
    EagerF2::ListPartition.implements(&mut b, ListPartition);
    Eager1::ListRev.implements(&mut b, ListRev);
    Eager2::ListRevAppend.implements(&mut b, ListRevAppend);
    EagerF2::ListTabulate.implements(&mut b, ListTabulate);
    EagerF2::ListTake.implements(&mut b, ListTake);
    EagerF1::ListTl.implements(&mut b, ListTl);
    Eager1::MathAcos.implements(&mut b, MathAcos);
    Eager1::MathAsin.implements(&mut b, MathAsin);
    Eager1::MathAtan.implements(&mut b, MathAtan);
    Eager2::MathAtan2.implements(&mut b, MathAtan2);
    Eager1::MathCos.implements(&mut b, MathCos);
    Eager1::MathCosh.implements(&mut b, MathCosh);
    Eager0::MathE.implements(&mut b, MathE);
    Eager1::MathExp.implements(&mut b, MathExp);
    Eager1::MathLn.implements(&mut b, MathLn);
    Eager1::MathLog10.implements(&mut b, MathLog10);
    Eager0::MathPi.implements(&mut b, MathPi);
    Eager2::MathPow.implements(&mut b, MathPow);
    Eager1::MathSin.implements(&mut b, MathSin);
    Eager1::MathSinh.implements(&mut b, MathSinh);
    Eager1::MathSqrt.implements(&mut b, MathSqrt);
    Eager1::MathTan.implements(&mut b, MathTan);
    Eager1::MathTanh.implements(&mut b, MathTanh);
    Eager0::MonthApr.implements(&mut b, MonthApr);
    Eager0::MonthAug.implements(&mut b, MonthAug);
    Eager0::MonthDec.implements(&mut b, MonthDec);
    Eager0::MonthFeb.implements(&mut b, MonthFeb);
    Eager0::MonthJan.implements(&mut b, MonthJan);
    Eager0::MonthJul.implements(&mut b, MonthJul);
    Eager0::MonthJun.implements(&mut b, MonthJun);
    Eager0::MonthMar.implements(&mut b, MonthMar);
    Eager0::MonthMay.implements(&mut b, MonthMay);
    Eager0::MonthNov.implements(&mut b, MonthNov);
    Eager0::MonthOct.implements(&mut b, MonthOct);
    Eager0::MonthSep.implements(&mut b, MonthSep);
    EagerF2::OptionApp.implements(&mut b, OptionApp);
    EagerF2::OptionCompose.implements(&mut b, OptionCompose);
    EagerF2::OptionComposePartial.implements(&mut b, OptionComposePartial);
    EagerF2::OptionFilter.implements(&mut b, OptionFilter);
    Eager2::OptionGetOpt.implements(&mut b, OptionGetOpt);
    Eager1::OptionIsSome.implements(&mut b, OptionIsSome);
    Eager1::OptionJoin.implements(&mut b, OptionJoin);
    EagerF2::OptionMap.implements(&mut b, OptionMap);
    EagerF2::OptionMapPartial.implements(&mut b, OptionMapPartial);
    Eager0::OptionNone.implements(&mut b, OptionNone);
    Eager1::OptionSome.implements(&mut b, OptionSome);
    EagerF1::OptionValOf.implements(&mut b, OptionValOf);
    Eager0::OrderEqual.implements(&mut b, OrderEqual);
    Eager0::OrderGreater.implements(&mut b, OrderGreater);
    Eager0::OrderLess.implements(&mut b, OrderLess);
    Eager1::PpAlign.implements(&mut b, PpAlign);
    Eager2::PpBeside.implements(&mut b, PpBeside);
    Eager1::PpBraces.implements(&mut b, PpBraces);
    Eager1::PpBrackets.implements(&mut b, PpBrackets);
    Eager1::PpCat.implements(&mut b, PpCat);
    Eager0::PpEmpty.implements(&mut b, PpEmpty);
    Eager1::PpEncloseSep.implements(&mut b, PpEncloseSep);
    Eager1::PpFillCat.implements(&mut b, PpFillCat);
    Eager1::PpFillSep.implements(&mut b, PpFillSep);
    Eager1::PpGroup.implements(&mut b, PpGroup);
    Eager2::PpHang.implements(&mut b, PpHang);
    Eager0::PpHardLine.implements(&mut b, PpHardLine);
    Eager1::PpHcat.implements(&mut b, PpHcat);
    Eager1::PpHsep.implements(&mut b, PpHsep);
    Eager2::PpIndent.implements(&mut b, PpIndent);
    Eager0::PpLine.implements(&mut b, PpLine);
    Eager0::PpLineBreak.implements(&mut b, PpLineBreak);
    Eager2::PpNest.implements(&mut b, PpNest);
    Eager2::PpPack.implements(&mut b, PpPack);
    Eager1::PpParens.implements(&mut b, PpParens);
    Eager2::PpPunctuate.implements(&mut b, PpPunctuate);
    Eager2::PpRender.implements(&mut b, PpRender);
    Eager1::PpSep.implements(&mut b, PpSep);
    Eager0::PpSoftBreak.implements(&mut b, PpSoftBreak);
    Eager0::PpSoftLine.implements(&mut b, PpSoftLine);
    Eager1::PpText.implements(&mut b, PpText);
    Eager1::PpVcat.implements(&mut b, PpVcat);
    Eager1::PpVsep.implements(&mut b, PpVsep);
    Eager0::RangeAll.implements(&mut b, RangeAll);
    Eager1::RangeAtLeast.implements(&mut b, RangeAtLeast);
    Eager1::RangeAtMost.implements(&mut b, RangeAtMost);
    Eager1::RangeClosed.implements(&mut b, RangeClosed);
    Eager1::RangeClosedOpen.implements(&mut b, RangeClosedOpen);
    Eager2::RangeContains.implements(&mut b, RangeContains);
    Eager1::RangeContinuousSet.implements(&mut b, RangeContinuousSet);
    Eager1::RangeCsComplement.implements(&mut b, RangeCsComplement);
    Eager2::RangeContains.implements(&mut b, RangeCsContains);
    Eager1::RangeCsOf.implements(&mut b, RangeCsOf);
    Eager1::RangeCsRanges.implements(&mut b, RangeCsRanges);
    Eager1::RangeDiscreteSet.implements(&mut b, RangeDiscreteSet);
    Eager1::RangeDsComplement.implements(&mut b, RangeDsComplement);
    Eager2::RangeContains.implements(&mut b, RangeDsContains);
    Eager1::RangeDsOf.implements(&mut b, RangeDsOf);
    Eager1::RangeDsRanges.implements(&mut b, RangeDsRanges);
    Eager1::RangeFlatten.implements(&mut b, RangeFlatten);
    Eager1::RangeGreaterThan.implements(&mut b, RangeGreaterThan);
    Eager1::RangeLessThan.implements(&mut b, RangeLessThan);
    Eager1::RangeOpen.implements(&mut b, RangeOpen);
    Eager1::RangeOpenClosed.implements(&mut b, RangeOpenClosed);
    Eager1::RangePoint.implements(&mut b, RangePoint);
    Eager1::RangeToBag.implements(&mut b, RangeToBag);
    Eager1::RangeToList.implements(&mut b, RangeToList);
    Eager1::RealFromInt.implements(&mut b, Real);
    Eager1::RealAbs.implements(&mut b, RealAbs);
    EagerF1::RealCeil.implements(&mut b, RealCeil);
    EagerF1::RealCheckFloat.implements(&mut b, RealCheckFloat);
    EagerF2::RealCompare.implements(&mut b, RealCompare);
    Eager2::RealCopySign.implements(&mut b, RealCopySign);
    Eager2::RealDivide.implements(&mut b, RealDivide);
    Eager2::RealEq.implements(&mut b, RealEq);
    EagerF1::RealFloor.implements(&mut b, RealFloor);
    Eager2::RealFmt.implements(&mut b, RealFmt);
    Eager1::RealFromInt.implements(&mut b, RealFromInt);
    Eager2::RealFromManExp.implements(&mut b, RealFromManExp);
    EagerF1::RealFromString.implements(&mut b, RealFromString);
    Eager2::RealGe.implements(&mut b, RealGe);
    Eager2::RealGt.implements(&mut b, RealGt);
    Eager1::RealIsFinite.implements(&mut b, RealIsFinite);
    Eager1::RealIsNan.implements(&mut b, RealIsNan);
    Eager1::RealIsNormal.implements(&mut b, RealIsNormal);
    Eager2::RealLe.implements(&mut b, RealLe);
    Eager2::RealLt.implements(&mut b, RealLt);
    Eager2::RealMax.implements(&mut b, RealMax);
    Eager0::RealMaxFinite.implements(&mut b, RealMaxFinite);
    Eager2::RealMin.implements(&mut b, RealMin);
    Eager0::RealMinNormalPos.implements(&mut b, RealMinNormalPos);
    Eager0::RealMinPos.implements(&mut b, RealMinPos);
    Eager2::RealMinus.implements(&mut b, RealMinus);
    Eager2::RealNe.implements(&mut b, RealNe);
    Eager0::RealNegInf.implements(&mut b, RealNegInf);
    Eager1::RealNegate.implements(&mut b, RealNegate);
    Eager2::RealPlus.implements(&mut b, RealPlus);
    Eager0::RealPosInf.implements(&mut b, RealPosInf);
    Eager0::RealPrecision.implements(&mut b, RealPrecision);
    Eager0::RealRadix.implements(&mut b, RealRadix);
    Eager1::RealRealCeil.implements(&mut b, RealRealCeil);
    Eager1::RealRealFloor.implements(&mut b, RealRealFloor);
    Eager1::RealRealMod.implements(&mut b, RealRealMod);
    Eager1::RealRealRound.implements(&mut b, RealRealRound);
    Eager1::RealRealTrunc.implements(&mut b, RealRealTrunc);
    Eager2::RealRem.implements(&mut b, RealRem);
    EagerF1::RealRound.implements(&mut b, RealRound);
    Eager2::RealSameSign.implements(&mut b, RealSameSign);
    EagerF2::RealScan.implements(&mut b, RealScan);
    EagerF1::RealSign.implements(&mut b, RealSign);
    Eager1::RealSignBit.implements(&mut b, RealSignBit);
    Eager1::RealSplit.implements(&mut b, RealSplit);
    Eager2::RealTimes.implements(&mut b, RealTimes);
    Eager1::RealToManExp.implements(&mut b, RealToManExp);
    Eager1::RealToString.implements(&mut b, RealToString);
    EagerF1::RealTrunc.implements(&mut b, RealTrunc);
    Eager2::RealUnordered.implements(&mut b, RealUnordered);
    Eager2::RelationalCompare.implements(&mut b, RelationalCompare);
    Eager1::RelationalCount.implements(&mut b, RelationalCount);
    EagerF1::RelationalCountSome.implements(&mut b, RelationalCountSome);
    Eager1::RelationalEmpty.implements(&mut b, RelationalEmpty);
    EagerF2::RelationalIterate.implements(&mut b, RelationalIterate);
    EagerF1::RelationalMax.implements(&mut b, RelationalMax);
    EagerF2::RelationalMaxBy.implements(&mut b, RelationalMaxBy);
    EagerF1::RelationalMaxOpt.implements(&mut b, RelationalMaxOpt);
    EagerF1::RelationalMaxSome.implements(&mut b, RelationalMaxSome);
    EagerF1::RelationalMin.implements(&mut b, RelationalMin);
    EagerF2::RelationalMinBy.implements(&mut b, RelationalMinBy);
    EagerF1::RelationalMinOpt.implements(&mut b, RelationalMinOpt);
    EagerF1::RelationalMinSome.implements(&mut b, RelationalMinSome);
    Eager1::RelationalNonEmpty.implements(&mut b, RelationalNonEmpty);
    EagerF1::RelationalOnly.implements(&mut b, RelationalOnly);
    EagerF1::RelationalSum.implements(&mut b, RelationalSum);
    EagerF1::RelationalSumDecimal.implements(&mut b, RelationalSumDecimal);
    Eager1::RelationalSumInt.implements(&mut b, RelationalSumInt);
    EagerF1::RelationalSumOpt.implements(&mut b, RelationalSumOpt);
    EagerF1::RelationalSumOptInt.implements(&mut b, RelationalSumOptInt);
    EagerF1::RelationalSumOptReal.implements(&mut b, RelationalSumOptReal);
    Eager1::RelationalSumReal.implements(&mut b, RelationalSumReal);
    EagerF1::RelationalSumSome.implements(&mut b, RelationalSumSome);
    Eager2::StringCaret.implements(&mut b, StringCaret);
    EagerF2::StringCollate.implements(&mut b, StringCollate);
    Eager2::StringCompare.implements(&mut b, StringCompare);
    Eager1::StringConcat.implements(&mut b, StringConcat);
    EagerF2::StringConcatWith.implements(&mut b, StringConcatWith);
    EagerF3::StringCvtDropl.implements(&mut b, StringCvtDropl);
    Eager3::StringCvtPadLeft.implements(&mut b, StringCvtPadLeft);
    Eager3::StringCvtPadRight.implements(&mut b, StringCvtPadRight);
    Eager0::StringCvtRadixBin.implements(&mut b, StringCvtRadixBin);
    Eager0::StringCvtRadixDec.implements(&mut b, StringCvtRadixDec);
    Eager0::StringCvtRadixHex.implements(&mut b, StringCvtRadixHex);
    Eager0::StringCvtRadixOct.implements(&mut b, StringCvtRadixOct);
    Eager0::StringCvtRealfmtExact.implements(&mut b, StringCvtRealfmtExact);
    Eager1::StringCvtRealfmtFix.implements(&mut b, StringCvtRealfmtFix);
    Eager1::StringCvtRealfmtGen.implements(&mut b, StringCvtRealfmtGen);
    Eager1::StringCvtRealfmtSci.implements(&mut b, StringCvtRealfmtSci);
    EagerF2::StringCvtScanString.implements(&mut b, StringCvtScanString);
    EagerF2::StringCvtSkipWs.implements(&mut b, StringCvtSkipWs);
    EagerF3::StringCvtSplitl.implements(&mut b, StringCvtSplitl);
    EagerF3::StringCvtTakel.implements(&mut b, StringCvtTakel);
    Eager2::StringEq.implements(&mut b, StringEq);
    Eager1::StringExplode.implements(&mut b, StringExplode);
    EagerF3::StringExtract.implements(&mut b, StringExtract);
    EagerF2::StringFields.implements(&mut b, StringFields);
    Eager1::StringFromCString.implements(&mut b, StringFromCString);
    EagerF1::StringFromString.implements(&mut b, StringFromString);
    Eager2::StringGe.implements(&mut b, StringGe);
    Eager2::StringGt.implements(&mut b, StringGt);
    Eager1::StringImplode.implements(&mut b, StringImplode);
    Eager2::StringIsPrefix.implements(&mut b, StringIsPrefix);
    Eager2::StringIsSubstring.implements(&mut b, StringIsSubstring);
    Eager2::StringIsSuffix.implements(&mut b, StringIsSuffix);
    Eager2::StringLe.implements(&mut b, StringLe);
    Eager2::StringLt.implements(&mut b, StringLt);
    EagerF2::StringMap.implements(&mut b, StringMap);
    Eager0::StringMaxSize.implements(&mut b, StringMaxSize);
    Eager2::StringNe.implements(&mut b, StringNe);
    EagerF2::StringScan.implements(&mut b, StringScan);
    Eager1::StringSize.implements(&mut b, StringSize);
    Eager1::StringStr.implements(&mut b, StringStr);
    EagerF2::StringSub.implements(&mut b, StringSub);
    EagerF3::StringSubstring.implements(&mut b, StringSubstring);
    Eager1::StringToCString.implements(&mut b, StringToCString);
    Eager1::StringToString.implements(&mut b, StringToString);
    EagerF2::StringTokens.implements(&mut b, StringTokens);
    EagerF2::StringTranslate.implements(&mut b, StringTranslate);
    EagerF0::SysClearEnv.implements(&mut b, SysClearEnv);
    EagerF0::SysColorSchemes.implements(&mut b, SysColorSchemes);
    EagerF0::SysDeduceColorScheme.implements(&mut b, SysDeduceColorScheme);
    EagerF0::SysEnv.implements(&mut b, SysEnv);
    EagerF0::SysFile.implements(&mut b, SysFile);
    EagerF1::SysParseTree.implements(&mut b, SysParseTree);
    EagerF0::SysPlan.implements(&mut b, SysPlan);
    EagerF1::SysPlanEx.implements(&mut b, SysPlanEx);
    EagerF1::SysPlanOf.implements(&mut b, SysPlanOf);
    EagerF2::SysSet.implements(&mut b, SysSet);
    EagerF1::SysShow.implements(&mut b, SysShow);
    EagerF0::SysShowAll.implements(&mut b, SysShowAll);
    EagerF1::SysUnset.implements(&mut b, SysUnset);
    Eager1::TestBagSum.implements(&mut b, TestBagSum);
    Eager1::TestFoo.implements(&mut b, TestFoo);
    Eager1::TestHighlight.implements(&mut b, TestHighlight);
    Eager1::TestListSum.implements(&mut b, TestListSum);
    Eager1::TestOverCountBag.implements(&mut b, TestOverCountBag);
    Eager1::TestOverCountList.implements(&mut b, TestOverCountList);
    Eager1::TestOverSum.implements(&mut b, TestOverSum);
    EagerF1::TestTick.implements(&mut b, TestTick);
    EagerF1::TestTicks.implements(&mut b, TestTicks);
    EagerF1::TestZeroTicks.implements(&mut b, TestZeroTicks);
    Eager2::TimeAdd.implements(&mut b, TimeAdd);
    Eager2::TimeCompare.implements(&mut b, TimeCompare);
    EagerF2::TimeFmt.implements(&mut b, TimeFmt);
    Eager1::TimeFromMicroseconds.implements(&mut b, TimeFromMicroseconds);
    Eager1::TimeFromMilliseconds.implements(&mut b, TimeFromMilliseconds);
    Eager1::TimeFromNanoseconds.implements(&mut b, TimeFromNanoseconds);
    EagerF1::TimeFromReal.implements(&mut b, TimeFromReal);
    Eager1::TimeFromSeconds.implements(&mut b, TimeFromSeconds);
    Eager1::TimeFromString.implements(&mut b, TimeFromString);
    Eager2::TimeGe.implements(&mut b, TimeGe);
    Eager2::TimeGt.implements(&mut b, TimeGt);
    Eager2::TimeLe.implements(&mut b, TimeLe);
    Eager2::TimeLt.implements(&mut b, TimeLt);
    EagerF0::TimeNow.implements(&mut b, TimeNow);
    EagerF2::TimeScan.implements(&mut b, TimeScan);
    Eager2::TimeSub.implements(&mut b, TimeSub);
    Eager1::TimeToMicroseconds.implements(&mut b, TimeToMicroseconds);
    Eager1::TimeToMilliseconds.implements(&mut b, TimeToMilliseconds);
    Eager1::TimeToNanoseconds.implements(&mut b, TimeToNanoseconds);
    Eager1::TimeToReal.implements(&mut b, TimeToReal);
    Eager1::TimeToSeconds.implements(&mut b, TimeToSeconds);
    Eager1::TimeToString.implements(&mut b, TimeToString);
    Eager0::TimeZeroTime.implements(&mut b, TimeZeroTime);
    Eager1::VariantBag.implements(&mut b, VariantBag);
    Eager1::VariantBool.implements(&mut b, VariantBool);
    Eager1::VariantChar.implements(&mut b, VariantChar);
    EagerF1::VariantConstant.implements(&mut b, VariantConstant);
    EagerF1::VariantConstruct.implements(&mut b, VariantConstruct);
    Eager1::VariantInt.implements(&mut b, VariantInt);
    Eager1::VariantList.implements(&mut b, VariantList);
    Eager0::VariantNone.implements(&mut b, VariantNone);
    EagerF1::VariantParse.implements(&mut b, VariantParse);
    Eager1::VariantPrint.implements(&mut b, VariantPrint);
    Eager1::VariantReal.implements(&mut b, VariantReal);
    Eager1::VariantRecord.implements(&mut b, VariantRecord);
    Eager1::VariantSome.implements(&mut b, VariantSome);
    Eager1::VariantString.implements(&mut b, VariantString);
    Eager0::VariantUnit.implements(&mut b, VariantUnit);
    Eager1::VariantVector.implements(&mut b, VariantVector);
    Eager1::Vector.implements(&mut b, Vector);
    EagerF2::VectorAll.implements(&mut b, VectorAll);
    EagerF2::VectorApp.implements(&mut b, VectorApp);
    EagerF2::VectorAppi.implements(&mut b, VectorAppi);
    EagerF2::VectorCollate.implements(&mut b, VectorCollate);
    Eager1::VectorConcat.implements(&mut b, VectorConcat);
    EagerF2::VectorExists.implements(&mut b, VectorExists);
    EagerF2::VectorFind.implements(&mut b, VectorFind);
    EagerF2::VectorFindi.implements(&mut b, VectorFindi);
    EagerF3::VectorFoldl.implements(&mut b, VectorFoldl);
    EagerF3::VectorFoldli.implements(&mut b, VectorFoldli);
    EagerF3::VectorFoldr.implements(&mut b, VectorFoldr);
    EagerF3::VectorFoldri.implements(&mut b, VectorFoldri);
    Eager1::VectorFromList.implements(&mut b, VectorFromList);
    Eager1::VectorLength.implements(&mut b, VectorLength);
    EagerF2::VectorMap.implements(&mut b, VectorMap);
    EagerF2::VectorMapi.implements(&mut b, VectorMapi);
    Eager0::VectorMaxLen.implements(&mut b, VectorMaxLen);
    EagerF2::VectorSub.implements(&mut b, VectorSub);
    EagerF2::VectorTabulate.implements(&mut b, VectorTabulate);
    EagerF3::VectorUpdate.implements(&mut b, VectorUpdate);
    Eager0::WeekdayFri.implements(&mut b, WeekdayFri);
    Eager0::WeekdayMon.implements(&mut b, WeekdayMon);
    Eager0::WeekdaySat.implements(&mut b, WeekdaySat);
    Eager0::WeekdaySun.implements(&mut b, WeekdaySun);
    Eager0::WeekdayThu.implements(&mut b, WeekdayThu);
    Eager0::WeekdayTue.implements(&mut b, WeekdayTue);
    Eager0::WeekdayWed.implements(&mut b, WeekdayWed);
    Eager2::WordAndb.implements(&mut b, WordAndb);
    Eager2::WordCompare.implements(&mut b, WordCompare);
    EagerF2::WordDiv.implements(&mut b, WordDiv);
    Eager2::WordFmt.implements(&mut b, WordFmt);
    Eager1::WordFromInt.implements(&mut b, WordFromInt);
    Eager1::WordIdentity.implements(&mut b, WordFromLarge);
    Eager1::WordFromInt.implements(&mut b, WordFromLargeInt);
    Eager1::WordIdentity.implements(&mut b, WordFromLargeWord);
    Eager1::WordFromString.implements(&mut b, WordFromString);
    Eager2::WordMax.implements(&mut b, WordMax);
    Eager2::WordMin.implements(&mut b, WordMin);
    EagerF2::WordMod.implements(&mut b, WordMod);
    Eager1::WordNotb.implements(&mut b, WordNotb);
    Eager2::WordOpGe.implements(&mut b, WordOpGe);
    Eager2::WordOpGt.implements(&mut b, WordOpGt);
    Eager2::WordOpLe.implements(&mut b, WordOpLe);
    Eager2::WordOpLt.implements(&mut b, WordOpLt);
    Eager2::WordOpMinus.implements(&mut b, WordOpMinus);
    Eager1::WordOpNegate.implements(&mut b, WordOpNegate);
    Eager2::WordOpPlus.implements(&mut b, WordOpPlus);
    Eager2::WordShiftLeft.implements(&mut b, WordOpShiftLeft);
    Eager2::WordShiftRight.implements(&mut b, WordOpShiftRight);
    Eager2::WordArithShiftRight.implements(&mut b, WordOpShiftRightArith);
    Eager2::WordOpTimes.implements(&mut b, WordOpTimes);
    Eager2::WordOrb.implements(&mut b, WordOrb);
    EagerF3::WordScan.implements(&mut b, WordScan);
    Eager1::WordToInt.implements(&mut b, WordToInt);
    Eager1::WordToInt.implements(&mut b, WordToIntX);
    Eager1::WordIdentity.implements(&mut b, WordToLarge);
    Eager1::WordToInt.implements(&mut b, WordToLargeInt);
    Eager1::WordToInt.implements(&mut b, WordToLargeIntX);
    Eager1::WordIdentity.implements(&mut b, WordToLargeWord);
    Eager1::WordIdentity.implements(&mut b, WordToLargeWordX);
    Eager1::WordIdentity.implements(&mut b, WordToLargeX);
    Eager1::WordToString.implements(&mut b, WordToString);
    Eager0::WordWordSize.implements(&mut b, WordWordSize);
    Eager2::WordXorb.implements(&mut b, WordXorb);
    Eager0::ZAttempt.implements(&mut b, ZAttempt);
    Eager0::ZCheck.implements(&mut b, ZCheck);
    Eager0::ZRequire.implements(&mut b, ZRequire);

    // Too long a line to sort with the rest.
    EagerF1::RelationalSumOptDecimal
        .implements(&mut b, RelationalSumOptDecimal);
    // The variants of an overloaded aggregate, one for each type of
    // element and kind of collection, share an implementation, which
    // reads what the elements are off the elements.
    for (eager, element_types) in [
        (
            EagerF1::RelationalAvg,
            [
                RelationalAvgIntBag,
                RelationalAvgIntList,
                RelationalAvgRealBag,
                RelationalAvgRealList,
                RelationalAvgDecimalBag,
                RelationalAvgDecimalList,
            ],
        ),
        (
            EagerF1::RelationalAvgOpt,
            [
                RelationalAvgOptIntBag,
                RelationalAvgOptIntList,
                RelationalAvgOptRealBag,
                RelationalAvgOptRealList,
                RelationalAvgOptDecimalBag,
                RelationalAvgOptDecimalList,
            ],
        ),
        (
            EagerF1::RelationalAvgSome,
            [
                RelationalAvgSomeIntBag,
                RelationalAvgSomeIntList,
                RelationalAvgSomeRealBag,
                RelationalAvgSomeRealList,
                RelationalAvgSomeDecimalBag,
                RelationalAvgSomeDecimalList,
            ],
        ),
        (
            EagerF1::RelationalStddevPop,
            [
                RelationalStddevPopIntBag,
                RelationalStddevPopIntList,
                RelationalStddevPopRealBag,
                RelationalStddevPopRealList,
                RelationalStddevPopDecimalBag,
                RelationalStddevPopDecimalList,
            ],
        ),
        (
            EagerF1::RelationalStddevPopOpt,
            [
                RelationalStddevPopOptIntBag,
                RelationalStddevPopOptIntList,
                RelationalStddevPopOptRealBag,
                RelationalStddevPopOptRealList,
                RelationalStddevPopOptDecimalBag,
                RelationalStddevPopOptDecimalList,
            ],
        ),
        (
            EagerF1::RelationalStddevPopSome,
            [
                RelationalStddevPopSomeIntBag,
                RelationalStddevPopSomeIntList,
                RelationalStddevPopSomeRealBag,
                RelationalStddevPopSomeRealList,
                RelationalStddevPopSomeDecimalBag,
                RelationalStddevPopSomeDecimalList,
            ],
        ),
        (
            EagerF1::RelationalStddevSamp,
            [
                RelationalStddevSampIntBag,
                RelationalStddevSampIntList,
                RelationalStddevSampRealBag,
                RelationalStddevSampRealList,
                RelationalStddevSampDecimalBag,
                RelationalStddevSampDecimalList,
            ],
        ),
        (
            EagerF1::RelationalStddevSampOpt,
            [
                RelationalStddevSampOptIntBag,
                RelationalStddevSampOptIntList,
                RelationalStddevSampOptRealBag,
                RelationalStddevSampOptRealList,
                RelationalStddevSampOptDecimalBag,
                RelationalStddevSampOptDecimalList,
            ],
        ),
        (
            EagerF1::RelationalStddevSampSome,
            [
                RelationalStddevSampSomeIntBag,
                RelationalStddevSampSomeIntList,
                RelationalStddevSampSomeRealBag,
                RelationalStddevSampSomeRealList,
                RelationalStddevSampSomeDecimalBag,
                RelationalStddevSampSomeDecimalList,
            ],
        ),
        (
            EagerF1::RelationalVarPop,
            [
                RelationalVarPopIntBag,
                RelationalVarPopIntList,
                RelationalVarPopRealBag,
                RelationalVarPopRealList,
                RelationalVarPopDecimalBag,
                RelationalVarPopDecimalList,
            ],
        ),
        (
            EagerF1::RelationalVarPopOpt,
            [
                RelationalVarPopOptIntBag,
                RelationalVarPopOptIntList,
                RelationalVarPopOptRealBag,
                RelationalVarPopOptRealList,
                RelationalVarPopOptDecimalBag,
                RelationalVarPopOptDecimalList,
            ],
        ),
        (
            EagerF1::RelationalVarPopSome,
            [
                RelationalVarPopSomeIntBag,
                RelationalVarPopSomeIntList,
                RelationalVarPopSomeRealBag,
                RelationalVarPopSomeRealList,
                RelationalVarPopSomeDecimalBag,
                RelationalVarPopSomeDecimalList,
            ],
        ),
        (
            EagerF1::RelationalVarSamp,
            [
                RelationalVarSampIntBag,
                RelationalVarSampIntList,
                RelationalVarSampRealBag,
                RelationalVarSampRealList,
                RelationalVarSampDecimalBag,
                RelationalVarSampDecimalList,
            ],
        ),
        (
            EagerF1::RelationalVarSampOpt,
            [
                RelationalVarSampOptIntBag,
                RelationalVarSampOptIntList,
                RelationalVarSampOptRealBag,
                RelationalVarSampOptRealList,
                RelationalVarSampOptDecimalBag,
                RelationalVarSampOptDecimalList,
            ],
        ),
        (
            EagerF1::RelationalVarSampSome,
            [
                RelationalVarSampSomeIntBag,
                RelationalVarSampSomeIntList,
                RelationalVarSampSomeRealBag,
                RelationalVarSampSomeRealList,
                RelationalVarSampSomeDecimalBag,
                RelationalVarSampSomeDecimalList,
            ],
        ),
    ] {
        for f in element_types {
            eager.implements(&mut b, f);
        }
    }

    b.build()
}

/// Returns true for functions that are ML-style datatype constructors
/// (e.g. `DESC`, `POINT`, `NONE`, `SOME`) and should be omitted from the
/// parent structure's record value. Excludes the conventional
/// lowercase-named values `nil` and similar, which morel-java includes
/// in `List;` / `Bag;` as empty-collection values.
fn is_datatype_constructor(f: BuiltInFunction, name: &str) -> bool {
    f.is_constructor()
        && name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

/// Returns true if a partial application of `func` should validate its
/// first argument as soon as the closure is built — before the
/// remaining arguments arrive. See [`Code::ValidatePartialArg1`].
pub(crate) fn validates_partial_arg1(func: BuiltInFunction) -> bool {
    matches!(
        func,
        BuiltInFunction::DecimalFmt
            | BuiltInFunction::FnRepeat
            | BuiltInFunction::RealFmt
    )
}

fn validate_partial_arg1(
    func: BuiltInFunction,
    a0: &Val,
    span: &Span,
) -> Result<(), MorelError> {
    match func {
        BuiltInFunction::FnRepeat => {
            if a0.expect_int() < 0 {
                return Err(MorelError::Runtime(
                    BuiltInExn::Domain,
                    span.clone(),
                ));
            }
            Ok(())
        }
        BuiltInFunction::DecimalFmt | BuiltInFunction::RealFmt => {
            Real::validate_fmt_spec(a0, span)
        }
        _ => Ok(()),
    }
}

/// Converts a result whose error is the message of a `Fail` into one
/// that raises it at `span`.
fn fail(r: Result<Val, String>, span: &Span) -> Result<Val, MorelError> {
    r.map_err(|message| {
        MorelError::Runtime2(BuiltInExn::Fail, Some(message), span.clone())
    })
}

/// Looks up a property by name, as `Sys.set`, `Sys.show` and `Sys.unset`
/// do, raising `Fail` if there is no such property.
///
/// `fn_name` is the name of the function that is looking the property up
/// (for example "set"); it appears in the message, because the three
/// functions are otherwise indistinguishable in it.
fn lookup_prop(
    fn_name: &str,
    prop_name: &str,
    span: &Span,
) -> Result<Prop, MorelError> {
    Prop::lookup(prop_name).ok_or_else(|| {
        MorelError::Runtime2(
            BuiltInExn::Fail,
            Some(format!("{}: unknown property '{}'", fn_name, prop_name)),
            span.clone(),
        )
    })
}

/// Returns a property's value as `Sys.show` and `Sys.showAll` report it:
/// a string, always. A property of option type gives `SOME v` or `NONE`,
/// so that what is shown is a value that `Sys.set` would accept; every
/// other property gives its value alone.
fn shown_val(r: &EvalEnv, prop: Prop) -> Val {
    let shown = r.session.config.shown(prop);
    let s = if prop.prop_type().option {
        match shown {
            Some(val) => format!("SOME {}", val),
            None => "NONE".to_string(),
        }
    } else {
        shown.map_or_else(String::new, |val| val.to_string())
    };
    Val::String(s.into())
}

/// Maps a runtime value of type `exn` to a [`BuiltInExn`] tag and an
/// optional payload string. Used by [`Code::Raise`] to convert an
/// `exn` value into a `MorelError::Runtime2`. The exn constructor's
/// ML-level name is recovered via the `BuiltInDatatype::Exn` registry,
/// then mapped to a [`BuiltInExn`] variant by name.
fn exn_from_val(value: &Val) -> (BuiltInExn, Option<String>) {
    if let Val::Constructor(tag, inner) = value {
        let name = library::BuiltInDatatype::Exn
            .constructor_name_for_tag(*tag)
            .unwrap_or_else(|| panic!("unknown exn tag: {}", tag));
        let exn = BuiltInExn::from_str(name)
            .unwrap_or_else(|_| panic!("unknown exn constructor: {}", name));
        let payload = if exn == BuiltInExn::Fail {
            match inner.as_ref() {
                Val::String(s) => Some(s.to_string()),
                _ => None,
            }
        } else {
            None
        };
        return (exn, payload);
    }
    panic!("not an exn value: {:?}", value)
}

impl LibBuilder {
    fn build(&mut self) -> Lib {
        let pool: RefCell<HashSet<Rc<Type>>> = RefCell::new(HashSet::new());
        let intern_rc = |rc: Rc<Type>| -> Rc<Type> {
            let mut p = pool.borrow_mut();
            if let Some(existing) = p.get(rc.as_ref()) {
                return Rc::clone(existing);
            }
            let copy = Rc::clone(&rc);
            p.insert(rc);
            copy
        };
        let intern = |t: Type| -> Rc<Type> {
            let mut p = pool.borrow_mut();
            if let Some(existing) = p.get(&t) {
                return Rc::clone(existing);
            }
            let rc = Rc::new(t);
            p.insert(Rc::clone(&rc));
            rc
        };

        // Populate a table of functions and structures that are in the global
        // namespace.
        let mut name_to_built_in: HashMap<String, BuiltIn> = HashMap::new();

        // Populate a table of functions and their types.
        let mut fn_map: BTreeMap<BuiltInFunction, (Rc<Type>, Impl)> =
            BTreeMap::new();

        // Populate a table of structures and the functions that belong to them.
        let mut structure_names_fns: BTreeMap<
            BuiltInRecord,
            BTreeMap<String, BuiltInFunction>,
        > = BTreeMap::new();
        for f in BuiltInFunction::iter() {
            let type_code = f.get_str("type").expect("type");

            let t = intern_rc(type_parser::string_to_type(type_code));
            if let Some(fn_impl) = self.fn_impls.remove(&f) {
                fn_map.insert(f, (t, fn_impl));
            } else {
                panic!("missing implementation for {:?}", f);
            }

            for global_name in f.global_names() {
                // An overloaded aggregate's first variant is the one bound.
                if let Some(BuiltIn::Fn(g)) = name_to_built_in.get(global_name)
                    && f.yields_to(g)
                {
                    continue;
                }
                name_to_built_in
                    .insert(global_name.to_string(), BuiltIn::Fn(f));
            }

            if let Some((parent, name)) = BuiltIn::Fn(f).heritage()
                && let Ok(r) = BuiltInRecord::from_str(parent)
                && !is_datatype_constructor(f, name)
            {
                // ML-style datatype constructors (e.g. DESC, POINT,
                // CLOSED, NONE, SOME) have a parent structure for
                // namespacing and are accessible as globals, but they
                // are not members of the structure's record value.
                // Morel-java's `Relational;`, `Range;`, `Option;` show
                // only functions, not constructors. But `List.nil` /
                // `Bag.nil` are conventional values (empty list/bag)
                // and DO appear in their parent structure.
                let names_fns = structure_names_fns.entry(r).or_default();
                // An overloaded aggregate's first variant is the one bound.
                if names_fns.get(name).is_none_or(|g| !f.yields_to(g)) {
                    names_fns.insert(name.to_string(), f);
                }
            }
            // Skip functions with parents that aren't records
            // (like "G" for global)
        }

        let mut structure_map = BTreeMap::new();
        for (r, names_fns) in &mut structure_names_fns {
            let mut vals = Vec::new();
            let mut name_types: BTreeMap<Label, Rc<Type>> = BTreeMap::new();
            for (n, f) in names_fns {
                let t = &fn_map.get(f).unwrap().0;
                if matches!(t.unqualified_quick(), Type::Fn(_, _)) {
                    vals.push(Val::Fn(*f));
                } else if let Some((_t, Impl::E0(eager0))) = fn_map.get(f) {
                    // Built-in is a constant such as Int.maxInt.
                    vals.push(eager0.apply());
                } else if let Some((_t, Impl::EF0(_))) = fn_map.get(f) {
                    // Built-in is a session-bound value (e.g.
                    // `Sys.file`). The actual value cannot be
                    // computed here without an `EvalEnv`; store a
                    // placeholder so the `Sys` structure record
                    // builds cleanly. Direct identifier references
                    // (the global `file`) take the
                    // `Code::NativeF0` fast path; explicit
                    // `Sys.file` selection retrieves this placeholder
                    // and would need further plumbing to dispatch
                    // through the session.
                    vals.push(Val::Fn(*f));
                } else {
                    panic!("missing implementation for {:?}", f);
                }
                name_types.insert(Label::String(n.clone()), Rc::clone(t));
            }
            let t = intern(Type::Record(false, name_types.clone()));
            structure_map.insert(*r, (t, Val::List(Rc::new(vals))));
        }

        // Inject the `scott` sample database. It is a structure (record)
        // with fields `bonuses`, `depts`, `emps`, `salgrades`, each a
        // bag of records.
        let (scott_type, scott_val) = build_scott();
        // A plan names each of its relations rather than writing out
        // the rows the inliner puts in place of the name.
        if let (Type::Record(_, fields), Val::List(values)) =
            (&scott_type, &scott_val)
        {
            for ((label, t), v) in fields.iter().zip(values.iter()) {
                register_relation(&format!("#{} scott", label), t.clone(), v);
            }
        }
        structure_map
            .insert(BuiltInRecord::Scott, (intern(scott_type), scott_val));

        for r in BuiltInRecord::iter() {
            let name = r.get_str("name").expect("name");
            name_to_built_in.insert(name.to_string(), BuiltIn::Record(r));
        }

        // Populate the throws sets from the `throws` strum prop on
        // each BuiltInFunction. Used by EagerF1/EagerF2::is_throwing.
        let mut eager_f1_throws = HashSet::new();
        let mut eager_f2_throws = HashSet::new();
        for (f, (_t, impl_)) in &fn_map {
            if f.throws_name().is_some() {
                match impl_ {
                    Impl::EF1(v) => {
                        eager_f1_throws.insert(*v);
                    }
                    Impl::EF2(v) => {
                        eager_f2_throws.insert(*v);
                    }
                    _ => {}
                }
            }
        }

        Lib {
            fn_map,
            structure_map,
            name_to_built_in,
            eager_f1_throws,
            eager_f2_throws,
            pool,
        }
    }
}

/// Builds the `scott` sample database value: a record with `bonuses`,
/// `depts`, `emps`, and `salgrades` fields, each a `bag` of records.
/// The data is the standard Oracle "scott" schema (14 employees, 4
/// departments, 5 salary grades).
#[allow(clippy::too_many_lines)]
fn build_scott() -> (Type, Val) {
    use Label::String as S;

    // The money columns are DECIMAL in the foreign source, so they are
    // `decimal` here; the values are written as they read.
    let dec = |x: f32| -> Val {
        Val::Decimal(
            decimal::parse_exact(&format!("{x}")).expect("decimal literal"),
        )
    };

    // Schema for one row of `bonuses`: {comm:decimal, ename:string, job:string,
    // sal:decimal}
    let bonus_fields: BTreeMap<Label, Rc<Type>> = [
        (
            S("comm".to_string()),
            Rc::new(Type::Data("decimal".to_string(), vec![])),
        ),
        (
            S("ename".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        ),
        (
            S("job".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        ),
        (
            S("sal".to_string()),
            Rc::new(Type::Data("decimal".to_string(), vec![])),
        ),
    ]
    .into_iter()
    .collect();
    let bonus_row_type = Type::Record(false, bonus_fields);

    // Schema for one row of `depts`: {deptno:int, dname:string, loc:string}
    let dept_fields: BTreeMap<Label, Rc<Type>> = [
        (
            S("deptno".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::Int)),
        ),
        (
            S("dname".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        ),
        (
            S("loc".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        ),
    ]
    .into_iter()
    .collect();
    let dept_row_type = Type::Record(false, dept_fields);
    // depts data: 4 rows. Each row is alphabetical by field name:
    // deptno, dname, loc.
    let dept = |deptno: i32, dname: &str, loc: &str| -> Val {
        Val::List(Rc::new(vec![
            Val::Int(deptno),
            Val::String((dname.to_string()).into()),
            Val::String((loc.to_string()).into()),
        ]))
    };
    let depts = Val::List(Rc::new(vec![
        dept(10, "ACCOUNTING", "NEW YORK"),
        dept(20, "RESEARCH", "DALLAS"),
        dept(30, "SALES", "CHICAGO"),
        dept(40, "OPERATIONS", "BOSTON"),
    ]));

    // Schema for one row of `emps`: {comm:decimal option, deptno:int,
    // empno:int, ename:string, hiredate:string, job:string,
    // mgr:int option, sal:decimal}. `comm` and `mgr` are the two columns
    // that contain nulls in the SQL `scott` database, so morel-java
    // reads them as `option`; this dataset is a literal and has no
    // nulls, but it must present the same schema.
    let opt = |t: PrimitiveType| -> Rc<Type> {
        Rc::new(Type::Named(
            vec![Rc::new(Type::Primitive(t))],
            "option".to_string(),
        ))
    };
    let emp_fields: BTreeMap<Label, Rc<Type>> = [
        (
            S("comm".to_string()),
            Rc::new(Type::Named(
                vec![Rc::new(Type::Data("decimal".to_string(), vec![]))],
                "option".to_string(),
            )),
        ),
        (
            S("deptno".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::Int)),
        ),
        (
            S("empno".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::Int)),
        ),
        (
            S("ename".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        ),
        (
            S("hiredate".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        ),
        (
            S("job".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::String)),
        ),
        (S("mgr".to_string()), opt(PrimitiveType::Int)),
        (
            S("sal".to_string()),
            Rc::new(Type::Data("decimal".to_string(), vec![])),
        ),
    ]
    .into_iter()
    .collect();
    let emp_row_type = Type::Record(false, emp_fields);
    // emps data: 14 rows. Each row is alphabetical by field name:
    // comm, deptno, empno, ename, hiredate, job, mgr, sal.
    #[allow(clippy::too_many_arguments)]
    let emp = |comm: Option<f32>,
               deptno: i32,
               empno: i32,
               ename: &str,
               hiredate: &str,
               job: &str,
               mgr: Option<i32>,
               sal: f32|
     -> Val {
        // NONE is Val::Unit; SOME v is Val::Some(v).
        let some = |v: Val| Val::Some(Box::new(v));
        Val::List(Rc::new(vec![
            comm.map_or(Val::Unit, |c| some(dec(c))),
            Val::Int(deptno),
            Val::Int(empno),
            Val::String((ename.to_string()).into()),
            Val::String((hiredate.to_string()).into()),
            Val::String((job.to_string()).into()),
            mgr.map_or(Val::Unit, |m| some(Val::Int(m))),
            dec(sal),
        ]))
    };
    let emps = Val::List(Rc::new(vec![
        emp(
            None,
            20,
            7369,
            "SMITH",
            "1980-12-17",
            "CLERK",
            Some(7902),
            800.0,
        ),
        emp(
            Some(300.0),
            30,
            7499,
            "ALLEN",
            "1981-02-20",
            "SALESMAN",
            Some(7698),
            1600.0,
        ),
        emp(
            Some(500.0),
            30,
            7521,
            "WARD",
            "1981-02-22",
            "SALESMAN",
            Some(7698),
            1250.0,
        ),
        emp(
            None,
            20,
            7566,
            "JONES",
            "1981-02-04",
            "MANAGER",
            Some(7839),
            2975.0,
        ),
        emp(
            Some(1400.0),
            30,
            7654,
            "MARTIN",
            "1981-09-28",
            "SALESMAN",
            Some(7698),
            1250.0,
        ),
        emp(
            None,
            30,
            7698,
            "BLAKE",
            "1981-01-05",
            "MANAGER",
            Some(7839),
            2850.0,
        ),
        emp(
            None,
            10,
            7782,
            "CLARK",
            "1981-06-09",
            "MANAGER",
            Some(7839),
            2450.0,
        ),
        emp(
            None,
            20,
            7788,
            "SCOTT",
            "1987-04-19",
            "ANALYST",
            Some(7566),
            3000.0,
        ),
        emp(
            None,
            10,
            7839,
            "KING",
            "1981-11-17",
            "PRESIDENT",
            None,
            5000.0,
        ),
        emp(
            Some(0.0),
            30,
            7844,
            "TURNER",
            "1981-09-08",
            "SALESMAN",
            Some(7698),
            1500.0,
        ),
        emp(
            None,
            20,
            7876,
            "ADAMS",
            "1987-05-23",
            "CLERK",
            Some(7788),
            1100.0,
        ),
        emp(
            None,
            30,
            7900,
            "JAMES",
            "1981-12-03",
            "CLERK",
            Some(7698),
            950.0,
        ),
        emp(
            None,
            20,
            7902,
            "FORD",
            "1981-12-03",
            "ANALYST",
            Some(7566),
            3000.0,
        ),
        emp(
            None,
            10,
            7934,
            "MILLER",
            "1982-01-23",
            "CLERK",
            Some(7782),
            1300.0,
        ),
    ]));

    // Schema for one row of `salgrades`: {grade:int, hisal:decimal, losal:decimal}
    let salgrade_fields: BTreeMap<Label, Rc<Type>> = [
        (
            S("grade".to_string()),
            Rc::new(Type::Primitive(PrimitiveType::Int)),
        ),
        (
            S("hisal".to_string()),
            Rc::new(Type::Data("decimal".to_string(), vec![])),
        ),
        (
            S("losal".to_string()),
            Rc::new(Type::Data("decimal".to_string(), vec![])),
        ),
    ]
    .into_iter()
    .collect();
    let salgrade_row_type = Type::Record(false, salgrade_fields);
    let salgrade = |grade: i32, hisal: f32, losal: f32| -> Val {
        Val::List(Rc::new(vec![Val::Int(grade), dec(hisal), dec(losal)]))
    };
    let salgrades = Val::List(Rc::new(vec![
        salgrade(1, 1200.0, 700.0),
        salgrade(2, 1400.0, 1201.0),
        salgrade(3, 2000.0, 1401.0),
        salgrade(4, 3000.0, 2001.0),
        salgrade(5, 9999.0, 3001.0),
    ]));

    // The outer record. Field order must be alphabetical: bonuses, depts,
    // emps, salgrades.
    let scott_fields: BTreeMap<Label, Rc<Type>> = [
        (
            S("bonuses".to_string()),
            Rc::new(Type::Bag(Rc::new(bonus_row_type))),
        ),
        (
            S("depts".to_string()),
            Rc::new(Type::Bag(Rc::new(dept_row_type))),
        ),
        (
            S("emps".to_string()),
            Rc::new(Type::Bag(Rc::new(emp_row_type))),
        ),
        (
            S("salgrades".to_string()),
            Rc::new(Type::Bag(Rc::new(salgrade_row_type))),
        ),
    ]
    .into_iter()
    .collect();
    let scott_type = Type::Record(false, scott_fields);
    // Each table is a foreign relation, as in morel-java: it behaves as
    // its rows, but prints as `<relation>`.
    let relation = |rows: Val| -> Val {
        let rows = rows.expect_list().to_vec();
        Val::Relation(Rc::new(Relation::new(move || rows.clone())))
    };
    let scott_val = Val::List(Rc::new(vec![
        relation(Val::List(Rc::new(vec![]))), // bonuses (empty bag)
        relation(depts),
        relation(emps),
        relation(salgrades),
    ]));
    (scott_type, scott_val)
}

/// Wraps the result of a decimal operation, raising `Overflow` where
/// the value is too large to represent.
fn decimal_result(
    d: Option<decimal::Decimal>,
    span: &Span,
) -> Result<Val, MorelError> {
    match d {
        Some(d) => Ok(Val::Decimal(d)),
        None => Err(MorelError::Runtime(BuiltInExn::Overflow, span.clone())),
    }
}

/// `Decimal./` and `Decimal.rem`: `Div` if the divisor is zero,
/// `Overflow` if the result is too large.
fn decimal_div(
    a: &decimal::Decimal,
    b: &decimal::Decimal,
    remainder: bool,
    span: &Span,
) -> Result<Val, MorelError> {
    let r = if remainder {
        decimal::rem(a, b)
    } else {
        decimal::div(a, b)
    };
    match r {
        Err(()) => Err(MorelError::Runtime(BuiltInExn::Div, span.clone())),
        Ok(d) => decimal_result(d, span),
    }
}

/// Rounds a decimal to an int, raising `Overflow` if it does not fit.
fn decimal_to_int(
    d: &decimal::Decimal,
    mode: decimal::RoundMode,
    span: &Span,
) -> Result<Val, MorelError> {
    match d.round_to_int(mode).to_i32() {
        Some(n) => Ok(Val::Int(n)),
        None => Err(MorelError::Runtime(BuiltInExn::Overflow, span.clone())),
    }
}

/// Sums a list of decimals, raising `Overflow` if the total is too
/// large. The sum is exact and rounded once, at the end.
fn decimal_sum_val(items: &[Val], span: &Span) -> Result<Val, MorelError> {
    let values: Vec<decimal::Decimal> =
        items.iter().map(|v| v.expect_decimal().clone()).collect();
    match decimal::sum(&values) {
        Some(d) => Ok(Val::Decimal(d)),
        None => Err(MorelError::Runtime(BuiltInExn::Overflow, span.clone())),
    }
}
