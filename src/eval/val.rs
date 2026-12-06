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

use crate::compile::core::inlined;
use crate::compile::library::BuiltInFunction;
use crate::compile::lindig::Doc;
use crate::compile::span::Span;
use crate::compile::types::Type;
use crate::eval::code::{
    Code, EvalEnv, Frame as CodeFrame, Frame, Impl, LIBRARY,
};
use crate::eval::date;
use crate::eval::decimal::Decimal;
use crate::eval::file;
use crate::eval::frame::FrameDef;
use crate::eval::order::Order;
use crate::eval::real::Real;
use crate::shell::kernel::MorelError;
use crate::syntax::parser;
use std::cell::OnceCell;
use std::fmt::{self, Display, Formatter};
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::{Arc, Mutex, Weak};

// The runtime tag stored in `Val::Constructor(tag, _)` for a
// built-in constructor is the `BuiltInFunction` enum's `#[repr(u16)]`
// discriminant — unique across all built-in constructors. Callers
// match against `tag as u16` so the consts below (one per
// dispatched built-in constructor) can be used directly as match
// arms; `BuiltInFunction::runtime_tag()` returns the same value at
// runtime.
//
// User-declared datatype values also use `Val::Constructor`, but
// their tag is the 0-based position within the user's datatype
// declaration. Built-in and user-defined tags share a single
// `usize` field but never collide at runtime because pattern
// matching is type-bounded: the type at the match site decides
// which set of constructors a tag refers to.

/// Runtime tag of the sole `descending` constructor.
// lint: sort until 'pub enum' where '##pub const '
pub const DESCENDING_DESC: usize = BuiltInFunction::DescendingDesc as usize;

/// Runtime tags of the four `StringCvt.radix` constructors.
pub const RADIX_BIN: usize = BuiltInFunction::StringCvtRadixBin as usize;
pub const RADIX_DEC: usize = BuiltInFunction::StringCvtRadixDec as usize;
pub const RADIX_HEX: usize = BuiltInFunction::StringCvtRadixHex as usize;
pub const RADIX_OCT: usize = BuiltInFunction::StringCvtRadixOct as usize;

/// Runtime tags of the ten `range` constructors, interleaved with the
/// synthetic single-constructor wrappers for `continuous_set` and
/// `discrete_set`.
pub const RANGE_ALL: usize = BuiltInFunction::RangeAll as usize;
pub const RANGE_AT_LEAST: usize = BuiltInFunction::RangeAtLeast as usize;
pub const RANGE_AT_MOST: usize = BuiltInFunction::RangeAtMost as usize;
pub const RANGE_CLOSED: usize = BuiltInFunction::RangeClosed as usize;
pub const RANGE_CLOSED_OPEN: usize = BuiltInFunction::RangeClosedOpen as usize;
pub const RANGE_CONTINUOUS_SET: usize =
    BuiltInFunction::RangeContinuousSet as usize;
pub const RANGE_DISCRETE_SET: usize =
    BuiltInFunction::RangeDiscreteSet as usize;
pub const RANGE_GREATER_THAN: usize =
    BuiltInFunction::RangeGreaterThan as usize;
pub const RANGE_LESS_THAN: usize = BuiltInFunction::RangeLessThan as usize;
pub const RANGE_OPEN: usize = BuiltInFunction::RangeOpen as usize;
pub const RANGE_OPEN_CLOSED: usize = BuiltInFunction::RangeOpenClosed as usize;
pub const RANGE_POINT: usize = BuiltInFunction::RangePoint as usize;

/// Runtime tags of the four `StringCvt.realfmt` constructors.
pub const REALFMT_EXACT: usize =
    BuiltInFunction::StringCvtRealfmtExact as usize;
pub const REALFMT_FIX: usize = BuiltInFunction::StringCvtRealfmtFix as usize;
pub const REALFMT_GEN: usize = BuiltInFunction::StringCvtRealfmtGen as usize;
pub const REALFMT_SCI: usize = BuiltInFunction::StringCvtRealfmtSci as usize;

/// Runtime value.
///
/// The [Val::Typed] variant annotates a value with its name and type for
/// pretty-printing a `val name = value : type` binding.
///
/// Passing [Val] by value is OK because it is small.
/// We box the arguments to [Val::Typed] to keep it small.
#[derive(Clone, Debug)]
#[allow(clippy::needless_pass_by_value)]
pub enum Val {
    Unit,
    Bool(bool),
    Char(char),
    Int(i32),
    Order(Order),
    Real(f32),
    String(Rc<str>),
    /// `Word(bits)` represents Standard ML's unsigned 64-bit `word` type.
    /// Printed in hexadecimal, e.g. `0wxFF`.
    Word(u64),
    /// `Time(nanoseconds)` represents a `time` value as a 64-bit signed
    /// nanosecond count from the Unix epoch (or as a duration).
    Time(i64),
    /// `Date(utc_nanos, offset_secs)` represents a `date` value: an
    /// instant (UTC nanoseconds since the Unix epoch) plus a local
    /// timezone offset in seconds east of UTC. Field accessors like
    /// `Date.year` use the local broken-down time (`utc_nanos +
    /// offset_secs * 1e9`).
    Date(i64, i32),
    /// `Decimal(d)` represents a `decimal` value: exact decimal
    /// floating point in the IEEE 754-2008 decimal128 format.
    Decimal(Decimal),
    List(Rc<Vec<Val>>),
    /// Built-in function.
    Fn(BuiltInFunction),

    /// A function written in Rust and made at run time, closing over
    /// data the caller supplies -- the reader that
    /// `StringCvt.scanString` hands its scanner, for one. A built-in
    /// cannot serve: it is chosen at compile time and closes over
    /// nothing.
    NativeFn(Rc<NativeFn>),

    /// `Some(v)` represents the `Option` value `SOME v`. (The other `Option`
    /// value, `NONE`, is represented as [Val::Unit].)
    Some(Box<Val>),

    /// `Inl(v)` represents the `Either` value `INL v`.
    Inl(Box<Val>),

    /// `Inr(v)` represents the `Either` value `INR v`.
    Inr(Box<Val>),

    /// `Variant(type, value)` represents an instance of the built-in
    /// `variant` datatype: a value of any Morel type, tagged at runtime
    /// with its inner type. Constructed by the `Variant.UNIT`, `INT`,
    /// `STRING`, `LIST`, etc. functions.
    Variant(Box<(Type, Val)>),

    /// `Constructor(tag, v)` represents a datatype constructor
    /// application. For user-declared datatypes `tag` is the 0-based
    /// position within the datatype's constructor list (used for
    /// comparison ordering). For built-in datatypes `tag` is the
    /// matching `BuiltInFunction`'s enum discriminant; the two
    /// schemes share this field but never collide at runtime because
    /// pattern matching is type-bounded. Nullary constructors carry
    /// `Val::Unit`. For example, `Y 0` of
    /// `datatype foo = X | Y of int` becomes
    /// `Constructor(1, Box::new(Int(0)))`.
    Constructor(usize, Box<Val>),

    /// Wrapper that indicates that a value should be printed with its name
    /// and type.
    ///
    /// For example:
    ///
    /// ```sml
    /// val name = value : type
    /// ```
    Typed(Box<(String, Val, Type)>),

    /// A constant piece of code. TODO This is a short-term way of representing
    /// user-defined functions. Long-term, they should be handled by inlining.
    Code(Arc<Code>),

    /// A closure: a function that has captured variables from its
    /// definition site. Evaluated similarly to `Code::Fn` except that
    /// the frame is pre-populated with the captured values. Wrapped in
    /// `Arc<ClosureData>` so that a closure can refer to itself
    /// (through `Val::ClosureWeak`) without leaking memory — the
    /// self-reference is a `Weak`, and the closure is reaped when no
    /// strong reference remains.
    Closure(Arc<ClosureData>),

    /// Weak self-reference inside a closure's `bound_vals`. Set up by
    /// `Code::CreateClosure` for a closure-bound recursive `fun` that
    /// references itself; upgraded back to `Val::Closure` on access.
    /// Never observed outside the closure that owns the `Arc<ClosureData>`
    /// it points into.
    ClosureWeak(Weak<ClosureData>),

    /// Indirection for an as-yet-unevaluated mutually-recursive
    /// binding. Used by inner-let `Decl::RecVal` with multiple
    /// `and`-bindings, where each closure's cross-references to its
    /// siblings need to be resolved *after* every closure has been
    /// constructed. The cell is allocated empty, captured by each
    /// closure that references the corresponding name, then filled
    /// once the closure for that name has been created. Apply,
    /// dispatch, and other consumers transparently read the cell.
    /// Same-rec-group closures form a reference cycle through the
    /// cells; the cycle is leaked (one rec group per let-rec
    /// activation), which is acceptable for the test/script use case.
    RecCell(Arc<Mutex<Val>>),

    /// A live progressive file-system value (a directory or a parsed
    /// data file). Carries an `Rc<File>` so that progressive
    /// expansion in one place is visible everywhere it's referenced.
    /// The associated type lives in the record-typed field of the
    /// parent value's progressive record, expanded on demand by the
    /// type-resolver. See [`crate::eval::file::File`].
    File(Rc<file::File>),

    /// A foreign relation: a collection whose rows come from outside the
    /// session, such as a table of the `foodmart` data set. It behaves as
    /// its rows everywhere, but prints as `<relation>`, and its rows are
    /// read the first time they are needed.
    Relation(Rc<Relation>),

    /// A pretty-printer document, the value of the abstract `PP.doc`
    /// type. Built by the `PP` structure's combinators and laid out by
    /// `PP.render`. Wrapped in `Rc` for cheap cloning; compared by
    /// pointer identity (documents have no structural equality).
    Doc(Rc<Doc>),

    /// Sentinel returned by [`Code::TailApply`] from a tail-position
    /// function call. The trampoline in `Frame::create_bind_and_eval`
    /// (and `Frame::create_and_eval`) bounces on this so that
    /// tail-recursive calls execute in O(1) Rust stack space. Other
    /// consumers should never observe this variant.
    TailCall(Box<Val>, Box<Val>),
}

/// The data inside a [`Val::Closure`]. Boxed in an `Arc` so that the
/// closure can hold a [`Weak`] reference to itself for self-recursion.
#[derive(Clone, Debug)]
pub struct ClosureData {
    pub frame_def: Arc<FrameDef>,
    pub matches: Arc<[(Code, Code)]>,
    pub bound_vals: Vec<Val>,
    pub no_match: Option<MorelError>,
}

impl PartialEq for ClosureData {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.frame_def, &other.frame_def)
            && self.bound_vals == other.bound_vals
    }
}

// REVIEW Should we use `Into` or `From` traits?
/// Whether two reals are equal, as Java's `Float.equals` decides and
/// morel-java's `=` does: when they have the same bits, so `~0.0` is not
/// `0.0`, or are both `nan`, so a `nan` equals itself, and `distinct` and
/// `group` collapse duplicates of it.
pub fn real_eq(a: f32, b: f32) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

/// The rows of a [`Val::Relation`], read the first time they are
/// needed and kept.
pub struct Relation {
    rows: OnceCell<Rc<Vec<Val>>>,
    load: Box<dyn Fn() -> Vec<Val>>,
}

impl Relation {
    /// Creates a relation whose rows `load` returns.
    // Used by the script tests, which bind data sets; the binary does not.
    #[allow(dead_code)]
    pub fn new(load: impl Fn() -> Vec<Val> + 'static) -> Self {
        Self {
            rows: OnceCell::new(),
            load: Box::new(load),
        }
    }

    /// Returns the rows, reading them if this is the first time.
    pub fn rows(&self) -> &Rc<Vec<Val>> {
        self.rows.get_or_init(|| Rc::new((self.load)()))
    }
}

impl fmt::Debug for Relation {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "<relation>")
    }
}

impl Val {
    /// Returns the `slot`th field if this value is a list.
    /// (Instances of tuple and record types are represented as lists.)
    pub(crate) fn get_field(&self, slot: usize) -> Option<&Val> {
        match self {
            Val::List(l) => Some(&l[slot]),
            _ => None,
        }
    }

    /// Creates a new Typed value with the given name, value, and type.
    pub fn new_typed(name: &str, value: Val, type_: &Type) -> Self {
        Val::Typed(Box::new((name.to_string(), value, type_.clone())))
    }

    pub(crate) fn expect_bool(&self) -> bool {
        match &self {
            Val::Bool(b) => *b,
            _ => panic!("Not a bool"),
        }
    }

    pub(crate) fn expect_code(&self) -> Arc<Code> {
        match self {
            Val::Code(c) => c.clone(),
            _ => panic!("Expected code"),
        }
    }

    pub(crate) fn expect_int(&self) -> i32 {
        match self {
            Val::Int(i) => *i,
            _ => panic!("Expected int"),
        }
    }

    pub(crate) fn expect_order(&self) -> Order {
        match self {
            Val::Order(i) => i.clone(),
            _ => panic!("Expected order"),
        }
    }

    pub(crate) fn expect_real(&self) -> f32 {
        match self {
            Val::Real(r) => *r,
            _ => panic!("Expected real"),
        }
    }

    pub(crate) fn expect_word(&self) -> u64 {
        match self {
            Val::Word(w) => *w,
            _ => panic!("Expected word"),
        }
    }

    pub(crate) fn expect_list(&self) -> &[Val] {
        match self {
            Val::List(list) => list,
            Val::Relation(relation) => relation.rows(),
            _ => panic!("Expected list"),
        }
    }

    pub(crate) fn expect_string(&self) -> &str {
        match self {
            Val::String(s) => s,
            _ => panic!("Expected string"),
        }
    }

    pub(crate) fn expect_char(&self) -> char {
        match self {
            Val::Char(c) => *c,
            _ => panic!("Expected char"),
        }
    }

    /// Returns the pretty-printer document inside a [`Val::Doc`].
    pub(crate) fn expect_doc(&self) -> Doc {
        match self {
            Val::Doc(d) => (**d).clone(),
            _ => panic!("Expected doc"),
        }
    }

    /// Extracts a list of [`Doc`]s from a `Val::List` of [`Val::Doc`]s.
    pub(crate) fn expect_doc_list(&self) -> Vec<Doc> {
        self.expect_list().iter().map(Val::expect_doc).collect()
    }

    pub(crate) fn expect_time(&self) -> i64 {
        match self {
            Val::Time(t) => *t,
            _ => panic!("Expected time"),
        }
    }

    pub(crate) fn expect_date(&self) -> (i64, i32) {
        match self {
            Val::Date(t, o) => (*t, *o),
            _ => panic!("Expected date"),
        }
    }

    /// The decimal this value holds.
    pub(crate) fn expect_decimal(&self) -> &Decimal {
        match self {
            Val::Decimal(d) => d,
            _ => panic!("Expected decimal"),
        }
    }

    pub(crate) fn maybe_bool(&self) -> Option<bool> {
        match self {
            Val::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub(crate) fn maybe_int(&self) -> Option<i32> {
        match self {
            Val::Int(i) => Some(*i),
            _ => None,
        }
    }

    pub(crate) fn maybe_string(&self) -> Option<String> {
        match self {
            Val::String(s) => Some(s.to_string()),
            _ => None,
        }
    }

    /// Applies this value as a function to a single argument.
    /// Handles Val::Code, Val::Closure, and Val::Fn (built-in functions).
    ///
    /// May return a [`Val::TailCall`] sentinel if the called body is in
    /// tail position. The trampoline in [`Frame::create_and_eval`] /
    /// [`Frame::create_bind_and_eval`] catches sentinels at the top of
    /// each closure activation, so that tail-recursive calls execute in
    /// O(1) Rust stack space.
    pub(crate) fn apply_f1(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
        arg: &Val,
    ) -> Result<Val, MorelError> {
        match self {
            Val::NativeFn(native) => Ok(native.apply(arg)),
            Val::Code(code) => code.eval_f1(r, f, arg),
            Val::Closure(data) => CodeFrame::create_bind_and_eval(
                &data.frame_def,
                &data.matches,
                &data.bound_vals,
                data.no_match.as_ref(),
                r,
                arg,
            ),
            Val::ClosureWeak(weak) => {
                let arc = weak
                    .upgrade()
                    .expect("self-referential closure already dropped");
                Val::Closure(arc).apply_f1(r, f, arg)
            }
            Val::RecCell(cell) => {
                let v = cell.lock().unwrap().clone();
                v.apply_f1(r, f, arg)
            }
            Val::Fn(built_in_fn) => {
                let impl_ = LIBRARY.with(|lib| lib.fn_impl(*built_in_fn));
                match &impl_ {
                    // A polymorphic operator used as a value, such as
                    // `op <` passed to `List.map`. Mirrors
                    // `Code::NativeCustom`: a unary one takes its
                    // argument as is, a binary one takes a pair.
                    Impl::Custom(custom) => {
                        use crate::eval::code::Custom;
                        if matches!(custom, Custom::GAbs | Custom::GNegate) {
                            Ok(custom.apply(arg.clone(), Val::Unit))
                        } else if let Val::List(args) = arg
                            && args.len() == 2
                        {
                            Ok(custom.apply(args[0].clone(), args[1].clone()))
                        } else {
                            panic!("Expected pair argument for {:?}", custom)
                        }
                    }
                    Impl::E1(eager1) => Ok(eager1.apply(arg.clone())),
                    Impl::EF1(eagerf1) => {
                        eagerf1.apply(r, f, arg.clone(), None)
                    }
                    // A binary operator that may raise, such as
                    // `Decimal.+` passed as `op +` to `List.foldl`,
                    // takes a pair.
                    Impl::EF2(eagerf2) => match arg {
                        Val::List(args) if args.len() == 2 => eagerf2.apply(
                            r,
                            f,
                            args[0].clone(),
                            args[1].clone(),
                            // A value has no position of its own.
                            Some(&Span::new("")),
                        ),
                        _ => panic!("Expected pair argument for {:?}", eagerf2),
                    },
                    Impl::E2(eager2) => {
                        // Binary operators take a tuple as a single argument
                        if let Val::List(args) = arg {
                            if args.len() == 2 {
                                Ok(eager2
                                    .apply(args[0].clone(), args[1].clone()))
                            } else {
                                panic!(
                                    "Expected tuple with 2 elements, got {}",
                                    args.len()
                                )
                            }
                        } else {
                            panic!(
                                "Expected tuple argument for binary operator"
                            )
                        }
                    }
                    _ => panic!(
                        "Expected function with 1 argument, got {:?}",
                        impl_
                    ),
                }
            }
            _ => panic!("Expected code, closure, or fn, got {:?}", self),
        }
    }
}

impl Display for Val {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match &self {
            // lint: sort until '#}' where '##Val::'
            Val::Bool(b) => write!(f, "{}", b),
            Val::Char(c) => {
                write!(f, "#\"{}\"", parser::string_to_string(&c.to_string()))
            }
            Val::Closure(..) | Val::Code(_) | Val::NativeFn(_) => {
                write!(f, "fn")
            }
            Val::ClosureWeak(_) => write!(f, "fn"),
            Val::Constructor(ordinal, v) => {
                if **v == Val::Unit {
                    write!(f, "#{}", ordinal)
                } else {
                    write!(f, "#{} {}", ordinal, v)
                }
            }
            Val::Date(d, o) => write!(f, "{}", date::format_iso(*d, *o)),
            Val::Decimal(d) => write!(f, "{}", d),
            Val::Doc(_) => write!(f, "-"),
            Val::File(file) => write!(f, "{}", file::display_file(file)),
            Val::Fn(func) => {
                // Written as morel-java's unparser writes a built-in: a
                // name of its own in the default namespace bare, `abs`
                // or `count`, because that is how the resolver found it;
                // a constructor (`SOME`, `LESS`) bare for the same
                // reason; and any other structure member in
                // record-selector form, `#size String` or `#toString
                // Int`, because in core a call like `String.size x` is
                // `#size String x`.
                // After inlining, morel-java holds the structure member
                // a global name resolved to, and writes it as one:
                // `#length List` where it wrote `length` before.
                let name = func.plan_name();
                if (func.is_global() && !(inlined() && func.parent().is_some()))
                    || func.is_constructor()
                {
                    write!(f, "{}", name)
                } else if let Some(p) = func.package() {
                    write!(f, "{} {}", parser::selector_text(name), p)
                } else {
                    write!(f, "{}", name)
                }
            }
            Val::Inl(v) => write!(f, "INL {}", v),
            Val::Inr(v) => write!(f, "INR {}", v),
            Val::Int(i) => {
                if *i < 0 {
                    let s = i.to_string();
                    write!(f, "{}", s.replace("-", "~"))
                } else {
                    write!(f, "{}", i)
                }
            }
            Val::List(l) => {
                let mut first = true;
                write!(f, "[")?;
                for v in l.iter() {
                    if first {
                        first = false;
                    } else {
                        write!(f, ",")?;
                    }
                    v.fmt(f)?;
                }
                write!(f, "]")
            }
            Val::Order(o) => write!(f, "{}", o.name()),
            Val::Real(r) => {
                // Use Real.toString to format real values
                write!(f, "{}", Real::to_string(*r))
            }
            Val::RecCell(_) => write!(f, "fn"),
            Val::Relation(_) => write!(f, "<relation>"),
            Val::Some(v) => write!(f, "SOME {}", v),
            Val::String(s) => write!(f, "\"{}\"", parser::string_to_string(s)),
            Val::Time(t) => {
                // Format as decimal seconds with 3 fractional digits.
                let neg = *t < 0;
                let abs = t.unsigned_abs();
                let secs = abs / 1_000_000_000;
                let millis = (abs % 1_000_000_000) / 1_000_000;
                if neg {
                    write!(f, "~{}.{:03}", secs, millis)
                } else {
                    write!(f, "{}.{:03}", secs, millis)
                }
            }
            Val::Unit => write!(f, "()"),
            Val::Word(w) => write!(f, "0wx{:X}", w),
            _ => write!(f, "{:?}", self),
        }
    }
}

// Implement Eq for Val (needed for HashMap keys)
/// A function written in Rust that a Morel program can apply. See
/// [`Val::NativeFn`].
pub struct NativeFn {
    /// What to call it in a plan or an error message.
    name: &'static str,
    f: Box<dyn Fn(&Val) -> Val>,
}

impl NativeFn {
    pub(crate) fn new(
        name: &'static str,
        f: impl Fn(&Val) -> Val + 'static,
    ) -> Self {
        NativeFn {
            name,
            f: Box::new(f),
        }
    }

    pub(crate) fn apply(&self, arg: &Val) -> Val {
        (self.f)(arg)
    }
}

impl fmt::Debug for NativeFn {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "NativeFn({})", self.name)
    }
}

impl PartialEq for Val {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Val::Unit, Val::Unit) => true,
            (Val::Bool(a), Val::Bool(b)) => a == b,
            (Val::Char(a), Val::Char(b)) => a == b,
            (Val::Decimal(a), Val::Decimal(b)) => a == b,
            // Two dates are equal if they are the same instant, whatever
            // offset each is written in.
            (Val::Date(a, _), Val::Date(b, _)) => a == b,
            (Val::Time(a), Val::Time(b)) => a == b,
            (Val::Int(a), Val::Int(b)) => a == b,
            (Val::Order(a), Val::Order(b)) => a == b,
            (Val::Real(a), Val::Real(b)) => real_eq(*a, *b),
            (Val::Word(a), Val::Word(b)) => a == b,
            (Val::String(a), Val::String(b)) => a == b,
            (Val::List(a), Val::List(b)) => a == b,
            (Val::Relation(a), Val::Relation(b)) => {
                Rc::ptr_eq(a, b) || a.rows() == b.rows()
            }
            (Val::Relation(a), Val::List(b))
            | (Val::List(b), Val::Relation(a)) => a.rows() == b,
            (Val::Fn(a), Val::Fn(b)) => a == b,
            (Val::Some(a), Val::Some(b)) => a == b,
            (Val::Inl(a), Val::Inl(b)) => a == b,
            (Val::Inr(a), Val::Inr(b)) => a == b,
            (Val::Variant(a), Val::Variant(b)) => a == b,
            (Val::Constructor(a, x), Val::Constructor(b, y)) => {
                a == b && x == y
            }
            (Val::Typed(a), Val::Typed(b)) => a == b,
            (Val::Code(a), Val::Code(b)) => Arc::ptr_eq(a, b),
            (Val::Closure(a), Val::Closure(b)) => Arc::ptr_eq(a, b),
            (Val::ClosureWeak(a), Val::ClosureWeak(b)) => Weak::ptr_eq(a, b),
            (Val::RecCell(a), Val::RecCell(b)) => Arc::ptr_eq(a, b),
            (Val::File(a), Val::File(b)) => Rc::ptr_eq(a, b),
            (Val::Doc(a), Val::Doc(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Eq for Val {}

// Implement Hash for Val (needed for HashMap keys)
impl Hash for Val {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Val::Unit => 0.hash(state),
            Val::Bool(b) => {
                1.hash(state);
                b.hash(state);
            }
            Val::Char(c) => {
                2.hash(state);
                c.hash(state);
            }
            Val::Int(i) => {
                3.hash(state);
                i.hash(state);
            }
            Val::Order(o) => {
                4.hash(state);
                o.hash(state);
            }
            Val::Real(f) => {
                // Hash floats using their bit representation, the same for
                // every `nan`, as `real_eq` makes them equal.
                5.hash(state);
                if f.is_nan() {
                    f32::NAN.to_bits().hash(state);
                } else {
                    f.to_bits().hash(state);
                }
            }
            Val::Word(w) => {
                24.hash(state);
                w.hash(state);
            }
            Val::String(s) => {
                6.hash(state);
                s.hash(state);
            }
            Val::Time(t) => {
                22.hash(state);
                t.hash(state);
            }
            // As equality, by instant only.
            Val::Date(d, _) => {
                23.hash(state);
                d.hash(state);
            }
            Val::Decimal(d) => {
                24.hash(state);
                d.hash(state);
            }
            Val::List(vs) => {
                7.hash(state);
                vs.hash(state);
            }
            // As a list of the same rows, which it equals.
            Val::Relation(relation) => {
                7.hash(state);
                relation.rows().hash(state);
            }
            Val::Fn(f) => {
                8.hash(state);
                (*f as usize).hash(state);
            }
            // NONE is represented as Val::Unit
            Val::Some(v) => {
                10.hash(state);
                v.hash(state);
            }
            Val::Inl(v) => {
                11.hash(state);
                v.hash(state);
            }
            Val::Inr(v) => {
                12.hash(state);
                v.hash(state);
            }
            Val::Variant(boxed) => {
                21.hash(state);
                // Hash only the value; the inner type is derivable from it.
                boxed.as_ref().1.hash(state);
            }
            Val::Constructor(ordinal, v) => {
                20.hash(state);
                ordinal.hash(state);
                v.hash(state);
            }
            Val::Typed(boxed) => {
                13.hash(state);
                let (name, val, _type) = boxed.as_ref();
                name.hash(state);
                val.hash(state);
                // Skip type for hashing
            }
            Val::Code(code) => {
                18.hash(state);
                // Hash the pointer address
                Arc::as_ptr(code).hash(state);
            }
            Val::NativeFn(native) => {
                24.hash(state);
                Rc::as_ptr(native).hash(state);
            }
            Val::Closure(data) => {
                19.hash(state);
                Arc::as_ptr(&data.frame_def).hash(state);
                data.matches.len().hash(state);
                data.bound_vals.hash(state);
            }
            Val::ClosureWeak(weak) => {
                20.hash(state);
                Weak::as_ptr(weak).hash(state);
            }
            Val::RecCell(cell) => {
                21.hash(state);
                Arc::as_ptr(cell).hash(state);
            }
            Val::TailCall(fn_, arg) => {
                22.hash(state);
                fn_.hash(state);
                arg.hash(state);
            }
            Val::File(file) => {
                23.hash(state);
                Rc::as_ptr(file).hash(state);
            }
            Val::Doc(doc) => {
                24.hash(state);
                Rc::as_ptr(doc).hash(state);
            }
        }
    }
}
