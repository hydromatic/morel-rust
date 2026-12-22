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

use crate::compile::types::{PrimitiveType, Type};
use crate::eval::code::{Impl, LIBRARY};
use crate::eval::val::Val;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use std::sync::LazyLock;
use strum::{EnumProperty, IntoEnumIterator};
use strum_macros::{EnumCount, EnumIter, EnumProperty, EnumString, FromRepr};

/// Looks up a built-in function by name.
pub fn name_to_fn(id: &str) -> Option<BuiltInFunction> {
    if let Some(BuiltIn::Fn(f)) = BY_NAME.get(id) {
        Some(*f)
    } else {
        None
    }
}

/// Looks up a built-in record by name.
pub fn name_to_rec(id: &str) -> Option<BuiltInRecord> {
    if let Some(BuiltIn::Record(f)) = BY_NAME.get(id) {
        Some(*f)
    } else {
        None
    }
}

/// List of built-in functions and operators.
/// Generally wrapped in a [crate::syntax::ast::LiteralKind].`Fn`.
///
/// The types are held as string properties (accessible via strum's
/// [EnumProperty]) and are parsed and converted to terms on demand. This is a
/// win when there are a lot of built-in operators.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[repr(u16)]
#[derive(EnumCount, EnumIter, EnumProperty, EnumString, FromRepr)]
pub enum BuiltInFunction {
    // lint: sort until '^}$' where '##[A-Z]'
    /// `bag` is a synonym for `Bag.fromList`
    #[strum(props(name = "bag", global = true))]
    #[strum(props(type = "forall 1 'a list -> 'a bag"))]
    Bag,
    #[strum(props(p = "Bag", name = "all"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a bag -> bool"))]
    BagAll,
    #[strum(props(p = "Bag", name = "app"))]
    #[strum(props(type = "forall 1 ('a -> unit) -> 'a bag -> unit"))]
    BagApp,
    #[strum(props(p = "Bag", name = "@"))]
    #[strum(props(type = "forall 1 'a bag * 'a bag -> 'a bag"))]
    BagAt,
    #[strum(props(p = "Bag", name = "concat"))]
    #[strum(props(type = "forall 1 'a bag list -> 'a bag"))]
    BagConcat,
    #[strum(props(p = "Bag", name = "drop", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a bag * int -> 'a bag"))]
    BagDrop,
    #[strum(props(p = "Bag", name = "exists"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a bag -> bool"))]
    BagExists,
    #[strum(props(p = "Bag", name = "filter"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a bag -> 'a bag"))]
    BagFilter,
    #[strum(props(p = "Bag", name = "find"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a bag -> 'a option"))]
    BagFind,
    #[strum(props(p = "Bag", name = "fold"))]
    #[strum(props(type = "forall 2 ('a * 'b -> 'b) -> 'b -> 'a bag -> 'b"))]
    BagFold,
    #[strum(props(p = "Bag", name = "fromList"))]
    #[strum(props(type = "forall 1 'a list -> 'a bag"))]
    BagFromList,
    #[strum(props(p = "Bag", name = "getItem"))]
    #[strum(props(type = "forall 1 'a bag -> ('a * 'a bag) option"))]
    BagGetItem,
    #[strum(props(p = "Bag", name = "hd", throws = "Empty"))]
    #[strum(props(type = "forall 1 'a bag -> 'a"))]
    BagHd,
    #[strum(props(p = "Bag", name = "length"))]
    #[strum(props(type = "forall 1 'a bag -> int"))]
    BagLength,
    #[strum(props(p = "Bag", name = "map"))]
    #[strum(props(type = "forall 2 ('a -> 'b) -> 'a bag -> 'b bag"))]
    BagMap,
    #[strum(props(p = "Bag", name = "mapPartial"))]
    #[strum(props(type = "forall 2 ('a -> 'b option) -> 'a bag -> 'b bag"))]
    BagMapPartial,
    #[strum(props(p = "Bag", name = "nil"))]
    #[strum(props(type = "forall 1 'a bag"))]
    BagNil,
    #[strum(props(p = "Bag", name = "nth", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a bag * int -> 'a"))]
    BagNth,
    #[strum(props(p = "Bag", name = "null"))]
    #[strum(props(type = "forall 1 'a bag -> bool"))]
    BagNull,
    #[strum(props(p = "Bag", name = "only", global = "only"))]
    #[strum(props(type = "forall 1 'a bag -> 'a", throws = "Empty"))]
    BagOnly,
    #[strum(props(p = "Bag", name = "partition"))]
    #[strum(props(
        type = "forall 1 ('a -> bool) -> 'a bag -> 'a bag * 'a bag"
    ))]
    BagPartition,
    #[strum(props(p = "Bag", name = "tabulate", throws = "Size"))]
    #[strum(props(type = "forall 1 int * (int -> 'a) -> 'a bag"))]
    BagTabulate,
    #[strum(props(p = "Bag", name = "take", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a bag * int -> 'a bag"))]
    BagTake,
    #[strum(props(p = "Bag", name = "tl", throws = "Empty"))]
    #[strum(props(type = "forall 1 'a bag -> 'a bag"))]
    BagTl,
    #[strum(props(p = "Bag", name = "toList"))]
    #[strum(props(type = "forall 1 'a bag -> 'a list"))]
    BagToList,
    #[strum(props(p = "Bool", name = "andalso"))]
    #[strum(props(type = "bool * bool -> bool"))]
    BoolAndAlso,
    #[strum(props(p = "Bool", name = "="))]
    #[strum(props(type = "bool * bool -> bool"))]
    BoolEq,
    #[strum(props(name = "false", type = "bool"))]
    #[strum(props(constructor_ordinal = "0"))]
    BoolFalse,
    #[strum(props(p = "Bool", name = "fromString"))]
    #[strum(props(type = "string -> bool option"))]
    BoolFromString,
    #[strum(props(p = "Bool", name = ">"))]
    #[strum(props(type = "bool * bool -> bool"))]
    BoolGt,
    #[strum(props(p = "Bool", name = "implies"))]
    #[strum(props(type = "bool * bool -> bool"))]
    BoolImplies,
    #[strum(props(p = "Bool", name = "<"))]
    #[strum(props(type = "bool * bool -> bool"))]
    BoolLt,
    #[strum(props(p = "Bool", name = "<>"))]
    #[strum(props(type = "bool * bool -> bool"))]
    BoolNe,
    #[strum(props(p = "Bool", name = "not", global = true))]
    #[strum(props(type = "bool -> bool"))]
    BoolNot,
    #[strum(props(p = "Bool", name = "orelse"))]
    #[strum(props(type = "bool * bool -> bool"))]
    BoolOrElse,
    #[strum(props(p = "Bool", name = "scan"))]
    #[strum(props(
        type = "forall 1 ('a -> (char * 'a) option) -> 'a -> (bool * 'a) \
                option"
    ))]
    BoolScan,
    #[strum(props(p = "Bool", name = "toString", type = "bool -> string"))]
    BoolToString,
    #[strum(props(name = "true", type = "bool"))]
    #[strum(props(constructor_ordinal = "1"))]
    BoolTrue,
    #[strum(props(p = "Char", name = "chr", global = true))]
    #[strum(props(type = "int -> char", throws = "Chr"))]
    CharChr,
    #[strum(props(p = "Char", name = "compare"))]
    #[strum(props(type = "char * char -> `order`"))]
    CharCompare,
    #[strum(props(p = "Char", name = "contains"))]
    #[strum(props(type = "string -> char -> bool"))]
    CharContains,
    #[strum(props(p = "Char", name = "=", type = "char * char -> bool"))]
    CharEq,
    #[strum(props(p = "Char", name = "fromCString"))]
    #[strum(props(type = "string -> char option"))]
    CharFromCString,
    #[strum(props(p = "Char", name = "fromInt"))]
    #[strum(props(type = "int -> char option"))]
    CharFromInt,
    #[strum(props(p = "Char", name = "fromString"))]
    #[strum(props(type = "string -> char option"))]
    CharFromString,
    #[strum(props(p = "Char", name = ">=", type = "char * char -> bool"))]
    CharGe,
    #[strum(props(p = "Char", name = ">", type = "char * char -> bool"))]
    CharGt,
    #[strum(props(p = "Char", name = "isAlpha", type = "char -> bool"))]
    CharIsAlpha,
    #[strum(props(p = "Char", name = "isAlphaNum", type = "char -> bool"))]
    CharIsAlphaNum,
    #[strum(props(p = "Char", name = "isAscii", type = "char -> bool"))]
    CharIsAscii,
    #[strum(props(p = "Char", name = "isCntrl", type = "char -> bool"))]
    CharIsCntrl,
    #[strum(props(p = "Char", name = "isDigit", type = "char -> bool"))]
    CharIsDigit,
    #[strum(props(p = "Char", name = "isGraph", type = "char -> bool"))]
    CharIsGraph,
    #[strum(props(p = "Char", name = "isHexDigit", type = "char -> bool"))]
    CharIsHexDigit,
    #[strum(props(p = "Char", name = "isLower", type = "char -> bool"))]
    CharIsLower,
    #[strum(props(p = "Char", name = "isOctDigit", type = "char -> bool"))]
    CharIsOctDigit,
    #[strum(props(p = "Char", name = "isPrint", type = "char -> bool"))]
    CharIsPrint,
    #[strum(props(p = "Char", name = "isPunct", type = "char -> bool"))]
    CharIsPunct,
    #[strum(props(p = "Char", name = "isSpace", type = "char -> bool"))]
    CharIsSpace,
    #[strum(props(p = "Char", name = "isUpper", type = "char -> bool"))]
    CharIsUpper,
    #[strum(props(p = "Char", name = "<=", type = "char * char -> bool"))]
    CharLe,
    #[strum(props(p = "Char", name = "<", type = "char * char -> bool"))]
    CharLt,
    #[strum(props(p = "Char", name = "maxChar", type = "char"))]
    CharMaxChar,
    #[strum(props(p = "Char", name = "maxOrd", type = "int"))]
    CharMaxOrd,
    #[strum(props(p = "Char", name = "minChar", type = "char"))]
    CharMinChar,
    #[strum(props(p = "Char", name = "<>", type = "char * char -> bool"))]
    CharNe,
    #[strum(props(p = "Char", name = "notContains"))]
    #[strum(props(type = "string -> char -> bool"))]
    CharNotContains,
    #[strum(props(p = "Char", name = "ord", global = true))]
    #[strum(props(type = "char -> int"))]
    CharOrd,
    #[strum(props(p = "Char", name = "pred", throws = "Chr"))]
    #[strum(props(type = "char -> char"))]
    CharPred,
    #[strum(props(p = "Char", name = "scan"))]
    #[strum(props(
        type = "forall 1 ('a -> (char * 'a) option) -> 'a -> (char * 'a) \
                option"
    ))]
    CharScan,
    #[strum(props(p = "Char", name = "succ", throws = "Chr"))]
    #[strum(props(type = "char -> char"))]
    CharSucc,
    #[strum(props(p = "Char", name = "toCString", type = "char -> string"))]
    CharToCString,
    #[strum(props(p = "Char", name = "toLower", type = "char -> char"))]
    CharToLower,
    #[strum(props(p = "Char", name = "toString", type = "char -> string"))]
    CharToString,
    #[strum(props(p = "Char", name = "toUpper", type = "char -> char"))]
    CharToUpper,
    /// `Datalog.execute program`: runs `program` and returns its output
    /// relations as a `variant`. Errors (parse, analysis, runtime) are
    /// surfaced as a string-typed variant whose value starts with
    /// `"ERROR: "`.
    #[strum(props(p = "Datalog", name = "execute"))]
    #[strum(props(type = "string -> variant"))]
    DatalogExecute,
    /// `Datalog.translate program`: parses and analyzes `program`,
    /// returning `SOME morelSource` on success or `NONE` on failure.
    #[strum(props(p = "Datalog", name = "translate"))]
    #[strum(props(type = "string -> string option"))]
    DatalogTranslate,
    /// `Datalog.validate program`: parses and analyzes `program`,
    /// returning `"OK"` (provisional, will become a type description in
    /// phase 4) or an error message starting with `"Parse error: "` or
    /// `"Compilation error: "`.
    #[strum(props(p = "Datalog", name = "validate"))]
    #[strum(props(type = "string -> string"))]
    DatalogValidate,
    /// `Date.compare (d1, d2)`.
    #[strum(props(p = "Date", name = "compare"))]
    #[strum(props(type = "date * date -> `order`"))]
    DateCompare,
    /// `Date.date {year, month, day, hour, minute, second, offset}`.
    #[strum(props(p = "Date", name = "date", throws = "Date"))]
    #[strum(props(type = "{day:int, hour:int, minute:int, month:`month`, \
                offset:time option, second:int, year:int} -> date"))]
    DateDate,
    /// `Date.day d`.
    #[strum(props(p = "Date", name = "day", type = "date -> int"))]
    DateDay,
    /// `Date.fmt fmt d`.
    #[strum(props(p = "Date", name = "fmt"))]
    #[strum(props(type = "string -> date -> string"))]
    DateFmt,
    /// `Date.fromString s`.
    #[strum(props(p = "Date", name = "fromString"))]
    #[strum(props(type = "string -> date option"))]
    DateFromString,
    /// `Date.fromTimeLocal t`.
    #[strum(props(p = "Date", name = "fromTimeLocal"))]
    #[strum(props(type = "time -> date"))]
    DateFromTimeLocal,
    /// `Date.fromTimeUniv t`.
    #[strum(props(p = "Date", name = "fromTimeUniv"))]
    #[strum(props(type = "time -> date"))]
    DateFromTimeUniv,
    /// `Date.hour d`.
    #[strum(props(p = "Date", name = "hour", type = "date -> int"))]
    DateHour,
    /// `Date.isDst d`.
    #[strum(props(p = "Date", name = "isDst"))]
    #[strum(props(type = "date -> bool option"))]
    DateIsDst,
    /// `Date.localOffset ()`.
    #[strum(props(p = "Date", name = "localOffset"))]
    #[strum(props(type = "unit -> time"))]
    DateLocalOffset,
    /// `Date.minute d`.
    #[strum(props(p = "Date", name = "minute", type = "date -> int"))]
    DateMinute,
    /// `Date.month d`.
    #[strum(props(p = "Date", name = "month"))]
    #[strum(props(type = "date -> `month`"))]
    DateMonthFn,
    /// `Date.second d`.
    #[strum(props(p = "Date", name = "scan"))]
    #[strum(props(
        type = "forall 1 ('a -> (char * 'a) option) -> 'a -> (date * 'a) \
                option"
    ))]
    DateScan,
    #[strum(props(p = "Date", name = "second", type = "date -> int"))]
    DateSecond,
    /// `Date.toString d`.
    #[strum(props(p = "Date", name = "toString"))]
    #[strum(props(type = "date -> string"))]
    DateToString,
    /// `Date.toTime d`.
    #[strum(props(p = "Date", name = "toTime"))]
    #[strum(props(type = "date -> time"))]
    DateToTime,
    /// `Date.weekDay d`.
    #[strum(props(p = "Date", name = "weekDay"))]
    #[strum(props(type = "date -> `weekday`"))]
    DateWeekDay,
    /// `Date.year d`.
    #[strum(props(p = "Date", name = "year", type = "date -> int"))]
    DateYear,
    /// `Date.yearDay d`.
    #[strum(props(p = "Date", name = "yearDay", type = "date -> int"))]
    DateYearDay,
    /// `Decimal.abs`.
    #[strum(props(p = "Decimal", name = "abs"))]
    #[strum(props(type = "decimal -> decimal"))]
    DecimalAbs,
    /// `Decimal.ceil`.
    #[strum(props(p = "Decimal", name = "ceil"))]
    #[strum(props(type = "decimal -> int", throws = "Overflow"))]
    DecimalCeil,
    /// `Decimal.compare`.
    #[strum(props(p = "Decimal", name = "compare"))]
    #[strum(props(type = "decimal * decimal -> `order`"))]
    DecimalCompare,
    /// `Decimal.decimal`.
    #[strum(props(p = "Decimal", name = "decimal", global = true))]
    #[strum(props(type = "string -> decimal", throws = "Domain"))]
    DecimalDecimal,
    /// `Decimal./`.
    #[strum(props(p = "Decimal", name = "/"))]
    #[strum(props(type = "decimal * decimal -> decimal", throws = "Div"))]
    DecimalDivide,
    /// `Decimal.floor`.
    #[strum(props(p = "Decimal", name = "floor"))]
    #[strum(props(type = "decimal -> int", throws = "Overflow"))]
    DecimalFloor,
    /// `Decimal.fmt`.
    #[strum(props(p = "Decimal", name = "fmt"))]
    #[strum(props(type = "realfmt -> decimal -> string", throws = "Size"))]
    DecimalFmt,
    /// `Decimal.fromInt`.
    #[strum(props(p = "Decimal", name = "fromInt"))]
    #[strum(props(type = "int -> decimal"))]
    DecimalFromInt,
    /// `Decimal.fromReal`.
    #[strum(props(p = "Decimal", name = "fromReal"))]
    #[strum(props(type = "real -> decimal", throws = "Overflow"))]
    DecimalFromReal,
    /// `Decimal.fromString`.
    #[strum(props(p = "Decimal", name = "fromString"))]
    #[strum(props(type = "string -> decimal option", throws = "Overflow"))]
    DecimalFromString,
    /// `Decimal.>=`.
    #[strum(props(p = "Decimal", name = ">="))]
    #[strum(props(type = "decimal * decimal -> bool"))]
    DecimalGe,
    /// `Decimal.>`.
    #[strum(props(p = "Decimal", name = ">"))]
    #[strum(props(type = "decimal * decimal -> bool"))]
    DecimalGt,
    /// `Decimal.<=`.
    #[strum(props(p = "Decimal", name = "<="))]
    #[strum(props(type = "decimal * decimal -> bool"))]
    DecimalLe,
    /// `Decimal.<`.
    #[strum(props(p = "Decimal", name = "<"))]
    #[strum(props(type = "decimal * decimal -> bool"))]
    DecimalLt,
    /// `Decimal.max`.
    #[strum(props(p = "Decimal", name = "max"))]
    #[strum(props(type = "decimal * decimal -> decimal"))]
    DecimalMax,
    /// `Decimal.maxFinite`.
    #[strum(props(p = "Decimal", name = "maxFinite"))]
    #[strum(props(type = "decimal"))]
    DecimalMaxFinite,
    /// `Decimal.min`.
    #[strum(props(p = "Decimal", name = "min"))]
    #[strum(props(type = "decimal * decimal -> decimal"))]
    DecimalMin,
    /// `Decimal.minPos`.
    #[strum(props(p = "Decimal", name = "minPos"))]
    #[strum(props(type = "decimal"))]
    DecimalMinPos,
    /// `Decimal.-`.
    #[strum(props(p = "Decimal", name = "-"))]
    #[strum(props(type = "decimal * decimal -> decimal", throws = "Overflow"))]
    DecimalMinus,
    /// `Decimal.~`.
    #[strum(props(p = "Decimal", name = "~"))]
    #[strum(props(type = "decimal -> decimal"))]
    DecimalNegate,
    /// `Decimal.+`.
    #[strum(props(p = "Decimal", name = "+"))]
    #[strum(props(type = "decimal * decimal -> decimal", throws = "Overflow"))]
    DecimalPlus,
    /// `Decimal.precision`.
    #[strum(props(p = "Decimal", name = "precision"))]
    #[strum(props(type = "int"))]
    DecimalPrecision,
    /// `Decimal.radix`.
    #[strum(props(p = "Decimal", name = "radix"))]
    #[strum(props(type = "int"))]
    DecimalRadix,
    /// `Decimal.realCeil`.
    #[strum(props(p = "Decimal", name = "realCeil"))]
    #[strum(props(type = "decimal -> decimal"))]
    DecimalRealCeil,
    /// `Decimal.realFloor`.
    #[strum(props(p = "Decimal", name = "realFloor"))]
    #[strum(props(type = "decimal -> decimal"))]
    DecimalRealFloor,
    /// `Decimal.realRound`.
    #[strum(props(p = "Decimal", name = "realRound"))]
    #[strum(props(type = "decimal -> decimal"))]
    DecimalRealRound,
    /// `Decimal.realTrunc`.
    #[strum(props(p = "Decimal", name = "realTrunc"))]
    #[strum(props(type = "decimal -> decimal"))]
    DecimalRealTrunc,
    /// `Decimal.rem`.
    #[strum(props(p = "Decimal", name = "rem"))]
    #[strum(props(type = "decimal * decimal -> decimal", throws = "Div"))]
    DecimalRem,
    /// `Decimal.round`.
    #[strum(props(p = "Decimal", name = "round"))]
    #[strum(props(type = "decimal -> int", throws = "Overflow"))]
    DecimalRound,
    /// `Decimal.sign`.
    #[strum(props(p = "Decimal", name = "sign"))]
    #[strum(props(type = "decimal -> int"))]
    DecimalSign,
    /// `Decimal.*`.
    #[strum(props(p = "Decimal", name = "*"))]
    #[strum(props(type = "decimal * decimal -> decimal", throws = "Overflow"))]
    DecimalTimes,
    /// `Decimal.toReal`.
    #[strum(props(p = "Decimal", name = "toReal"))]
    #[strum(props(type = "decimal -> real"))]
    DecimalToReal,
    /// `Decimal.toString`.
    #[strum(props(p = "Decimal", name = "toString"))]
    #[strum(props(type = "decimal -> string"))]
    DecimalToString,
    /// `Decimal.trunc`.
    #[strum(props(p = "Decimal", name = "trunc"))]
    #[strum(props(type = "decimal -> int", throws = "Overflow"))]
    DecimalTrunc,
    #[strum(props(p = "Relational", name = "DESC", global = true))]
    #[strum(props(type = "forall 1 'a -> 'a descending"))]
    #[strum(props(constructor_ordinal = "0"))]
    DescendingDesc,
    #[strum(props(p = "Either", name = "app"))]
    #[strum(props(
        type = "forall 2 ('a -> unit) * ('b -> unit) -> ('a,'b) either -> unit"
    ))]
    EitherApp,
    #[strum(props(p = "Either", name = "appLeft"))]
    #[strum(props(type = "forall 2 ('a -> unit) -> ('a,'b) either -> unit"))]
    EitherAppLeft,
    #[strum(props(p = "Either", name = "appRight"))]
    #[strum(props(type = "forall 2 ('b -> unit) -> ('a,'b) either -> unit"))]
    EitherAppRight,
    #[strum(props(p = "Either", name = "asLeft"))]
    #[strum(props(type = "forall 2 ('a,'b) either -> 'a option"))]
    EitherAsLeft,
    #[strum(props(p = "Either", name = "asRight"))]
    #[strum(props(type = "forall 2 ('a,'b) either -> 'b option"))]
    EitherAsRight,
    #[strum(props(p = "Either", name = "fold"))]
    #[strum(props(
        type = "forall 3 ('a * 'b -> 'b) * ('c * 'b -> 'b) -> 'b -> ('a,'c) \
        either -> 'b"
    ))]
    EitherFold,
    #[strum(props(name = "INL", global = true))]
    #[strum(props(type = "forall 2 'a -> ('a,'b) either"))]
    #[strum(props(constructor_ordinal = "0"))]
    EitherInl,
    #[strum(props(name = "INR", global = true))]
    #[strum(props(type = "forall 2 'b -> ('a,'b) either"))]
    #[strum(props(constructor_ordinal = "1"))]
    EitherInr,
    #[strum(props(p = "Either", name = "isLeft"))]
    #[strum(props(type = "forall 2 ('a,'b) either -> bool"))]
    EitherIsLeft,
    #[strum(props(p = "Either", name = "isRight"))]
    #[strum(props(type = "forall 2 ('a,'b) either -> bool"))]
    EitherIsRight,
    #[strum(props(p = "Either", name = "map"))]
    #[strum(props(
        type = "forall 4 ('a -> 'c) * ('b -> 'd) -> ('a,'b) either -> \
        ('c,'d) either"
    ))]
    EitherMap,
    #[strum(props(p = "Either", name = "mapLeft"))]
    #[strum(props(
        type = "forall 3 ('a -> 'b) -> ('a,'c) either -> ('b,'c) either"
    ))]
    EitherMapLeft,
    #[strum(props(p = "Either", name = "mapRight"))]
    #[strum(props(
        type = "forall 3 ('b -> 'c) -> ('a,'b) either -> ('a,'c) either"
    ))]
    EitherMapRight,
    #[strum(props(p = "Either", name = "partition"))]
    #[strum(props(type = "forall 2 ('a,'b) either list -> 'a list * 'b list"))]
    EitherPartition,
    #[strum(props(p = "Either", name = "proj"))]
    #[strum(props(type = "forall 1 ('a,'a) either -> 'a"))]
    EitherProj,
    // Built-in exceptions. They are constructors of the `exn`
    // datatype and are bound globally (no `General.` qualifier
    // needed) per the Standard ML basis library.
    #[strum(props(p = "General", name = "Bind", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "0"))]
    ExnBind,
    #[strum(props(p = "General", name = "Chr", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "1"))]
    ExnChr,
    #[strum(props(p = "General", name = "Constraint", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "2"))]
    ExnConstraint,
    #[strum(props(p = "General", name = "Div", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "3"))]
    ExnDiv,
    #[strum(props(p = "General", name = "Domain", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "4"))]
    ExnDomain,
    #[strum(props(p = "List", name = "Empty", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "5"))]
    ExnEmpty,
    #[strum(props(p = "General", name = "Fail", global = true))]
    #[strum(props(type = "string -> exn"))]
    #[strum(props(constructor_ordinal = "6"))]
    ExnFail,
    #[strum(props(p = "General", name = "Match", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "7"))]
    ExnMatch,
    #[strum(props(p = "General", name = "Overflow", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "8"))]
    ExnOverflow,
    #[strum(props(p = "General", name = "Size", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "9"))]
    ExnSize,
    #[strum(props(p = "General", name = "Span", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "10"))]
    ExnSpan,
    #[strum(props(p = "General", name = "Subscript", global = true))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "11"))]
    ExnSubscript,
    #[strum(props(p = "ListPair", name = "UnequalLengths"))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "12"))]
    ExnUnequalLengths,
    #[strum(props(p = "IEEEReal", name = "Unordered"))]
    #[strum(props(type = "`exn`"))]
    #[strum(props(constructor_ordinal = "13"))]
    ExnUnordered,
    #[strum(props(p = "Fn", name = "apply"))]
    #[strum(props(type = "forall 2 ('a -> 'b) * 'a -> 'b"))]
    FnApply,
    #[strum(props(p = "Fn", name = "const"))]
    #[strum(props(type = "forall 2 'a -> 'b -> 'a"))]
    FnConst,
    #[strum(props(p = "Fn", name = "curry"))]
    #[strum(props(type = "forall 3 ('a * 'b -> 'c) -> 'a -> 'b -> 'c"))]
    FnCurry,
    #[strum(props(p = "Fn", name = "equal"))]
    #[strum(props(type = "forall 1 'a -> 'a -> bool"))]
    FnEqual,
    #[strum(props(p = "Fn", name = "flip"))]
    #[strum(props(type = "forall 3 ('a * 'b -> 'c) -> 'b * 'a -> 'c"))]
    FnFlip,
    #[strum(props(p = "Fn", name = "id"))]
    #[strum(props(type = "forall 1 'a -> 'a"))]
    FnId,
    #[strum(props(p = "Fn", name = "notEqual"))]
    #[strum(props(type = "forall 1 'a -> 'a -> bool"))]
    FnNotEqual,
    #[strum(props(p = "Fn", name = "o"))]
    #[strum(props(type = "forall 3 ('b -> 'c) * ('a -> 'b) -> 'a -> 'c"))]
    FnO,
    #[strum(props(p = "Fn", name = "repeat"))]
    #[strum(props(type = "forall 1 int -> ('a -> 'a) -> 'a -> 'a"))]
    FnRepeat,
    #[strum(props(p = "Fn", name = "uncurry"))]
    #[strum(props(type = "forall 3 ('a -> 'b -> 'c) -> 'a * 'b -> 'c"))]
    FnUncurry,
    #[strum(props(name = "abs", global = true, prefer = "int"))]
    #[strum(props(domain = "int real", decimal = "true"))]
    #[strum(props(type = "forall 1 'a -> 'a"))]
    GAbs,
    #[strum(props(name = "op div", global = true, prefer = "int"))]
    #[strum(props(domain = "int word"))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a"))]
    GDiv,
    #[strum(props(name = "op /", global = true, prefer = "real"))]
    #[strum(props(domain = "real", decimal = "true"))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a"))]
    GDivide,
    #[strum(props(name = "op =", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> bool"))]
    GEq,
    #[strum(props(name = "op >=", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> bool"))]
    GGe,
    #[strum(props(name = "op >", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> bool"))]
    GGt,
    #[strum(props(name = "op <=", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> bool"))]
    GLe,
    #[strum(props(name = "op <", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> bool"))]
    GLt,
    #[strum(props(name = "op -", global = true, prefer = "int"))]
    #[strum(props(domain = "int real word", decimal = "true"))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a"))]
    GMinus,
    #[strum(props(name = "op mod", global = true, prefer = "int"))]
    #[strum(props(domain = "int word"))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a"))]
    GMod,
    #[strum(props(name = "op <>", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> bool"))]
    GNe,
    #[strum(props(name = "op ~", global = true, prefer = "int"))]
    #[strum(props(domain = "int real word", decimal = "true"))]
    #[strum(props(type = "forall 1 'a -> 'a"))]
    GNegate,
    #[strum(props(name = "op +", global = true, prefer = "int"))]
    #[strum(props(domain = "int real word", decimal = "true"))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a"))]
    GPlus,
    #[strum(props(name = "op *", global = true, prefer = "int"))]
    #[strum(props(domain = "int real word", decimal = "true"))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a"))]
    GTimes,
    #[strum(props(p = "General", name = "before", global = true))]
    #[strum(props(type = "forall 1 'a * unit -> 'a"))]
    GeneralBefore,
    #[strum(props(p = "General", name = "exnMessage", global = true))]
    #[strum(props(type = "exn -> string"))]
    GeneralExnMessage,
    #[strum(props(p = "General", name = "exnName", global = true))]
    #[strum(props(type = "exn -> string"))]
    GeneralExnName,
    #[strum(props(p = "General", name = "ignore", global = true))]
    #[strum(props(type = "forall 1 'a -> unit"))]
    GeneralIgnore,
    #[strum(props(p = "General", name = "o", alias = "op o", global = true))]
    #[strum(props(type = "forall 3 ('b -> 'c) * ('a -> 'b) -> 'a -> 'c"))]
    GeneralO,
    #[strum(props(p = "Int", name = "abs", type = "int -> int"))]
    #[strum(props(throws = "Overflow"))]
    IntAbs,
    #[strum(props(p = "Int", name = "compare", type = "int * int -> `order`"))]
    IntCompare,
    #[strum(props(p = "Int", name = "div", type = "int * int -> int"))]
    #[strum(props(throws = "Div"))]
    IntDiv,
    #[strum(props(name = "=", type = "int * int -> bool"))]
    IntEq,
    #[strum(props(p = "Int", name = "fmt", type = "radix -> int -> string"))]
    IntFmt,
    #[strum(props(p = "Int", name = "fromInt", type = "int -> int"))]
    IntFromInt,
    #[strum(props(p = "Int", name = "fromLarge", type = "int -> int"))]
    IntFromLarge,
    #[strum(props(p = "Int", name = "fromString"))]
    #[strum(props(type = "string -> int option"))]
    IntFromString,
    #[strum(props(p = "Int", name = ">=", type = "int * int -> bool"))]
    IntGe,
    #[strum(props(p = "Int", name = ">", type = "int * int -> bool"))]
    IntGt,
    #[strum(props(p = "Int", name = "<=", type = "int * int -> bool"))]
    IntLe,
    #[strum(props(p = "Int", name = "<", type = "int * int -> bool"))]
    IntLt,
    #[strum(props(p = "Int", name = "max", type = "int * int -> int"))]
    IntMax,
    #[strum(props(p = "Int", name = "maxInt", type = "int option"))]
    IntMaxInt,
    #[strum(props(p = "Int", name = "min", type = "int * int -> int"))]
    IntMin,
    #[strum(props(p = "Int", name = "minInt", type = "int option"))]
    IntMinInt,
    #[strum(props(p = "Int", name = "-", type = "int * int -> int"))]
    IntMinus,
    #[strum(props(p = "Int", name = "mod", type = "int * int -> int"))]
    #[strum(props(throws = "Div"))]
    IntMod,
    #[strum(props(name = "<>", type = "int * int -> bool"))]
    IntNe,
    #[strum(props(p = "Int", name = "~", type = "int -> int"))]
    IntNegate,
    #[strum(props(p = "Int", name = "+", type = "int * int -> int"))]
    IntPlus,
    #[strum(props(p = "Int", name = "precision", type = "int option"))]
    IntPrecision,
    #[strum(props(p = "Int", name = "quot", type = "int * int -> int"))]
    IntQuot,
    #[strum(props(p = "Int", name = "rem", type = "int * int -> int"))]
    IntRem,
    #[strum(props(p = "Int", name = "sameSign", type = "int * int -> bool"))]
    IntSameSign,
    #[strum(props(p = "Int", name = "scan"))]
    #[strum(props(
        type = "forall 1 radix -> ('a -> (char * 'a) option) -> 'a -> (int \
                * 'a) option"
    ))]
    IntScan,
    #[strum(props(p = "Int", name = "sign", type = "int -> int"))]
    IntSign,
    #[strum(props(p = "Int", name = "*", type = "int * int -> int"))]
    IntTimes,
    #[strum(props(p = "Int", name = "toInt", type = "int -> int"))]
    IntToInt,
    #[strum(props(p = "Int", name = "toLarge", type = "int -> int"))]
    IntToLarge,
    #[strum(props(p = "Int", name = "toString", type = "int -> string"))]
    IntToString,
    /// `Interact.use file` is meant to read and evaluate a morel
    /// source file. The morel-rust implementation is a no-op
    /// (returning unit) — it is enough for tests that say
    /// 'useSilently "scott.smli"' (since `scott` is now a built-in
    /// constant) and for type-checking tests that reference `use`.
    #[strum(props(p = "Interact", name = "use", global = true))]
    #[strum(props(type = "string -> unit", throws = "Error"))]
    InteractUse,
    /// As `InteractUse`, but suppresses output.
    #[strum(props(p = "Interact", name = "useSilently", global = true))]
    #[strum(props(type = "string -> unit", throws = "Error"))]
    InteractUseSilently,
    #[strum(props(p = "ListPair", name = "all"))]
    #[strum(props(
        type = "forall 2 ('a * 'b -> bool) -> 'a list * 'b list -> bool"
    ))]
    LPAll,
    #[strum(props(p = "ListPair", name = "allEq"))]
    #[strum(props(
        type = "forall 2 ('a * 'b -> bool) -> 'a list * 'b list -> bool"
    ))]
    LPAllEq,
    #[strum(props(p = "ListPair", name = "app"))]
    #[strum(props(
        type = "forall 2 ('a * 'b -> unit) -> 'a list * 'b list -> unit"
    ))]
    LPApp,
    #[strum(props(p = "ListPair", name = "appEq", throws = "UnequalLengths"))]
    #[strum(props(
        type = "forall 2 ('a * 'b -> unit) -> 'a list * 'b list -> unit"
    ))]
    LPAppEq,
    #[strum(props(p = "ListPair", name = "exists"))]
    #[strum(props(
        type = "forall 2 ('a * 'b -> bool) -> 'a list * 'b list -> bool"
    ))]
    LPExists,
    #[strum(props(p = "ListPair", name = "foldl"))]
    #[strum(props(
        type = "forall 3 ('a * 'b * 'c -> 'c) -> 'c -> 'a list * 'b list -> 'c"
    ))]
    LPFoldl,
    #[strum(props(p = "ListPair", name = "foldlEq"))]
    #[strum(props(throws = "UnequalLengths"))]
    #[strum(props(
        type = "forall 3 ('a * 'b * 'c -> 'c) -> 'c -> 'a list * 'b list -> 'c"
    ))]
    LPFoldlEq,
    #[strum(props(p = "ListPair", name = "foldr"))]
    #[strum(props(
        type = "forall 3 ('a * 'b * 'c -> 'c) -> 'c -> 'a list * 'b list -> 'c"
    ))]
    LPFoldr,
    #[strum(props(p = "ListPair", name = "foldrEq"))]
    #[strum(props(throws = "UnequalLengths"))]
    #[strum(props(
        type = "forall 3 ('a * 'b * 'c -> 'c) -> 'c -> 'a list * 'b list -> 'c"
    ))]
    LPFoldrEq,
    #[strum(props(p = "ListPair", name = "map"))]
    #[strum(props(
        type = "forall 3 ('a * 'b -> 'c) -> 'a list * 'b list -> 'c list"
    ))]
    LPMap,
    #[strum(props(p = "ListPair", name = "mapEq", throws = "UnequalLengths"))]
    #[strum(props(
        type = "forall 3 ('a * 'b -> 'c) -> 'a list * 'b list -> 'c list"
    ))]
    LPMapEq,
    #[strum(props(p = "ListPair", name = "unzip"))]
    #[strum(props(type = "forall 2 ('a * 'b) list -> 'a list * 'b list"))]
    LPUnzip,
    #[strum(props(p = "ListPair", name = "zip"))]
    #[strum(props(type = "forall 2 'a list * 'b list -> ('a * 'b) list"))]
    LPZip,
    #[strum(props(p = "ListPair", name = "zipEq", throws = "UnequalLengths"))]
    #[strum(props(type = "forall 2 'a list * 'b list -> ('a * 'b) list"))]
    LPZipEq,
    #[strum(props(p = "List", name = "all"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a list -> bool"))]
    ListAll,
    #[strum(props(p = "List", name = "app", global = true))]
    #[strum(props(type = "forall 1 ('a -> unit) -> 'a list -> unit"))]
    ListApp,
    #[strum(props(p = "List", name = "@", alias = "op @", global = true))]
    #[strum(props(type = "forall 1 'a list * 'a list -> 'a list"))]
    ListAt,
    #[strum(props(p = "List", name = "collate"))]
    #[strum(props(
        type = "forall 1 ('a * 'a -> `order`) -> 'a list * 'a list -> \
                `order`"
    ))]
    ListCollate,
    #[strum(props(p = "List", name = "concat"))]
    #[strum(props(type = "forall 1 'a list list -> 'a list"))]
    ListConcat,
    #[strum(props(name = "op ::", global = true))]
    #[strum(props(type = "forall 1 'a * 'a list -> 'a list"))]
    #[strum(props(constructor_ordinal = "1"))]
    ListCons,
    #[strum(props(p = "List", name = "drop", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a list * int -> 'a list"))]
    ListDrop,
    #[strum(props(name = "op elem", global = true))]
    #[strum(props(type = "forall 1 'a * 'a collection -> bool"))]
    ListElem,
    #[strum(props(p = "List", name = "except"))]
    #[strum(props(type = "forall 1 'a list list -> 'a list"))]
    ListExcept,
    #[strum(props(p = "List", name = "exists"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a list -> bool"))]
    ListExists,
    #[strum(props(p = "List", name = "filter"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a list -> 'a list"))]
    ListFilter,
    #[strum(props(p = "List", name = "find"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a list -> 'a option"))]
    ListFind,
    #[strum(props(p = "List", name = "foldl", global = true))]
    #[strum(props(type = "forall 2 ('a * 'b -> 'b) -> 'b -> 'a list -> 'b"))]
    ListFoldl,
    #[strum(props(p = "List", name = "foldr", global = true))]
    #[strum(props(type = "forall 2 ('a * 'b -> 'b) -> 'b -> 'a list -> 'b"))]
    ListFoldr,
    #[strum(props(p = "List", name = "getItem"))]
    #[strum(props(type = "forall 1 'a list -> ('a * 'a list) option"))]
    ListGetItem,
    #[strum(props(p = "List", name = "hd", global = true, throws = "Empty"))]
    #[strum(props(type = "forall 1 'a list -> 'a"))]
    ListHd,
    #[strum(props(p = "List", name = "intersect"))]
    #[strum(props(type = "forall 1 'a list list -> 'a list"))]
    ListIntersect,
    #[strum(props(p = "List", name = "last", throws = "Empty"))]
    #[strum(props(type = "forall 1 'a list -> 'a"))]
    ListLast,
    #[strum(props(p = "List", name = "length", global = true))]
    #[strum(props(type = "forall 1 'a list -> int"))]
    ListLength,
    #[strum(props(p = "List", name = "map", global = true))]
    #[strum(props(type = "forall 2 ('a -> 'b) -> 'a list -> 'b list"))]
    ListMap,
    #[strum(props(p = "List", name = "mapPartial"))]
    #[strum(props(type = "forall 2 ('a -> 'b option) -> 'a list -> 'b list"))]
    ListMapPartial,
    #[strum(props(p = "List", name = "mapi"))]
    #[strum(props(type = "forall 2 (int * 'a -> 'b) -> 'a list -> 'b list"))]
    ListMapi,
    #[strum(props(p = "List", name = "nil", global = true))]
    #[strum(props(type = "forall 1 'a list"))]
    #[strum(props(constructor_ordinal = "0"))]
    ListNil,
    #[strum(props(name = "op notelem", global = true))]
    #[strum(props(type = "forall 1 'a * 'a collection -> bool"))]
    ListNotElem,
    #[strum(props(p = "List", name = "nth", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a list * int -> 'a"))]
    ListNth,
    #[strum(props(p = "List", name = "null", global = true))]
    #[strum(props(type = "forall 1 'a list -> bool"))]
    ListNull,
    #[strum(props(p = "List", name = "only", global = "only"))]
    #[strum(props(throws = "Empty", type = "forall 1 'a list -> 'a"))]
    ListOnly,
    #[strum(props(p = "List", name = "partition"))]
    #[strum(props(
        type = "forall 1 ('a -> bool) -> 'a list -> 'a list * 'a list"
    ))]
    ListPartition,
    #[strum(props(p = "List", name = "rev", global = true))]
    #[strum(props(type = "forall 1 'a list -> 'a list"))]
    ListRev,
    #[strum(props(p = "List", name = "revAppend"))]
    #[strum(props(type = "forall 1 'a list * 'a list -> 'a list"))]
    ListRevAppend,
    #[strum(props(p = "List", name = "tabulate", throws = "Size"))]
    #[strum(props(type = "forall 1 int * (int -> 'a) -> 'a list"))]
    ListTabulate,
    #[strum(props(p = "List", name = "take", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a list * int -> 'a list"))]
    ListTake,
    #[strum(props(p = "List", name = "tl", global = true, throws = "Empty"))]
    #[strum(props(type = "forall 1 'a list -> 'a list"))]
    ListTl,
    #[strum(props(p = "Math", name = "acos", type = "real -> real"))]
    MathAcos,
    #[strum(props(p = "Math", name = "asin", type = "real -> real"))]
    MathAsin,
    #[strum(props(p = "Math", name = "atan", type = "real -> real"))]
    MathAtan,
    #[strum(props(p = "Math", name = "atan2", type = "real * real -> real"))]
    MathAtan2,
    #[strum(props(p = "Math", name = "cos", type = "real -> real"))]
    MathCos,
    #[strum(props(p = "Math", name = "cosh", type = "real -> real"))]
    MathCosh,
    #[strum(props(p = "Math", name = "e", type = "real"))]
    MathE,
    #[strum(props(p = "Math", name = "exp", type = "real -> real"))]
    MathExp,
    #[strum(props(p = "Math", name = "ln", type = "real -> real"))]
    MathLn,
    #[strum(props(p = "Math", name = "log10", type = "real -> real"))]
    MathLog10,
    #[strum(props(p = "Math", name = "pi", type = "real"))]
    MathPi,
    #[strum(props(p = "Math", name = "pow", type = "real * real -> real"))]
    MathPow,
    #[strum(props(p = "Math", name = "sin", type = "real -> real"))]
    MathSin,
    #[strum(props(p = "Math", name = "sinh", type = "real -> real"))]
    MathSinh,
    #[strum(props(p = "Math", name = "sqrt", type = "real -> real"))]
    MathSqrt,
    #[strum(props(p = "Math", name = "tan", type = "real -> real"))]
    MathTan,
    #[strum(props(p = "Math", name = "tanh", type = "real -> real"))]
    MathTanh,
    #[strum(props(p = "Date", name = "Apr", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "3"))]
    MonthApr,
    #[strum(props(p = "Date", name = "Aug", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "7"))]
    MonthAug,
    #[strum(props(p = "Date", name = "Dec", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "11"))]
    MonthDec,
    #[strum(props(p = "Date", name = "Feb", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "1"))]
    MonthFeb,
    #[strum(props(p = "Date", name = "Jan", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "0"))]
    MonthJan,
    #[strum(props(p = "Date", name = "Jul", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "6"))]
    MonthJul,
    #[strum(props(p = "Date", name = "Jun", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "5"))]
    MonthJun,
    #[strum(props(p = "Date", name = "Mar", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "2"))]
    MonthMar,
    #[strum(props(p = "Date", name = "May", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "4"))]
    MonthMay,
    #[strum(props(p = "Date", name = "Nov", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "10"))]
    MonthNov,
    #[strum(props(p = "Date", name = "Oct", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "9"))]
    MonthOct,
    #[strum(props(p = "Date", name = "Sep", global = true))]
    #[strum(props(type = "`month`", constructor_ordinal = "8"))]
    MonthSep,
    #[strum(props(p = "Option", name = "app"))]
    #[strum(props(type = "forall 1 ('a -> unit) -> 'a option -> unit"))]
    OptionApp,
    #[strum(props(p = "Option", name = "compose"))]
    #[strum(props(
        type = "forall 3 ('a -> 'b) * ('c -> 'a option) -> 'c -> 'b option"
    ))]
    OptionCompose,
    #[strum(props(p = "Option", name = "composePartial"))]
    #[strum(props(
        type = "forall 3 ('a -> 'b option) * ('c -> 'a option) -> \
                'c -> 'b option"
    ))]
    OptionComposePartial,
    #[strum(props(p = "Option", name = "filter"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a -> 'a option"))]
    OptionFilter,
    #[strum(props(p = "Option", name = "getOpt", global = true))]
    #[strum(props(type = "forall 1 'a option * 'a -> 'a"))]
    OptionGetOpt,
    #[strum(props(p = "Option", name = "isSome", global = true))]
    #[strum(props(type = "forall 1 'a option -> bool"))]
    OptionIsSome,
    #[strum(props(p = "Option", name = "join"))]
    #[strum(props(type = "forall 1 'a option option -> 'a option"))]
    OptionJoin,
    #[strum(props(p = "Option", name = "map"))]
    #[strum(props(type = "forall 2 ('a -> 'b) -> 'a option -> 'b option"))]
    OptionMap,
    #[strum(props(p = "Option", name = "mapPartial"))]
    #[strum(props(
        type = "forall 2 ('a -> 'b option) -> 'a option -> 'b option"
    ))]
    OptionMapPartial,
    #[strum(props(p = "Option", name = "NONE", global = true))]
    #[strum(props(type = "forall 1 'a option"))]
    #[strum(props(constructor_ordinal = "0"))]
    OptionNone,
    #[strum(props(p = "Option", name = "SOME", global = true))]
    #[strum(props(type = "forall 1 'a -> 'a option"))]
    #[strum(props(constructor_ordinal = "1"))]
    OptionSome,
    #[strum(props(p = "Option", name = "valOf", global = true))]
    #[strum(props(type = "forall 1 'a option -> 'a", throws = "Option"))]
    OptionValOf,
    #[strum(props(p = "Order", name = "EQUAL", global = true))]
    #[strum(props(type = "`order`"))]
    #[strum(props(constructor_ordinal = "1"))]
    OrderEqual,
    #[strum(props(p = "Order", name = "GREATER", global = true))]
    #[strum(props(type = "`order`"))]
    #[strum(props(constructor_ordinal = "2"))]
    OrderGreater,
    #[strum(props(p = "Order", name = "LESS", global = true))]
    #[strum(props(type = "`order`"))]
    #[strum(props(constructor_ordinal = "0"))]
    OrderLess,
    #[strum(props(p = "PP", name = "align", type = "doc -> doc"))]
    PpAlign,
    #[strum(props(p = "PP", name = "beside", type = "doc * doc -> doc"))]
    PpBeside,
    #[strum(props(p = "PP", name = "braces", type = "doc -> doc"))]
    PpBraces,
    #[strum(props(p = "PP", name = "brackets", type = "doc -> doc"))]
    PpBrackets,
    #[strum(props(p = "PP", name = "cat", type = "doc list -> doc"))]
    PpCat,
    #[strum(props(p = "PP", name = "empty", type = "doc"))]
    PpEmpty,
    #[strum(props(p = "PP", name = "encloseSep"))]
    #[strum(props(type = "doc * doc * doc * doc list -> doc"))]
    PpEncloseSep,
    #[strum(props(p = "PP", name = "fillCat", type = "doc list -> doc"))]
    PpFillCat,
    #[strum(props(p = "PP", name = "fillSep", type = "doc list -> doc"))]
    PpFillSep,
    #[strum(props(p = "PP", name = "group", type = "doc -> doc"))]
    PpGroup,
    #[strum(props(p = "PP", name = "hang", type = "int * doc -> doc"))]
    PpHang,
    #[strum(props(p = "PP", name = "hardLine", type = "doc"))]
    PpHardLine,
    #[strum(props(p = "PP", name = "hcat", type = "doc list -> doc"))]
    PpHcat,
    #[strum(props(p = "PP", name = "hsep", type = "doc list -> doc"))]
    PpHsep,
    #[strum(props(p = "PP", name = "indent", type = "int * doc -> doc"))]
    PpIndent,
    #[strum(props(p = "PP", name = "line", type = "doc"))]
    PpLine,
    #[strum(props(p = "PP", name = "lineBreak", type = "doc"))]
    PpLineBreak,
    #[strum(props(p = "PP", name = "nest", type = "int * doc -> doc"))]
    PpNest,
    #[strum(props(p = "PP", name = "pack"))]
    #[strum(props(type = "doc * doc list -> doc"))]
    PpPack,
    #[strum(props(p = "PP", name = "parens", type = "doc -> doc"))]
    PpParens,
    #[strum(props(p = "PP", name = "punctuate"))]
    #[strum(props(type = "doc * doc list -> doc list"))]
    PpPunctuate,
    #[strum(props(p = "PP", name = "render", type = "int * doc -> string"))]
    PpRender,
    #[strum(props(p = "PP", name = "sep", type = "doc list -> doc"))]
    PpSep,
    #[strum(props(p = "PP", name = "softBreak", type = "doc"))]
    PpSoftBreak,
    #[strum(props(p = "PP", name = "softLine", type = "doc"))]
    PpSoftLine,
    #[strum(props(p = "PP", name = "text", type = "string -> doc"))]
    PpText,
    #[strum(props(p = "PP", name = "vcat", type = "doc list -> doc"))]
    PpVcat,
    #[strum(props(p = "PP", name = "vsep", type = "doc list -> doc"))]
    PpVsep,
    #[strum(props(p = "Range", name = "ALL", global = true))]
    #[strum(props(type = "forall 1 'a range"))]
    #[strum(props(constructor_ordinal = "0"))]
    RangeAll,
    #[strum(props(p = "Range", name = "AT_LEAST", global = true))]
    #[strum(props(type = "forall 1 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "1"))]
    RangeAtLeast,
    #[strum(props(p = "Range", name = "AT_MOST", global = true))]
    #[strum(props(type = "forall 1 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "2"))]
    RangeAtMost,
    #[strum(props(p = "Range", name = "CLOSED", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "3"))]
    RangeClosed,
    #[strum(props(p = "Range", name = "CLOSED_OPEN", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "4"))]
    RangeClosedOpen,
    #[strum(props(p = "Range", name = "contains"))]
    #[strum(props(type = "forall 1 'a range -> 'a -> bool"))]
    RangeContains,
    /// Synthetic single-constructor wrapper for the `continuous_set`
    /// datatype — never exposed to user code. The runtime tag of
    /// this variant identifies a `continuous_set` value.
    #[strum(props(p = "Range", name = "CONTINUOUS_SET"))]
    #[strum(props(type = "forall 1 'a range list -> 'a continuous_set"))]
    #[strum(props(constructor_ordinal = "0"))]
    RangeContinuousSet,
    #[strum(props(p = "Range", name = "complement", alias = "$csComplement"))]
    #[strum(props(type = "forall 1 'a continuous_set -> 'a continuous_set"))]
    RangeCsComplement,
    #[strum(props(name = "$csContains", global = true))]
    #[strum(props(type = "forall 1 'a continuous_set -> 'a -> bool"))]
    RangeCsContains,
    #[strum(props(p = "Range", name = "continuousSetOf"))]
    #[strum(props(type = "forall 1 'a range list -> 'a continuous_set"))]
    RangeCsOf,
    #[strum(props(p = "Range", name = "ranges"))]
    #[strum(props(type = "forall 1 'a continuous_set -> 'a range list"))]
    RangeCsRanges,
    /// Synthetic single-constructor wrapper for the `discrete_set`
    /// datatype — never exposed to user code. The runtime tag of
    /// this variant identifies a `discrete_set` value.
    #[strum(props(p = "Range", name = "DISCRETE_SET"))]
    #[strum(props(type = "forall 1 'a range list -> 'a discrete_set"))]
    #[strum(props(constructor_ordinal = "0"))]
    RangeDiscreteSet,
    #[strum(props(name = "$dsComplement", global = true))]
    #[strum(props(type = "forall 1 'a discrete_set -> 'a discrete_set"))]
    RangeDsComplement,
    #[strum(props(name = "$dsContains", global = true))]
    #[strum(props(type = "forall 1 'a discrete_set -> 'a -> bool"))]
    RangeDsContains,
    #[strum(props(p = "Range", name = "discreteSetOf"))]
    #[strum(props(type = "forall 1 'a range list -> 'a discrete_set"))]
    RangeDsOf,
    #[strum(props(name = "$dsRanges", global = true))]
    #[strum(props(type = "forall 1 'a discrete_set -> 'a range list"))]
    RangeDsRanges,
    #[strum(props(p = "Range", name = "flatten"))]
    #[strum(props(type = "forall 1 'a range list -> 'a list"))]
    RangeFlatten,
    #[strum(props(p = "Range", name = "GREATER_THAN", global = true))]
    #[strum(props(type = "forall 1 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "5"))]
    RangeGreaterThan,
    #[strum(props(p = "Range", name = "LESS_THAN", global = true))]
    #[strum(props(type = "forall 1 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "6"))]
    RangeLessThan,
    #[strum(props(p = "Range", name = "OPEN", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "7"))]
    RangeOpen,
    #[strum(props(p = "Range", name = "OPEN_CLOSED", global = true))]
    #[strum(props(type = "forall 1 'a * 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "8"))]
    RangeOpenClosed,
    #[strum(props(p = "Range", name = "POINT", global = true))]
    #[strum(props(type = "forall 1 'a -> 'a range"))]
    #[strum(props(constructor_ordinal = "9"))]
    RangePoint,
    #[strum(props(p = "Range", name = "toBag"))]
    #[strum(props(type = "forall 1 'a discrete_set -> 'a bag"))]
    RangeToBag,
    #[strum(props(p = "Range", name = "toList"))]
    #[strum(props(type = "forall 1 'a discrete_set -> 'a list"))]
    RangeToList,
    /// `real` is a synonym for `Real.fromInt`
    #[strum(props(name = "real", type = "int -> real", global = true))]
    Real,
    #[strum(props(p = "Real", name = "abs", type = "real -> real"))]
    RealAbs,
    #[strum(props(p = "Real", name = "ceil", global = true))]
    #[strum(props(type = "real -> int", throws = "Overflow"))]
    RealCeil,
    #[strum(props(p = "Real", name = "checkFloat"))]
    #[strum(props(type = "real -> real", throws = "Div, Overflow"))]
    RealCheckFloat,
    #[strum(props(p = "Real", name = "compare"))]
    #[strum(props(type = "real * real -> `order`", throws = "Unordered"))]
    RealCompare,
    #[strum(props(p = "Real", name = "copySign"))]
    #[strum(props(type = "real * real -> real"))]
    RealCopySign,
    #[strum(props(p = "Real", name = "/"))]
    #[strum(props(type = "real * real -> real"))]
    RealDivide,
    #[strum(props(p = "Real", name = "=", type = "real * real -> bool"))]
    RealEq,
    #[strum(props(p = "Real", name = "floor", global = true))]
    #[strum(props(type = "real -> int", throws = "Overflow"))]
    RealFloor,
    #[strum(props(p = "Real", name = "fmt"))]
    #[strum(props(type = "realfmt -> real -> string", throws = "Size"))]
    RealFmt,
    #[strum(props(p = "Real", name = "fromInt", type = "int -> real"))]
    RealFromInt,
    #[strum(props(p = "Real", name = "fromManExp"))]
    #[strum(props(type = "{exp:int, man:real} -> real"))]
    RealFromManExp,
    #[strum(props(p = "Real", name = "fromString"))]
    #[strum(props(type = "string -> real option"))]
    RealFromString,
    #[strum(props(p = "Real", name = ">=", type = "real * real -> bool"))]
    RealGe,
    #[strum(props(p = "Real", name = ">", type = "real * real -> bool"))]
    RealGt,
    #[strum(props(p = "Real", name = "isFinite", type = "real -> bool"))]
    RealIsFinite,
    #[strum(props(p = "Real", name = "isNan", type = "real -> bool"))]
    RealIsNan,
    #[strum(props(p = "Real", name = "isNormal", type = "real -> bool"))]
    RealIsNormal,
    #[strum(props(p = "Real", name = "<=", type = "real * real -> bool"))]
    RealLe,
    #[strum(props(p = "Real", name = "<", type = "real * real -> bool"))]
    RealLt,
    #[strum(props(p = "Real", name = "max", type = "real * real -> real"))]
    RealMax,
    #[strum(props(p = "Real", name = "maxFinite", type = "real"))]
    RealMaxFinite,
    #[strum(props(p = "Real", name = "min", type = "real * real -> real"))]
    RealMin,
    #[strum(props(p = "Real", name = "minNormalPos", type = "real"))]
    RealMinNormalPos,
    #[strum(props(p = "Real", name = "minPos", type = "real"))]
    RealMinPos,
    #[strum(props(p = "Real", name = "-", type = "real * real -> real"))]
    RealMinus,
    #[strum(props(p = "Real", name = "<>", type = "real * real -> bool"))]
    RealNe,
    #[strum(props(p = "Real", name = "negInf", type = "real"))]
    RealNegInf,
    #[strum(props(p = "Real", name = "~", type = "real -> real"))]
    RealNegate,
    #[strum(props(p = "Real", name = "+", type = "real * real -> real"))]
    RealPlus,
    #[strum(props(p = "Real", name = "posInf", type = "real"))]
    RealPosInf,
    #[strum(props(p = "Real", name = "precision", type = "int"))]
    RealPrecision,
    #[strum(props(p = "Real", name = "radix", type = "int"))]
    RealRadix,
    #[strum(props(p = "Real", name = "realCeil", type = "real -> real"))]
    RealRealCeil,
    #[strum(props(p = "Real", name = "realFloor", type = "real -> real"))]
    RealRealFloor,
    #[strum(props(p = "Real", name = "realMod", type = "real -> real"))]
    RealRealMod,
    #[strum(props(p = "Real", name = "realRound", type = "real -> real"))]
    RealRealRound,
    #[strum(props(p = "Real", name = "realTrunc", type = "real -> real"))]
    RealRealTrunc,
    #[strum(props(p = "Real", name = "rem", type = "real * real -> real"))]
    RealRem,
    #[strum(props(p = "Real", name = "round", global = true))]
    #[strum(props(type = "real -> int", throws = "Overflow"))]
    RealRound,
    #[strum(props(p = "Real", name = "sameSign"))]
    #[strum(props(type = "real * real -> bool"))]
    RealSameSign,
    #[strum(props(p = "Real", name = "scan"))]
    #[strum(props(
        type = "forall 1 ('a -> (char * 'a) option) -> 'a -> (real * 'a) \
                option"
    ))]
    RealScan,
    #[strum(props(p = "Real", name = "sign"))]
    #[strum(props(type = "real -> int", throws = "Domain"))]
    RealSign,
    #[strum(props(p = "Real", name = "signBit", type = "real -> bool"))]
    RealSignBit,
    #[strum(props(p = "Real", name = "split"))]
    #[strum(props(type = "real -> {frac:real, whole:real}"))]
    RealSplit,
    #[strum(props(p = "Real", name = "*", type = "real * real -> real"))]
    RealTimes,
    #[strum(props(p = "Real", name = "toManExp"))]
    #[strum(props(type = "real -> {man:real, exp:int}"))]
    RealToManExp,
    #[strum(props(p = "Real", name = "toString", type = "real -> string"))]
    RealToString,
    #[strum(props(p = "Real", name = "trunc", global = true))]
    #[strum(props(type = "real -> int", throws = "Overflow"))]
    RealTrunc,
    #[strum(props(p = "Real", name = "unordered"))]
    #[strum(props(type = "real * real -> bool"))]
    RealUnordered,
    #[strum(props(
        p = "Relational",
        name = "avg",
        global = "avg",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal bag -> decimal"))]
    RelationalAvgDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "avg",
        global = "avg",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal list -> decimal"))]
    RelationalAvgDecimalList,
    #[strum(props(
        p = "Relational",
        name = "avg",
        global = "avg",
        throws = "Empty"
    ))]
    #[strum(props(type = "int bag -> real"))]
    RelationalAvgIntBag,
    #[strum(props(
        p = "Relational",
        name = "avg",
        global = "avg",
        throws = "Empty"
    ))]
    #[strum(props(type = "int list -> real"))]
    RelationalAvgIntList,
    #[strum(props(p = "Relational", name = "avgOpt", global = "avgOpt"))]
    #[strum(props(type = "decimal bag -> decimal option"))]
    RelationalAvgOptDecimalBag,
    #[strum(props(p = "Relational", name = "avgOpt", global = "avgOpt"))]
    #[strum(props(type = "decimal list -> decimal option"))]
    RelationalAvgOptDecimalList,
    #[strum(props(p = "Relational", name = "avgOpt", global = "avgOpt"))]
    #[strum(props(type = "int bag -> real option"))]
    RelationalAvgOptIntBag,
    #[strum(props(p = "Relational", name = "avgOpt", global = "avgOpt"))]
    #[strum(props(type = "int list -> real option"))]
    RelationalAvgOptIntList,
    #[strum(props(p = "Relational", name = "avgOpt", global = "avgOpt"))]
    #[strum(props(type = "real bag -> real option"))]
    RelationalAvgOptRealBag,
    #[strum(props(p = "Relational", name = "avgOpt", global = "avgOpt"))]
    #[strum(props(type = "real list -> real option"))]
    RelationalAvgOptRealList,
    #[strum(props(
        p = "Relational",
        name = "avg",
        global = "avg",
        throws = "Empty"
    ))]
    #[strum(props(type = "real bag -> real"))]
    RelationalAvgRealBag,
    #[strum(props(
        p = "Relational",
        name = "avg",
        global = "avg",
        throws = "Empty"
    ))]
    #[strum(props(type = "real list -> real"))]
    RelationalAvgRealList,
    #[strum(props(p = "Relational", name = "avgSome", global = "avgSome"))]
    #[strum(props(type = "decimal option bag -> decimal option"))]
    RelationalAvgSomeDecimalBag,
    #[strum(props(p = "Relational", name = "avgSome", global = "avgSome"))]
    #[strum(props(type = "decimal option list -> decimal option"))]
    RelationalAvgSomeDecimalList,
    #[strum(props(p = "Relational", name = "avgSome", global = "avgSome"))]
    #[strum(props(type = "int option bag -> real option"))]
    RelationalAvgSomeIntBag,
    #[strum(props(p = "Relational", name = "avgSome", global = "avgSome"))]
    #[strum(props(type = "int option list -> real option"))]
    RelationalAvgSomeIntList,
    #[strum(props(p = "Relational", name = "avgSome", global = "avgSome"))]
    #[strum(props(type = "real option bag -> real option"))]
    RelationalAvgSomeRealBag,
    #[strum(props(p = "Relational", name = "avgSome", global = "avgSome"))]
    #[strum(props(type = "real option list -> real option"))]
    RelationalAvgSomeRealList,
    #[strum(props(p = "Relational", name = "compare", global = "compare"))]
    #[strum(props(type = "forall 1 'a * 'a -> `order`"))]
    RelationalCompare,
    #[strum(props(p = "Relational", name = "count", global = true))]
    #[strum(props(type = "forall 1 'a collection -> int"))]
    RelationalCount,
    #[strum(props(p = "Relational", name = "countSome", global = true))]
    #[strum(props(type = "forall 1 'a option collection -> int"))]
    RelationalCountSome,
    #[strum(props(p = "Relational", name = "empty", global = true))]
    #[strum(props(type = "forall 1 'a collection -> bool"))]
    RelationalEmpty,
    #[strum(props(p = "Relational", name = "iterate", global = true))]
    // The collection is a list or a bag, whichever the argument is, and
    // the result is the same.
    #[strum(props(type = "forall 1 'a collection \
                -> ('a collection * 'a collection -> 'a collection) \
                -> 'a collection"))]
    RelationalIterate,
    #[strum(props(p = "Relational", name = "max", global = true))]
    #[strum(props(type = "forall 1 'a collection -> 'a", throws = "Empty"))]
    RelationalMax,
    // `maxBy keyFn collection` gives the element for which `keyFn` gives
    // the greatest key. Where several are tied, and the collection is
    // unordered, which one it gives is not specified.
    #[strum(props(p = "Relational", name = "maxBy", global = true))]
    #[strum(props(
        type = "forall 2 ('a -> 'b) -> 'a collection -> 'a",
        throws = "Empty"
    ))]
    RelationalMaxBy,
    #[strum(props(p = "Relational", name = "maxOpt", global = true))]
    #[strum(props(type = "forall 1 'a collection -> 'a option"))]
    RelationalMaxOpt,
    #[strum(props(p = "Relational", name = "maxSome", global = true))]
    #[strum(props(type = "forall 1 'a option collection -> 'a option"))]
    RelationalMaxSome,
    #[strum(props(p = "Relational", name = "min", global = true))]
    #[strum(props(type = "forall 1 'a collection -> 'a", throws = "Empty"))]
    RelationalMin,
    // `minBy` is `maxBy` with the comparison reversed.
    #[strum(props(p = "Relational", name = "minBy", global = true))]
    #[strum(props(
        type = "forall 2 ('a -> 'b) -> 'a collection -> 'a",
        throws = "Empty"
    ))]
    RelationalMinBy,
    #[strum(props(p = "Relational", name = "minOpt", global = true))]
    #[strum(props(type = "forall 1 'a collection -> 'a option"))]
    RelationalMinOpt,
    #[strum(props(p = "Relational", name = "minSome", global = true))]
    #[strum(props(type = "forall 1 'a option collection -> 'a option"))]
    RelationalMinSome,
    #[strum(props(p = "Relational", name = "nonEmpty", global = true))]
    #[strum(props(type = "forall 1 'a collection -> bool"))]
    RelationalNonEmpty,
    #[strum(props(p = "Relational", name = "only", global = "only"))]
    #[strum(props(type = "forall 1 'a collection -> 'a", throws = "Empty"))]
    RelationalOnly,
    #[strum(props(
        p = "Relational",
        name = "stddevPop",
        global = "stddevPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal bag -> real"))]
    RelationalStddevPopDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPop",
        global = "stddevPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal list -> real"))]
    RelationalStddevPopDecimalList,
    #[strum(props(
        p = "Relational",
        name = "stddevPop",
        global = "stddevPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "int bag -> real"))]
    RelationalStddevPopIntBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPop",
        global = "stddevPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "int list -> real"))]
    RelationalStddevPopIntList,
    #[strum(props(
        p = "Relational",
        name = "stddevPopOpt",
        global = "stddevPopOpt"
    ))]
    #[strum(props(type = "decimal bag -> real option"))]
    RelationalStddevPopOptDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPopOpt",
        global = "stddevPopOpt"
    ))]
    #[strum(props(type = "decimal list -> real option"))]
    RelationalStddevPopOptDecimalList,
    #[strum(props(
        p = "Relational",
        name = "stddevPopOpt",
        global = "stddevPopOpt"
    ))]
    #[strum(props(type = "int bag -> real option"))]
    RelationalStddevPopOptIntBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPopOpt",
        global = "stddevPopOpt"
    ))]
    #[strum(props(type = "int list -> real option"))]
    RelationalStddevPopOptIntList,
    #[strum(props(
        p = "Relational",
        name = "stddevPopOpt",
        global = "stddevPopOpt"
    ))]
    #[strum(props(type = "real bag -> real option"))]
    RelationalStddevPopOptRealBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPopOpt",
        global = "stddevPopOpt"
    ))]
    #[strum(props(type = "real list -> real option"))]
    RelationalStddevPopOptRealList,
    #[strum(props(
        p = "Relational",
        name = "stddevPop",
        global = "stddevPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "real bag -> real"))]
    RelationalStddevPopRealBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPop",
        global = "stddevPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "real list -> real"))]
    RelationalStddevPopRealList,
    #[strum(props(
        p = "Relational",
        name = "stddevPopSome",
        global = "stddevPopSome"
    ))]
    #[strum(props(type = "decimal option bag -> real option"))]
    RelationalStddevPopSomeDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPopSome",
        global = "stddevPopSome"
    ))]
    #[strum(props(type = "decimal option list -> real option"))]
    RelationalStddevPopSomeDecimalList,
    #[strum(props(
        p = "Relational",
        name = "stddevPopSome",
        global = "stddevPopSome"
    ))]
    #[strum(props(type = "int option bag -> real option"))]
    RelationalStddevPopSomeIntBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPopSome",
        global = "stddevPopSome"
    ))]
    #[strum(props(type = "int option list -> real option"))]
    RelationalStddevPopSomeIntList,
    #[strum(props(
        p = "Relational",
        name = "stddevPopSome",
        global = "stddevPopSome"
    ))]
    #[strum(props(type = "real option bag -> real option"))]
    RelationalStddevPopSomeRealBag,
    #[strum(props(
        p = "Relational",
        name = "stddevPopSome",
        global = "stddevPopSome"
    ))]
    #[strum(props(type = "real option list -> real option"))]
    RelationalStddevPopSomeRealList,
    #[strum(props(
        p = "Relational",
        name = "stddevSamp",
        global = "stddevSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal bag -> real"))]
    RelationalStddevSampDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSamp",
        global = "stddevSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal list -> real"))]
    RelationalStddevSampDecimalList,
    #[strum(props(
        p = "Relational",
        name = "stddevSamp",
        global = "stddevSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "int bag -> real"))]
    RelationalStddevSampIntBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSamp",
        global = "stddevSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "int list -> real"))]
    RelationalStddevSampIntList,
    #[strum(props(
        p = "Relational",
        name = "stddevSampOpt",
        global = "stddevSampOpt"
    ))]
    #[strum(props(type = "decimal bag -> real option"))]
    RelationalStddevSampOptDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSampOpt",
        global = "stddevSampOpt"
    ))]
    #[strum(props(type = "decimal list -> real option"))]
    RelationalStddevSampOptDecimalList,
    #[strum(props(
        p = "Relational",
        name = "stddevSampOpt",
        global = "stddevSampOpt"
    ))]
    #[strum(props(type = "int bag -> real option"))]
    RelationalStddevSampOptIntBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSampOpt",
        global = "stddevSampOpt"
    ))]
    #[strum(props(type = "int list -> real option"))]
    RelationalStddevSampOptIntList,
    #[strum(props(
        p = "Relational",
        name = "stddevSampOpt",
        global = "stddevSampOpt"
    ))]
    #[strum(props(type = "real bag -> real option"))]
    RelationalStddevSampOptRealBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSampOpt",
        global = "stddevSampOpt"
    ))]
    #[strum(props(type = "real list -> real option"))]
    RelationalStddevSampOptRealList,
    #[strum(props(
        p = "Relational",
        name = "stddevSamp",
        global = "stddevSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "real bag -> real"))]
    RelationalStddevSampRealBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSamp",
        global = "stddevSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "real list -> real"))]
    RelationalStddevSampRealList,
    #[strum(props(
        p = "Relational",
        name = "stddevSampSome",
        global = "stddevSampSome"
    ))]
    #[strum(props(type = "decimal option bag -> real option"))]
    RelationalStddevSampSomeDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSampSome",
        global = "stddevSampSome"
    ))]
    #[strum(props(type = "decimal option list -> real option"))]
    RelationalStddevSampSomeDecimalList,
    #[strum(props(
        p = "Relational",
        name = "stddevSampSome",
        global = "stddevSampSome"
    ))]
    #[strum(props(type = "int option bag -> real option"))]
    RelationalStddevSampSomeIntBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSampSome",
        global = "stddevSampSome"
    ))]
    #[strum(props(type = "int option list -> real option"))]
    RelationalStddevSampSomeIntList,
    #[strum(props(
        p = "Relational",
        name = "stddevSampSome",
        global = "stddevSampSome"
    ))]
    #[strum(props(type = "real option bag -> real option"))]
    RelationalStddevSampSomeRealBag,
    #[strum(props(
        p = "Relational",
        name = "stddevSampSome",
        global = "stddevSampSome"
    ))]
    #[strum(props(type = "real option list -> real option"))]
    RelationalStddevSampSomeRealList,
    #[strum(props(p = "Relational", name = "sum", global = true))]
    #[strum(props(type = "forall 1 'a collection -> 'a"))]
    RelationalSum,
    // Type-specific instances of the overloaded `sum`, chosen by the
    // resolver so plans read `Relational.sum$int`/`$real`, as in morel-java.
    // They are internal (no structure `p`, not global): the resolver
    // references them directly, and `plan_label` supplies their label.
    #[strum(props(name = "sum$decimal", throws = "Overflow"))]
    #[strum(props(type = "decimal bag -> decimal"))]
    RelationalSumDecimal,
    #[strum(props(name = "sum$int"))]
    #[strum(props(type = "int bag -> int"))]
    RelationalSumInt,
    #[strum(props(
        p = "Relational",
        name = "sumOpt",
        global = true,
        throws = "Overflow"
    ))]
    #[strum(props(type = "forall 1 'a collection -> 'a option"))]
    RelationalSumOpt,
    #[strum(props(name = "sumOpt$decimal", throws = "Overflow"))]
    #[strum(props(type = "decimal bag -> decimal option"))]
    RelationalSumOptDecimal,
    #[strum(props(name = "sumOpt$int"))]
    #[strum(props(type = "int bag -> int option"))]
    RelationalSumOptInt,
    #[strum(props(name = "sumOpt$real"))]
    #[strum(props(type = "real bag -> real option"))]
    RelationalSumOptReal,
    #[strum(props(name = "sum$real"))]
    #[strum(props(type = "real bag -> real"))]
    RelationalSumReal,
    #[strum(props(
        p = "Relational",
        name = "sumSome",
        global = true,
        throws = "Overflow"
    ))]
    #[strum(props(type = "forall 1 'a option collection -> 'a option"))]
    RelationalSumSome,
    #[strum(props(
        p = "Relational",
        name = "varPop",
        global = "varPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal bag -> real"))]
    RelationalVarPopDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "varPop",
        global = "varPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal list -> real"))]
    RelationalVarPopDecimalList,
    #[strum(props(
        p = "Relational",
        name = "varPop",
        global = "varPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "int bag -> real"))]
    RelationalVarPopIntBag,
    #[strum(props(
        p = "Relational",
        name = "varPop",
        global = "varPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "int list -> real"))]
    RelationalVarPopIntList,
    #[strum(props(p = "Relational", name = "varPopOpt", global = "varPopOpt"))]
    #[strum(props(type = "decimal bag -> real option"))]
    RelationalVarPopOptDecimalBag,
    #[strum(props(p = "Relational", name = "varPopOpt", global = "varPopOpt"))]
    #[strum(props(type = "decimal list -> real option"))]
    RelationalVarPopOptDecimalList,
    #[strum(props(p = "Relational", name = "varPopOpt", global = "varPopOpt"))]
    #[strum(props(type = "int bag -> real option"))]
    RelationalVarPopOptIntBag,
    #[strum(props(p = "Relational", name = "varPopOpt", global = "varPopOpt"))]
    #[strum(props(type = "int list -> real option"))]
    RelationalVarPopOptIntList,
    #[strum(props(p = "Relational", name = "varPopOpt", global = "varPopOpt"))]
    #[strum(props(type = "real bag -> real option"))]
    RelationalVarPopOptRealBag,
    #[strum(props(p = "Relational", name = "varPopOpt", global = "varPopOpt"))]
    #[strum(props(type = "real list -> real option"))]
    RelationalVarPopOptRealList,
    #[strum(props(
        p = "Relational",
        name = "varPop",
        global = "varPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "real bag -> real"))]
    RelationalVarPopRealBag,
    #[strum(props(
        p = "Relational",
        name = "varPop",
        global = "varPop",
        throws = "Empty"
    ))]
    #[strum(props(type = "real list -> real"))]
    RelationalVarPopRealList,
    #[strum(props(
        p = "Relational",
        name = "varPopSome",
        global = "varPopSome"
    ))]
    #[strum(props(type = "decimal option bag -> real option"))]
    RelationalVarPopSomeDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "varPopSome",
        global = "varPopSome"
    ))]
    #[strum(props(type = "decimal option list -> real option"))]
    RelationalVarPopSomeDecimalList,
    #[strum(props(
        p = "Relational",
        name = "varPopSome",
        global = "varPopSome"
    ))]
    #[strum(props(type = "int option bag -> real option"))]
    RelationalVarPopSomeIntBag,
    #[strum(props(
        p = "Relational",
        name = "varPopSome",
        global = "varPopSome"
    ))]
    #[strum(props(type = "int option list -> real option"))]
    RelationalVarPopSomeIntList,
    #[strum(props(
        p = "Relational",
        name = "varPopSome",
        global = "varPopSome"
    ))]
    #[strum(props(type = "real option bag -> real option"))]
    RelationalVarPopSomeRealBag,
    #[strum(props(
        p = "Relational",
        name = "varPopSome",
        global = "varPopSome"
    ))]
    #[strum(props(type = "real option list -> real option"))]
    RelationalVarPopSomeRealList,
    #[strum(props(
        p = "Relational",
        name = "varSamp",
        global = "varSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal bag -> real"))]
    RelationalVarSampDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "varSamp",
        global = "varSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "decimal list -> real"))]
    RelationalVarSampDecimalList,
    #[strum(props(
        p = "Relational",
        name = "varSamp",
        global = "varSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "int bag -> real"))]
    RelationalVarSampIntBag,
    #[strum(props(
        p = "Relational",
        name = "varSamp",
        global = "varSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "int list -> real"))]
    RelationalVarSampIntList,
    #[strum(props(
        p = "Relational",
        name = "varSampOpt",
        global = "varSampOpt"
    ))]
    #[strum(props(type = "decimal bag -> real option"))]
    RelationalVarSampOptDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "varSampOpt",
        global = "varSampOpt"
    ))]
    #[strum(props(type = "decimal list -> real option"))]
    RelationalVarSampOptDecimalList,
    #[strum(props(
        p = "Relational",
        name = "varSampOpt",
        global = "varSampOpt"
    ))]
    #[strum(props(type = "int bag -> real option"))]
    RelationalVarSampOptIntBag,
    #[strum(props(
        p = "Relational",
        name = "varSampOpt",
        global = "varSampOpt"
    ))]
    #[strum(props(type = "int list -> real option"))]
    RelationalVarSampOptIntList,
    #[strum(props(
        p = "Relational",
        name = "varSampOpt",
        global = "varSampOpt"
    ))]
    #[strum(props(type = "real bag -> real option"))]
    RelationalVarSampOptRealBag,
    #[strum(props(
        p = "Relational",
        name = "varSampOpt",
        global = "varSampOpt"
    ))]
    #[strum(props(type = "real list -> real option"))]
    RelationalVarSampOptRealList,
    #[strum(props(
        p = "Relational",
        name = "varSamp",
        global = "varSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "real bag -> real"))]
    RelationalVarSampRealBag,
    #[strum(props(
        p = "Relational",
        name = "varSamp",
        global = "varSamp",
        throws = "Empty"
    ))]
    #[strum(props(type = "real list -> real"))]
    RelationalVarSampRealList,
    #[strum(props(
        p = "Relational",
        name = "varSampSome",
        global = "varSampSome"
    ))]
    #[strum(props(type = "decimal option bag -> real option"))]
    RelationalVarSampSomeDecimalBag,
    #[strum(props(
        p = "Relational",
        name = "varSampSome",
        global = "varSampSome"
    ))]
    #[strum(props(type = "decimal option list -> real option"))]
    RelationalVarSampSomeDecimalList,
    #[strum(props(
        p = "Relational",
        name = "varSampSome",
        global = "varSampSome"
    ))]
    #[strum(props(type = "int option bag -> real option"))]
    RelationalVarSampSomeIntBag,
    #[strum(props(
        p = "Relational",
        name = "varSampSome",
        global = "varSampSome"
    ))]
    #[strum(props(type = "int option list -> real option"))]
    RelationalVarSampSomeIntList,
    #[strum(props(
        p = "Relational",
        name = "varSampSome",
        global = "varSampSome"
    ))]
    #[strum(props(type = "real option bag -> real option"))]
    RelationalVarSampSomeRealBag,
    #[strum(props(
        p = "Relational",
        name = "varSampSome",
        global = "varSampSome"
    ))]
    #[strum(props(type = "real option list -> real option"))]
    RelationalVarSampSomeRealList,
    #[strum(props(p = "String", name = "^", alias = "op ^", global = true))]
    #[strum(props(type = "string * string -> string"))]
    StringCaret,
    #[strum(props(p = "String", name = "collate"))]
    #[strum(props(
        type = "(char * char -> `order`) -> string * string -> `order`"
    ))]
    StringCollate,
    #[strum(props(p = "String", name = "compare"))]
    #[strum(props(type = "string * string -> `order`"))]
    StringCompare,
    #[strum(props(p = "String", name = "concat", global = true))]
    #[strum(props(type = "string list -> string"))]
    StringConcat,
    #[strum(props(p = "String", name = "concatWith"))]
    #[strum(props(type = "string -> string list -> string"))]
    StringConcatWith,
    #[strum(props(p = "StringCvt", name = "dropl"))]
    #[strum(props(
        type = "forall 1 (char -> bool) -> ('a -> (char * 'a) option) -> 'a -> 'a"
    ))]
    StringCvtDropl,
    #[strum(props(p = "StringCvt", name = "padLeft"))]
    #[strum(props(type = "char -> int -> string -> string"))]
    StringCvtPadLeft,
    #[strum(props(p = "StringCvt", name = "padRight"))]
    #[strum(props(type = "char -> int -> string -> string"))]
    StringCvtPadRight,
    #[strum(props(p = "StringCvt", name = "BIN", global = true))]
    #[strum(props(type = "`radix`"))]
    #[strum(props(constructor_ordinal = "0"))]
    StringCvtRadixBin,
    #[strum(props(p = "StringCvt", name = "DEC", global = true))]
    #[strum(props(type = "`radix`"))]
    #[strum(props(constructor_ordinal = "1"))]
    StringCvtRadixDec,
    #[strum(props(p = "StringCvt", name = "HEX", global = true))]
    #[strum(props(type = "`radix`"))]
    #[strum(props(constructor_ordinal = "2"))]
    StringCvtRadixHex,
    #[strum(props(p = "StringCvt", name = "OCT", global = true))]
    #[strum(props(type = "`radix`"))]
    #[strum(props(constructor_ordinal = "3"))]
    StringCvtRadixOct,
    #[strum(props(p = "StringCvt", name = "EXACT", global = true))]
    #[strum(props(type = "`realfmt`"))]
    #[strum(props(constructor_ordinal = "0"))]
    StringCvtRealfmtExact,
    #[strum(props(p = "StringCvt", name = "FIX", global = true))]
    #[strum(props(type = "int option -> realfmt"))]
    #[strum(props(constructor_ordinal = "1"))]
    StringCvtRealfmtFix,
    #[strum(props(p = "StringCvt", name = "GEN", global = true))]
    #[strum(props(type = "int option -> realfmt"))]
    #[strum(props(constructor_ordinal = "2"))]
    StringCvtRealfmtGen,
    #[strum(props(p = "StringCvt", name = "SCI", global = true))]
    #[strum(props(type = "int option -> realfmt"))]
    #[strum(props(constructor_ordinal = "3"))]
    StringCvtRealfmtSci,
    #[strum(props(p = "StringCvt", name = "scanString"))]
    #[strum(props(
        type = "forall 2 (('a -> (char * 'a) option) -> 'a -> ('b * 'a) \
                option) -> string -> 'b option"
    ))]
    StringCvtScanString,
    #[strum(props(p = "StringCvt", name = "skipWS"))]
    #[strum(props(type = "forall 1 ('a -> (char * 'a) option) -> 'a -> 'a"))]
    StringCvtSkipWs,
    #[strum(props(p = "StringCvt", name = "splitl"))]
    #[strum(props(
        type = "forall 1 (char -> bool) -> ('a -> (char * 'a) option) -> 'a \
                -> string * 'a"
    ))]
    StringCvtSplitl,
    #[strum(props(p = "StringCvt", name = "takel"))]
    #[strum(props(
        type = "forall 1 (char -> bool) -> ('a -> (char * 'a) option) -> 'a \
                -> string"
    ))]
    StringCvtTakel,
    #[strum(props(p = "String", name = "="))]
    #[strum(props(type = "string * string -> bool"))]
    StringEq,
    #[strum(props(p = "String", name = "explode", global = true))]
    #[strum(props(type = "string -> char list"))]
    StringExplode,
    #[strum(props(p = "String", name = "extract", throws = "Subscript"))]
    #[strum(props(type = "string * int * int option -> string"))]
    StringExtract,
    #[strum(props(p = "String", name = "fields", global = "fields"))]
    #[strum(props(type = "(char -> bool) -> string -> string list"))]
    StringFields,
    #[strum(props(p = "String", name = "fromCString"))]
    #[strum(props(type = "string -> string option"))]
    StringFromCString,
    #[strum(props(p = "String", name = "fromString"))]
    #[strum(props(type = "string -> string option"))]
    StringFromString,
    #[strum(props(p = "String", name = ">="))]
    #[strum(props(type = "string * string -> bool"))]
    StringGe,
    #[strum(props(p = "String", name = ">"))]
    #[strum(props(type = "string * string -> bool"))]
    StringGt,
    #[strum(props(p = "String", name = "implode", global = true))]
    #[strum(props(type = "char list -> string"))]
    StringImplode,
    #[strum(props(p = "String", name = "isPrefix"))]
    #[strum(props(type = "string -> string -> bool"))]
    StringIsPrefix,
    #[strum(props(p = "String", name = "isSubstring"))]
    #[strum(props(type = "string -> string -> bool"))]
    StringIsSubstring,
    #[strum(props(p = "String", name = "isSuffix"))]
    #[strum(props(type = "string -> string -> bool"))]
    StringIsSuffix,
    #[strum(props(p = "String", name = "<="))]
    #[strum(props(type = "string * string -> bool"))]
    StringLe,
    #[strum(props(p = "String", name = "<"))]
    #[strum(props(type = "string * string -> bool"))]
    StringLt,
    #[strum(props(p = "String", name = "map"))]
    #[strum(props(type = "(char -> char) -> string -> string"))]
    StringMap,
    #[strum(props(p = "String", name = "maxSize", type = "int"))]
    StringMaxSize,
    #[strum(props(p = "String", name = "<>"))]
    #[strum(props(type = "string * string -> bool"))]
    StringNe,
    #[strum(props(p = "String", name = "scan"))]
    #[strum(props(
        type = "forall 1 ('a -> (char * 'a) option) -> 'a -> (string * 'a) \
                option"
    ))]
    StringScan,
    #[strum(props(p = "String", name = "size", global = true))]
    #[strum(props(type = "string -> int"))]
    StringSize,
    #[strum(props(p = "String", name = "str", global = true))]
    #[strum(props(type = "char -> string"))]
    StringStr,
    #[strum(props(p = "String", name = "sub", throws = "Subscript"))]
    #[strum(props(type = "string * int -> char"))]
    StringSub,
    #[strum(props(p = "String", name = "substring", global = true))]
    #[strum(props(type = "string * int * int -> string"))]
    #[strum(props(throws = "Subscript"))]
    StringSubstring,
    #[strum(props(p = "String", name = "toCString"))]
    #[strum(props(type = "string -> string"))]
    StringToCString,
    #[strum(props(p = "String", name = "toString"))]
    #[strum(props(type = "string -> string"))]
    StringToString,
    #[strum(props(p = "String", name = "tokens", global = "tokens"))]
    #[strum(props(type = "(char -> bool) -> string -> string list"))]
    StringTokens,
    #[strum(props(p = "String", name = "translate"))]
    #[strum(props(type = "(char -> string) -> string -> string"))]
    StringTranslate,
    #[strum(props(p = "Sys", name = "clearEnv"))]
    #[strum(props(type = "unit -> unit"))]
    SysClearEnv,
    #[strum(props(p = "Sys", name = "colorSchemes"))]
    #[strum(props(
        type = "unit -> {comment:string, constant:string, error:string, \
                identifier:string, keyword:string, name:string, \
                numeric:string, string:string, symbol:string, \
                typeVar:string} list"
    ))]
    SysColorSchemes,
    #[strum(props(p = "Sys", name = "deduceColorScheme"))]
    #[strum(props(type = "unit -> string"))]
    SysDeduceColorScheme,
    #[strum(props(p = "Sys", name = "env", global = true))]
    #[strum(props(type = "unit -> (string * string) list"))]
    SysEnv,
    /// `Sys.file` — a session-bound progressive record value
    /// representing the file system under the `directory` property.
    /// The type widens as fields are accessed.
    #[strum(props(p = "Sys", name = "file", global = true))]
    #[strum(props(type = "{...}"))]
    SysFile,
    #[strum(props(p = "Sys", name = "parseTree"))]
    #[strum(props(type = "string -> string", throws = "Fail"))]
    SysParseTree,
    #[strum(props(p = "Sys", name = "plan", global = true))]
    #[strum(props(type = "unit -> string"))]
    SysPlan,
    #[strum(props(p = "Sys", name = "planEx"))]
    #[strum(props(type = "string -> string"))]
    SysPlanEx,
    /// `Sys.planOf e` is the plan of `e`, and `e` is not evaluated.
    /// The resolver expands it into a string literal; see
    /// `resolver::plan_of`. This implementation runs only where
    /// `Sys.planOf` is used as a value rather than applied to an
    /// expression -- passed to `map`, say -- which it cannot serve,
    /// because by then the expression is gone and only its value
    /// remains.
    #[strum(props(p = "Sys", name = "planOf"))]
    #[strum(props(type = "forall 1 'a -> string"))]
    SysPlanOf,
    #[strum(props(p = "Sys", name = "set", global = true))]
    #[strum(props(type = "forall 1 string * 'a -> unit", throws = "Fail"))]
    SysSet,
    #[strum(props(p = "Sys", name = "show", global = true))]
    #[strum(props(type = "string -> string", throws = "Fail"))]
    SysShow,
    #[strum(props(p = "Sys", name = "showAll", global = true))]
    #[strum(props(type = "unit -> (string * string) list"))]
    SysShowAll,
    #[strum(props(p = "Sys", name = "unset", global = true))]
    #[strum(props(type = "string -> unit", throws = "Fail"))]
    SysUnset,
    /// Test-only aggregate `Test.bagSum`, of type `'a bag -> 'a`.
    #[strum(props(p = "Test", name = "bagSum"))]
    #[strum(props(type = "forall 1 'a bag -> 'a"))]
    TestBagSum,
    /// Test-only function `Test.foo`, of type `int -> int`.
    #[strum(props(p = "Test", name = "foo", type = "int -> int"))]
    TestFoo,
    /// Test-only function `Test.highlight`, of type `string -> string`.
    /// Returns the shell highlighter's classification of its argument,
    /// so that `script/highlight.smli` can assert it.
    #[strum(props(p = "Test", name = "highlight", type = "string -> string"))]
    TestHighlight,
    /// Test-only aggregate `Test.listSum`, of type `'a list -> 'a`.
    #[strum(props(p = "Test", name = "listSum"))]
    #[strum(props(type = "forall 1 'a list -> 'a"))]
    TestListSum,
    /// Test-only overloaded aggregate `Test.overCount`. The bag variant
    /// returns the count; the list variant returns count + 1000, so tests
    /// can verify which variant the `over`/`into` aggregate dispatch
    /// selected for the input collection kind.
    #[strum(props(p = "Test", name = "overCount", global = "overCount"))]
    #[strum(props(type = "forall 1 'a bag -> int"))]
    TestOverCountBag,
    #[strum(props(p = "Test", name = "overCount", global = "overCount"))]
    #[strum(props(type = "forall 1 'a list -> int"))]
    TestOverCountList,
    /// Test-only aggregate `Test.overSum`, overloaded over both bag and
    /// list; both variants sum.
    #[strum(props(p = "Test", name = "overSum"))]
    #[strum(props(type = "forall 1 'a bag -> 'a"))]
    TestOverSum,
    /// Test-only function `Test.tick`, of type `'a -> 'a`. Returns its
    /// argument, and adds one to a counter that `Test.ticks` reads; so a
    /// test can count how many times an expression is evaluated. Raises
    /// `Fail` if `Test.zeroTicks` has not been called in this session.
    #[strum(props(p = "Test", name = "tick", type = "forall 1 'a -> 'a"))]
    #[strum(props(throws = "Fail"))]
    TestTick,
    /// Test-only function `Test.ticks`, of type `unit -> int`. Returns how
    /// many times `Test.tick` has been called since `Test.zeroTicks` was
    /// last called. Raises `Fail` if `Test.zeroTicks` has not been called.
    #[strum(props(p = "Test", name = "ticks", type = "unit -> int"))]
    #[strum(props(throws = "Fail"))]
    TestTicks,
    /// Test-only function `Test.zeroTicks`, of type `unit -> unit`. Sets to
    /// zero the counter that `Test.tick` increments and `Test.ticks` reads.
    #[strum(props(p = "Test", name = "zeroTicks", type = "unit -> unit"))]
    TestZeroTicks,
    /// `Time.+ (t1, t2)`: time addition.
    #[strum(props(p = "Time", name = "+", type = "time * time -> time"))]
    TimeAdd,
    /// `Time.compare (t1, t2)`: returns LESS, EQUAL, GREATER.
    #[strum(props(p = "Time", name = "compare"))]
    #[strum(props(type = "time * time -> `order`"))]
    TimeCompare,
    /// `Time.fmt n t`: formats `t` as decimal seconds with `n` fractional
    /// digits.
    #[strum(props(p = "Time", name = "fmt", throws = "Size"))]
    #[strum(props(type = "int -> time -> string"))]
    TimeFmt,
    /// `Time.fromMicroseconds n`: time from microseconds.
    #[strum(props(p = "Time", name = "fromMicroseconds"))]
    #[strum(props(type = "int -> time"))]
    TimeFromMicroseconds,
    /// `Time.fromMilliseconds n`: time from milliseconds.
    #[strum(props(p = "Time", name = "fromMilliseconds"))]
    #[strum(props(type = "int -> time"))]
    TimeFromMilliseconds,
    /// `Time.fromNanoseconds n`: time from nanoseconds.
    #[strum(props(p = "Time", name = "fromNanoseconds"))]
    #[strum(props(type = "int -> time"))]
    TimeFromNanoseconds,
    /// `Time.fromReal r`: converts seconds to time. Raises `Time` on
    /// NaN or infinity.
    #[strum(props(p = "Time", name = "fromReal", throws = "Time"))]
    #[strum(props(type = "real -> time"))]
    TimeFromReal,
    /// `Time.fromSeconds n`: time from seconds.
    #[strum(props(p = "Time", name = "fromSeconds"))]
    #[strum(props(type = "int -> time"))]
    TimeFromSeconds,
    /// `Time.fromString s`: parse a decimal-seconds string.
    #[strum(props(p = "Time", name = "fromString"))]
    #[strum(props(type = "string -> time option"))]
    TimeFromString,
    /// `Time.>= (t1, t2)`.
    #[strum(props(p = "Time", name = ">=", type = "time * time -> bool"))]
    TimeGe,
    /// `Time.> (t1, t2)`.
    #[strum(props(p = "Time", name = ">", type = "time * time -> bool"))]
    TimeGt,
    /// `Time.<= (t1, t2)`.
    #[strum(props(p = "Time", name = "<=", type = "time * time -> bool"))]
    TimeLe,
    /// `Time.< (t1, t2)`.
    #[strum(props(p = "Time", name = "<", type = "time * time -> bool"))]
    TimeLt,
    /// `Time.now ()`: current time. Honors the `now` property for
    /// deterministic tests.
    #[strum(props(p = "Time", name = "now"))]
    #[strum(props(type = "unit -> time"))]
    TimeNow,
    /// `Time.- (t1, t2)`: time subtraction.
    #[strum(props(p = "Time", name = "scan", throws = "Time"))]
    #[strum(props(
        type = "forall 1 ('a -> (char * 'a) option) -> 'a -> (time * 'a) \
                option"
    ))]
    TimeScan,
    #[strum(props(p = "Time", name = "-", type = "time * time -> time"))]
    TimeSub,
    /// `Time.toMicroseconds t`: returns microseconds.
    #[strum(props(p = "Time", name = "toMicroseconds"))]
    #[strum(props(type = "time -> int"))]
    TimeToMicroseconds,
    /// `Time.toMilliseconds t`: returns milliseconds.
    #[strum(props(p = "Time", name = "toMilliseconds"))]
    #[strum(props(type = "time -> int"))]
    TimeToMilliseconds,
    /// `Time.toNanoseconds t`: returns nanoseconds.
    #[strum(props(p = "Time", name = "toNanoseconds"))]
    #[strum(props(type = "time -> int"))]
    TimeToNanoseconds,
    /// `Time.toReal t`: converts time to seconds as a real.
    #[strum(props(p = "Time", name = "toReal"))]
    #[strum(props(type = "time -> real"))]
    TimeToReal,
    /// `Time.toSeconds t`: returns seconds.
    #[strum(props(p = "Time", name = "toSeconds"))]
    #[strum(props(type = "time -> int"))]
    TimeToSeconds,
    /// `Time.toString t`: equivalent to `fmt 3 t`.
    #[strum(props(p = "Time", name = "toString"))]
    #[strum(props(type = "time -> string"))]
    TimeToString,
    /// `Time.zeroTime`: the zero time value.
    #[strum(props(p = "Time", name = "zeroTime"))]
    #[strum(props(type = "time"))]
    TimeZeroTime,
    /// `Variant.BAG`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "BAG", global = true))]
    #[strum(props(type = "variant list -> variant"))]
    #[strum(props(constructor_ordinal = "7"))]
    VariantBag,
    /// `Variant.BOOL`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "BOOL", global = true))]
    #[strum(props(type = "bool -> variant"))]
    #[strum(props(constructor_ordinal = "1"))]
    VariantBool,
    /// `Variant.CHAR`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "CHAR", global = true))]
    #[strum(props(type = "char -> variant"))]
    #[strum(props(constructor_ordinal = "4"))]
    VariantChar,
    /// `Variant.CONSTANT`: a constructor of the `variant` datatype that
    /// represents a nullary constructor of any datatype, given by name.
    #[strum(props(p = "Variant", name = "CONSTANT", global = true))]
    #[strum(props(type = "string -> variant", throws = "Fail"))]
    #[strum(props(constructor_ordinal = "12"))]
    VariantConstant,
    /// `Variant.CONSTRUCT`: a constructor of the `variant` datatype that
    /// represents a unary constructor of any datatype, given by name and
    /// payload.
    #[strum(props(p = "Variant", name = "CONSTRUCT", global = true))]
    #[strum(props(type = "string * variant -> variant", throws = "Fail"))]
    #[strum(props(constructor_ordinal = "13"))]
    VariantConstruct,
    /// `Variant.INT`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "INT", global = true))]
    #[strum(props(type = "int -> variant"))]
    #[strum(props(constructor_ordinal = "2"))]
    VariantInt,
    /// `Variant.LIST`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "LIST", global = true))]
    #[strum(props(type = "variant list -> variant"))]
    #[strum(props(constructor_ordinal = "6"))]
    VariantList,
    /// `Variant.VARIANT_NONE`: a nullary constructor representing `NONE`
    /// of any option type.
    #[strum(props(p = "Variant", name = "VARIANT_NONE", global = true))]
    #[strum(props(type = "variant"))]
    #[strum(props(constructor_ordinal = "9"))]
    VariantNone,
    /// `Variant.parse s`: the inverse of `Variant.print`; parses a
    /// construction-expression string into the corresponding variant.
    #[strum(props(p = "Variant", name = "parse"))]
    #[strum(props(type = "string -> variant", throws = "Fail"))]
    VariantParse,
    /// `Variant.print v`: serialises a variant to the construction
    /// expression that would build it.
    #[strum(props(p = "Variant", name = "print"))]
    #[strum(props(type = "variant -> string"))]
    VariantPrint,
    /// `Variant.REAL`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "REAL", global = true))]
    #[strum(props(type = "real -> variant"))]
    #[strum(props(constructor_ordinal = "3"))]
    VariantReal,
    /// `Variant.RECORD`: a constructor of the `variant` datatype that
    /// wraps a list of `(label, variant)` pairs as a record value.
    #[strum(props(p = "Variant", name = "RECORD", global = true))]
    #[strum(props(type = "(string * variant) list -> variant"))]
    #[strum(props(constructor_ordinal = "11"))]
    VariantRecord,
    /// `Variant.VARIANT_SOME`: a unary constructor representing `SOME v`
    /// where `v` is itself a variant.
    #[strum(props(p = "Variant", name = "VARIANT_SOME", global = true))]
    #[strum(props(type = "variant -> variant"))]
    #[strum(props(constructor_ordinal = "10"))]
    VariantSome,
    /// `Variant.STRING`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "STRING", global = true))]
    #[strum(props(type = "string -> variant"))]
    #[strum(props(constructor_ordinal = "5"))]
    VariantString,
    /// `Variant.UNIT`: a nullary constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "UNIT", global = true))]
    #[strum(props(type = "variant"))]
    #[strum(props(constructor_ordinal = "0"))]
    VariantUnit,
    /// `Variant.VECTOR`: a constructor of the `variant` datatype.
    #[strum(props(p = "Variant", name = "VECTOR", global = true))]
    #[strum(props(type = "variant list -> variant"))]
    #[strum(props(constructor_ordinal = "8"))]
    VariantVector,
    /// `vector` is a synonym for `Vector.fromList`
    #[strum(props(name = "vector", global = true, throws = "Size"))]
    #[strum(props(type = "forall 1 'a list -> 'a vector"))]
    Vector,
    #[strum(props(p = "Vector", name = "all"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a vector -> bool"))]
    VectorAll,
    #[strum(props(p = "Vector", name = "app"))]
    #[strum(props(type = "forall 1 ('a -> unit) -> 'a vector -> unit"))]
    VectorApp,
    #[strum(props(p = "Vector", name = "appi"))]
    #[strum(props(type = "forall 1 (int * 'a -> unit) -> 'a vector -> unit"))]
    VectorAppi,
    #[strum(props(p = "Vector", name = "collate"))]
    #[strum(props(
        type = "forall 1 ('a * 'a -> `order`) -> 'a vector * 'a vector -> \
                `order`"
    ))]
    VectorCollate,
    #[strum(props(p = "Vector", name = "concat", throws = "Size"))]
    #[strum(props(type = "forall 1 'a vector list -> 'a vector"))]
    VectorConcat,
    #[strum(props(p = "Vector", name = "exists"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a vector -> bool"))]
    VectorExists,
    #[strum(props(p = "Vector", name = "find"))]
    #[strum(props(type = "forall 1 ('a -> bool) -> 'a vector -> 'a option"))]
    VectorFind,
    #[strum(props(p = "Vector", name = "findi"))]
    #[strum(props(
        type = "forall 1 (int * 'a -> bool) -> 'a vector -> (int * 'a) option"
    ))]
    VectorFindi,
    #[strum(props(p = "Vector", name = "foldl"))]
    #[strum(props(type = "forall 2 ('a * 'b -> 'b) -> 'b -> 'a vector -> 'b"))]
    VectorFoldl,
    #[strum(props(p = "Vector", name = "foldli"))]
    #[strum(props(
        type = "forall 2 (int * 'a * 'b -> 'b) -> 'b -> 'a vector -> 'b"
    ))]
    VectorFoldli,
    #[strum(props(p = "Vector", name = "foldr"))]
    #[strum(props(type = "forall 2 ('a * 'b -> 'b) -> 'b -> 'a vector -> 'b"))]
    VectorFoldr,
    #[strum(props(p = "Vector", name = "foldri"))]
    #[strum(props(
        type = "forall 2 (int * 'a * 'b -> 'b) -> 'b -> 'a vector -> 'b"
    ))]
    VectorFoldri,
    #[strum(props(p = "Vector", name = "fromList", throws = "Size"))]
    #[strum(props(type = "forall 1 'a list -> 'a vector"))]
    VectorFromList,
    #[strum(props(p = "Vector", name = "length"))]
    #[strum(props(type = "forall 1 'a vector -> int"))]
    VectorLength,
    #[strum(props(p = "Vector", name = "map"))]
    #[strum(props(type = "forall 2 ('a -> 'b) -> 'a vector -> 'b vector"))]
    VectorMap,
    #[strum(props(p = "Vector", name = "mapi"))]
    #[strum(props(
        type = "forall 2 (int * 'a -> 'b) -> 'a vector -> 'b vector"
    ))]
    VectorMapi,
    #[strum(props(p = "Vector", name = "maxLen", type = "int"))]
    VectorMaxLen,
    #[strum(props(p = "Vector", name = "sub", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a vector * int -> 'a"))]
    VectorSub,
    #[strum(props(p = "Vector", name = "tabulate", throws = "Size"))]
    #[strum(props(type = "forall 1 int * (int -> 'a) -> 'a vector"))]
    VectorTabulate,
    #[strum(props(p = "Vector", name = "update", throws = "Subscript"))]
    #[strum(props(type = "forall 1 'a vector * int * 'a -> 'a vector"))]
    VectorUpdate,
    #[strum(props(p = "Date", name = "Fri", global = true))]
    #[strum(props(type = "`weekday`", constructor_ordinal = "4"))]
    WeekdayFri,
    #[strum(props(p = "Date", name = "Mon", global = true))]
    #[strum(props(type = "`weekday`", constructor_ordinal = "0"))]
    WeekdayMon,
    #[strum(props(p = "Date", name = "Sat", global = true))]
    #[strum(props(type = "`weekday`", constructor_ordinal = "5"))]
    WeekdaySat,
    #[strum(props(p = "Date", name = "Sun", global = true))]
    #[strum(props(type = "`weekday`", constructor_ordinal = "6"))]
    WeekdaySun,
    #[strum(props(p = "Date", name = "Thu", global = true))]
    #[strum(props(type = "`weekday`", constructor_ordinal = "3"))]
    WeekdayThu,
    #[strum(props(p = "Date", name = "Tue", global = true))]
    #[strum(props(type = "`weekday`", constructor_ordinal = "1"))]
    WeekdayTue,
    #[strum(props(p = "Date", name = "Wed", global = true))]
    #[strum(props(type = "`weekday`", constructor_ordinal = "2"))]
    WeekdayWed,
    #[strum(props(p = "Word", name = "andb", type = "word * word -> word"))]
    WordAndb,
    #[strum(props(p = "Word", name = "compare"))]
    #[strum(props(type = "word * word -> `order`"))]
    WordCompare,
    #[strum(props(p = "Word", name = "div", type = "word * word -> word"))]
    #[strum(props(throws = "Div"))]
    WordDiv,
    #[strum(props(p = "Word", name = "fmt"))]
    #[strum(props(type = "`radix` -> word -> string"))]
    WordFmt,
    #[strum(props(p = "Word", name = "fromInt", type = "int -> word"))]
    WordFromInt,
    #[strum(props(p = "Word", name = "fromLarge", type = "word -> word"))]
    WordFromLarge,
    #[strum(props(p = "Word", name = "fromLargeInt", type = "int -> word"))]
    WordFromLargeInt,
    #[strum(props(p = "Word", name = "fromLargeWord", type = "word -> word"))]
    WordFromLargeWord,
    #[strum(props(p = "Word", name = "fromString"))]
    #[strum(props(type = "string -> word option"))]
    WordFromString,
    #[strum(props(p = "Word", name = "max", type = "word * word -> word"))]
    WordMax,
    #[strum(props(p = "Word", name = "min", type = "word * word -> word"))]
    WordMin,
    #[strum(props(p = "Word", name = "mod", type = "word * word -> word"))]
    #[strum(props(throws = "Div"))]
    WordMod,
    #[strum(props(p = "Word", name = "notb", type = "word -> word"))]
    WordNotb,
    #[strum(props(p = "Word", name = ">=", type = "word * word -> bool"))]
    WordOpGe,
    #[strum(props(p = "Word", name = ">", type = "word * word -> bool"))]
    WordOpGt,
    #[strum(props(p = "Word", name = "<=", type = "word * word -> bool"))]
    WordOpLe,
    #[strum(props(p = "Word", name = "<", type = "word * word -> bool"))]
    WordOpLt,
    #[strum(props(p = "Word", name = "-", type = "word * word -> word"))]
    WordOpMinus,
    #[strum(props(p = "Word", name = "~", type = "word -> word"))]
    WordOpNegate,
    #[strum(props(p = "Word", name = "+", type = "word * word -> word"))]
    WordOpPlus,
    #[strum(props(p = "Word", name = "<<", type = "word * word -> word"))]
    WordOpShiftLeft,
    #[strum(props(p = "Word", name = ">>", type = "word * word -> word"))]
    WordOpShiftRight,
    #[strum(props(p = "Word", name = "~>>", type = "word * word -> word"))]
    WordOpShiftRightArith,
    #[strum(props(p = "Word", name = "*", type = "word * word -> word"))]
    WordOpTimes,
    #[strum(props(p = "Word", name = "orb", type = "word * word -> word"))]
    WordOrb,
    #[strum(props(p = "Word", name = "scan"))]
    #[strum(props(
        type = "forall 1 radix -> ('a -> (char * 'a) option) -> 'a -> \
                (word * 'a) option"
    ))]
    WordScan,
    #[strum(props(p = "Word", name = "toInt", type = "word -> int"))]
    WordToInt,
    #[strum(props(p = "Word", name = "toIntX", type = "word -> int"))]
    WordToIntX,
    #[strum(props(p = "Word", name = "toLarge", type = "word -> word"))]
    WordToLarge,
    #[strum(props(p = "Word", name = "toLargeInt", type = "word -> int"))]
    WordToLargeInt,
    #[strum(props(p = "Word", name = "toLargeIntX", type = "word -> int"))]
    WordToLargeIntX,
    #[strum(props(p = "Word", name = "toLargeWord", type = "word -> word"))]
    WordToLargeWord,
    #[strum(props(p = "Word", name = "toLargeWordX", type = "word -> word"))]
    WordToLargeWordX,
    #[strum(props(p = "Word", name = "toLargeX", type = "word -> word"))]
    WordToLargeX,
    #[strum(props(p = "Word", name = "toString", type = "word -> string"))]
    WordToString,
    #[strum(props(p = "Word", name = "wordSize", type = "int"))]
    WordWordSize,
    #[strum(props(p = "Word", name = "xorb", type = "word * word -> word"))]
    WordXorb,
    /// Internal operator that enforces a checked type. Given the result
    /// of the type's condition, the value, the type's name and what the
    /// value is of, it returns the value, or raises `Constraint` if the
    /// condition did not hold.
    ///
    /// It is never written in code, and it is compiled rather than
    /// applied, because the message quotes the value and so needs its
    /// type.
    /// Internal operator that tests a checked type.
    ///
    /// It takes the same arguments as [`Self::ZCheck`] but returns the
    /// result of the condition rather than raising when it does not
    /// hold, so that `asOpt` can answer `NONE`. It still raises
    /// `Constraint` if evaluating the condition raised, because then
    /// the question has no answer.
    #[strum(props(name = "$attempt"))]
    #[strum(props(type = "forall 1 bool * 'a * string * string -> bool"))]
    ZAttempt,
    #[strum(props(name = "$check"))]
    #[strum(props(type = "forall 1 bool * 'a * string * string -> 'a"))]
    ZCheck,
    /// Internal operator that enforces a checked type on a component of
    /// a value.
    ///
    /// It takes the same arguments as [`Self::ZCheck`] but returns
    /// `true` rather than the value, so that it can be a conjunct of
    /// the condition of the value that contains it. That is what lets a
    /// message name the component that failed, and quote the component
    /// rather than the whole.
    #[strum(props(name = "$require"))]
    #[strum(props(type = "forall 1 bool * 'a * string * string -> bool"))]
    ZRequire,
}

impl BuiltInFunction {
    pub fn get_impl(&self) -> Impl {
        LIBRARY.with(|lib| lib.fn_impl(*self))
    }

    pub fn get_type(&self) -> Rc<Type> {
        LIBRARY.with(|lib| Rc::clone(lib.fn_type(*self)))
    }

    pub(crate) fn name(&self) -> &'static str {
        self.get_str("name").unwrap()
    }

    /// Returns the name an expression naming this function contributes as
    /// an implicit label. A type-dispatched internal variant such as
    /// `sum$int` labels its column `sum`, exactly as the dispatched
    /// `Relational.sum` it replaces would.
    pub(crate) fn label_name(&self) -> &'static str {
        let name = self.name();
        match name.split_once('$') {
            Some((prefix, _)) if !prefix.is_empty() => prefix,
            _ => name,
        }
    }

    /// Returns the parent structure name (the `p` strum prop), e.g.
    /// `"Time"` for `TimeFmt` or `"List"` for `ListHd`. None for
    /// functions that aren't part of a structure.
    pub(crate) fn parent(&self) -> Option<&'static str> {
        self.get_str("p")
    }

    /// Returns the name of the exception this function may raise (the
    /// `throws` strum prop), e.g. `"Subscript"` for `ListNth`. None
    /// if the function never raises.
    pub(crate) fn throws_name(&self) -> Option<&'static str> {
        self.get_str("throws")
    }

    /// Returns "p.name" if there is a package `p`, otherwise just "name".
    pub(crate) fn full_name(&self) -> String {
        let name = self.get_str("name").unwrap();
        if let Some(p) = self.parent() {
            format!("{}.{}", p, name)
        } else {
            name.to_string()
        }
    }

    /// Returns the structure (package) this function belongs to, e.g.
    /// `"String"` for `String.size`. Returns `None` for top-level
    /// functions like `bag` or `vector`.
    pub(crate) fn package(&self) -> Option<&'static str> {
        self.get_str("p")
    }

    pub(crate) fn is_constructor(&self) -> bool {
        self.constructor_ordinal().is_some()
    }

    /// Returns the 0-based position of this constructor within
    /// its datatype's constructor list (so the result is in
    /// `0..N-1` where N is the datatype's constructor count), or
    /// `None` if this function isn't a constructor. Used by the
    /// pretty-printer and the user-defined-vs-built-in
    /// constructor-name lookup. The value stored in
    /// `Val::Constructor` at runtime is *not* this — see
    /// [`Self::runtime_tag`].
    pub(crate) fn constructor_ordinal(&self) -> Option<usize> {
        self.get_str("constructor_ordinal")?.parse().ok()
    }

    /// Returns the runtime tag this constructor stores in
    /// `Val::Constructor`. For built-in constructors this is the
    /// BuiltInFunction's `#[repr(u16)]` enum discriminant — every
    /// variant has a distinct value, so a single `match` on the
    /// tag can disambiguate between every built-in constructor in
    /// one step without needing any extra type context. (For
    /// user-declared datatypes the runtime tag is instead the
    /// 0-based position within that datatype's constructor list,
    /// disambiguated from built-ins by the type at the match site.)
    /// `const fn` so call sites can use it in `match` patterns.
    pub(crate) const fn runtime_tag(self) -> usize {
        self as u16 as usize
    }

    /// Builds a constructor value `Val::Constructor(self.runtime_tag(),
    /// Box::new(inner))`. For nullary constructors, pass `Val::Unit`
    /// (or use [`Self::nullary_constructor_val`]). Panics if this is not a
    /// constructor.
    pub(crate) fn constructor_val(&self, inner: Val) -> Val {
        assert!(self.is_constructor(), "not a constructor: {:?}", self);
        Val::Constructor(self.runtime_tag(), Box::new(inner))
    }

    /// Convenience for nullary constructors: returns
    /// `Val::Constructor(self.runtime_tag(), Val::Unit)`.
    pub(crate) fn nullary_constructor_val(&self) -> Val {
        self.constructor_val(Val::Unit)
    }

    /// Returns the name of the datatype this constructor belongs to
    /// (e.g. `"bool"`, `"option"`, `"list"`), or `None` if this
    /// function is not a constructor. Derived from the last
    /// whitespace-separated word of the type signature with any
    /// surrounding backticks stripped — works because every
    /// constructor's type ends in its result type, which is the
    /// datatype. For example, `BagNil`'s type is `"forall 1 'a bag"`
    /// so the datatype is `"bag"`; `OptionSome`'s type is
    /// `"forall 1 'a -> 'a option"` so the datatype is `"option"`.
    pub(crate) fn datatype(&self) -> Option<&'static str> {
        if !self.is_constructor() {
            return None;
        }
        let t = self.get_str("type")?;
        Some(t.split_whitespace().next_back()?.trim_matches('`'))
    }

    /// Whether this constructor takes no argument, so that its value is
    /// the bare constructor name: `NONE`'s type is `forall 1 'a option`
    /// and `SOME`'s is `forall 1 'a -> 'a option`, so `NONE` is nullary
    /// and `SOME` is not.
    pub(crate) fn is_nullary_constructor(&self) -> bool {
        self.is_constructor()
            && self.get_str("type").is_some_and(|t| !t.contains("->"))
    }

    /// Returns the names this function is bound to at top level: its
    /// own name if it is global (`abs`, `op +`, `length` for
    /// `List.length`), its alias (`op /` for `Real./`, `$csComplement`
    /// for `Range.complement`), and the name it is overloaded under
    /// (`only` for `Bag.only` and `List.only`). This is morel-java's
    /// alias table, held on the entries it names.
    pub(crate) fn global_names(&self) -> Vec<&'static str> {
        let mut names = Vec::new();
        if self.get_bool("global").is_some_and(|b| b) {
            names.push(self.name());
        }
        if let Some(alias) = self.alias() {
            names.push(alias);
        }
        if let Some(overloaded) = self.overloaded_name() {
            names.push(overloaded);
        }
        names
    }

    /// Returns whether this function has a name of its own in the
    /// default namespace, as `abs`, `count` and `concat` do.
    ///
    /// A function that is *overloaded* under a global name -- `only`,
    /// which is both `Bag.only` and `List.only` -- is not one of these:
    /// morel-java writes it `#only Relational`, with the structure the
    /// resolver picked.
    pub(crate) fn is_global(&self) -> bool {
        self.get_bool("global").is_some_and(|b| b)
    }

    /// Returns the name this function is written by in a plan.
    ///
    /// An overload's instance is chosen by the resolver and named for
    /// the type it resolved to, `sum$real`; morel-java keeps the
    /// generic in the plan text, so the suffix comes off. A name that
    /// *starts* with `$` is not one of these -- `$check`, `$require` --
    /// and keeps all of itself.
    pub(crate) fn plan_name(&self) -> &'static str {
        let name = self.name();
        match name.split_once('$') {
            Some((generic, _)) if !generic.is_empty() => generic,
            _ => name,
        }
    }

    /// Returns the overloaded global name (e.g. `"only"` for
    /// `BagOnly` and `ListOnly`).
    pub(crate) fn overloaded_name(&self) -> Option<&'static str> {
        self.get_str("global")
    }

    pub(crate) fn alias(&self) -> Option<&'static str> {
        self.get_str("alias")
    }

    /// Returns the type an overloaded operator prefers when its operand
    /// type is otherwise unconstrained, from the `prefer` prop: `int`
    /// for `+`, as Standard ML says. `None` for a function that is not
    /// overloaded that way -- the comparisons have no preference, which
    /// is why `op <` stays `'a * 'a -> bool`.
    pub(crate) fn preferred_type(&self) -> Option<PrimitiveType> {
        self.get_str("prefer").and_then(PrimitiveType::parse_name)
    }

    /// Returns the types an overloaded operator is defined for, from the
    /// `domain` prop. These are Standard ML's overload classes: `num`
    /// (`int real word`) for `+`, `-`, `*` and `~`; `wordint` for `div`
    /// and `mod`; `realint` for `abs`.
    pub(crate) fn overload_domain(&self) -> Vec<PrimitiveType> {
        self.get_str("domain")
            .map(|s| {
                s.split(' ').filter_map(PrimitiveType::parse_name).collect()
            })
            .unwrap_or_default()
    }

    /// Whether an overloaded operator also applies to `decimal`. It is
    /// read from the `decimal` prop rather than `domain`, because
    /// `decimal` is a datatype with no constructors, not a
    /// [PrimitiveType]. Standard ML's overload classes have no such
    /// member; this is a Morel extension.
    pub(crate) fn overload_includes_decimal(&self) -> bool {
        self.get_str("decimal").is_some()
    }

    /// Whether this function takes a pair, as `+` does, rather than a
    /// single value, as `~` and `abs` do. Read from the declared type.
    pub(crate) fn takes_pair(&self) -> bool {
        let t = self.get_type();
        let fn_type = match t.as_ref() {
            Type::Forall(inner, _) => inner.as_ref(),
            other => other,
        };
        matches!(fn_type, Type::Fn(param, _)
            if matches!(param.as_ref(), Type::Tuple(_)))
    }

    /// Returns how this function is written infix in a core expression
    /// -- its spelling and its precedence bounds -- or `None` if it has
    /// no infix form.
    ///
    /// The set is morel-java's, and it is larger than
    /// `Resolver.toOp`'s: `AstWriter.infix` looks the function's name
    /// up in `Op.BY_OP_NAME`, so every `Op` with a padded name is
    /// written infix, not only the handful `toOp` converts. So `i - 5`
    /// is `$0 - 5` and not `#- Int ($0, 5)`.
    ///
    /// The name may be the global operator's (`op -`, which is what a
    /// generic `-` resolves to) or the structure member's (`-`, for
    /// `Int.-` and for `Word.+`); morel takes either to the same
    /// operator, and so does morel-java -- `0wxAB + 0wx1` is infix
    /// there too.
    pub(crate) fn infix_op(&self) -> Option<(&'static str, u8, u8)> {
        if !self.takes_pair() {
            return None;
        }
        let name = self.op_name().unwrap_or_else(|| self.name());
        let op = name.strip_prefix("op ").unwrap_or(name);
        infix_bounds(op).map(|(left, right)| (op, left, right))
    }

    /// Returns the `op X` spelling of an operator: the canonical name of
    /// a global operator such as `op +`, or the alias of a structure
    /// member such as `Real./`'s `op /`. `None` for a function that
    /// is not an operator.
    pub(crate) fn op_name(&self) -> Option<&'static str> {
        self.alias().or_else(|| {
            let name = self.name();
            name.starts_with("op ").then_some(name)
        })
    }

    /// Returns where this function stands among the variants of an
    /// overloaded aggregate such as `avg`, which has one for each type of
    /// element and kind of collection, in morel-java's order: `int bag`,
    /// `int list`, `real bag`, `real list`, `decimal bag`, `decimal list`.
    /// Where a name is bound once, as in the environment or a structure,
    /// the first variant is the one bound. Read from the `type` prop, so
    /// that it may be asked while the library is being built.
    pub(crate) fn overload_rank(&self) -> u32 {
        let t = self.get_str("type").unwrap_or("");
        let element = if t.starts_with("int") {
            0
        } else if t.starts_with("real") {
            2
        } else if t.starts_with("decimal") {
            4
        } else {
            6
        };
        let param = t.split("->").next().unwrap_or("");
        element + u32::from(param.contains("list"))
    }

    /// Returns whether, where `other` is already bound under this
    /// function's name, `other` is to stay bound: if the two are variants
    /// of the same overloaded aggregate, by element type, and `other` is
    /// the earlier (see [`Self::overload_rank`]). Otherwise the later
    /// binding replaces the earlier, as for any name.
    pub(crate) fn yields_to(&self, other: &BuiltInFunction) -> bool {
        self.overloaded_name().is_some()
            && self.overloaded_name() == other.overloaded_name()
            && self.parent() == other.parent()
            && self.overload_rank() < 6
            && other.overload_rank() < self.overload_rank()
    }

    /// Returns whether `name` is the global name of a built-in overloaded
    /// function (for example `only`, which is both `List.only` and
    /// `Bag.only`).
    ///
    /// Only a user-declared overload (`over`/`inst`) can generalize to a
    /// qualified type, so this tells the two apart.
    pub(crate) fn is_built_in_overload(name: &str) -> bool {
        BuiltInFunction::iter().any(|f| f.overloaded_name() == Some(name))
    }
}

/// Returns the precedence bounds of an infix operator, or `None` where
/// it is not one morel-java writes infix.
///
/// The bounds are `Op`'s: `precedence * 2`, with one added on the side
/// the operator does *not* associate to, so that an operand of equal
/// precedence is bracketed on the side where regrouping would change
/// what it means. `AstWriter.infix` brackets when `left > op.left ||
/// op.right < right`, which is what keeps the brackets in `$0 - ($0 -
/// 1)` and drops them from `$0 - 1 + $0`.
///
/// `~` is not here. `Op.NEGATE` reaches the constructor with
/// `Assoc.NONE`, which gives a *prefix* operator `left = 1`, and
/// morel-java reads that as "binary infix" and crashes on the cast;
/// see `java-findings.md` on the `449-tree` branch.
pub(crate) fn infix_bounds(op: &str) -> Option<(u8, u8)> {
    /// `(spelling, precedence, right-associative)`, from morel-java's
    /// `Op`.
    const OPS: &[(&str, u8, bool)] = &[
        ("*", 7, false),
        ("/", 7, false),
        ("div", 7, false),
        ("mod", 7, false),
        ("+", 6, false),
        ("-", 6, false),
        ("^", 6, false),
        ("::", 5, true),
        ("@", 5, true),
        ("<=", 4, false),
        ("<", 4, false),
        (">=", 4, false),
        (">", 4, false),
        ("=", 4, false),
        ("<>", 4, false),
        ("elem", 4, false),
        ("notelem", 4, false),
        ("o", 3, false),
        ("andalso", 2, false),
        ("orelse", 1, false),
        ("implies", 0, false),
    ];
    OPS.iter().find(|(spelling, _, _)| *spelling == op).map(
        |(_, precedence, right_associative)| {
            let base = precedence * 2;
            (
                base + u8::from(*right_associative),
                base + u8::from(!*right_associative),
            )
        },
    )
}

/// List of built-in records. They represent structures of the standard basis
/// library, including `General`, `Int` and `String`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[repr(u8)]
#[derive(EnumCount, EnumIter, EnumProperty, EnumString)]
pub enum BuiltInRecord {
    // lint: sort until '^}$' where '##[A-Z]'
    #[strum(props(name = "Bag"))]
    Bag,
    #[strum(props(name = "Bool"))]
    Bool,
    #[strum(props(name = "Char"))]
    Char,
    #[strum(props(name = "Datalog"))]
    Datalog,
    #[strum(props(name = "Date"))]
    Date,
    #[strum(props(name = "Decimal"))]
    Decimal,
    #[strum(props(name = "Either"))]
    Either,
    #[strum(props(name = "Fn"))]
    Fn,
    #[strum(props(name = "General"))]
    General,
    #[strum(props(name = "Int"))]
    Int,
    #[strum(props(name = "Interact"))]
    Interact,
    #[strum(props(name = "List"))]
    List,
    #[strum(props(name = "ListPair"))]
    ListPair,
    #[strum(props(name = "Math"))]
    Math,
    #[strum(props(name = "Option"))]
    Option,
    #[strum(props(name = "PP"))]
    PP,
    #[strum(props(name = "Range"))]
    Range,
    #[strum(props(name = "Real"))]
    Real,
    #[strum(props(name = "Relational"))]
    Relational,
    /// The `scott` sample database, with fields `bonuses`, `depts`,
    /// `emps`, `salgrades`. Each field is a `bag` of records.
    #[strum(props(name = "scott"))]
    Scott,
    #[strum(props(name = "String"))]
    String,
    #[strum(props(name = "StringCvt"))]
    StringCvt,
    #[strum(props(name = "Sys"))]
    Sys,
    #[strum(props(name = "Test"))]
    Test,
    #[strum(props(name = "Time"))]
    Time,
    #[strum(props(name = "Variant"))]
    Variant,
    #[strum(props(name = "Vector"))]
    Vector,
    #[strum(props(name = "Word"))]
    Word,
}

impl BuiltInRecord {
    pub(crate) fn name(&self) -> &'static str {
        self.get_str("name").unwrap()
    }

    pub(crate) fn get_type(&self) -> Option<Rc<Type>> {
        LIBRARY.with(|lib| lib.structure_type(*self).map(Rc::clone))
    }
}

/// Built-in exception.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[repr(u8)]
#[derive(
    EnumCount, EnumIter, EnumProperty, EnumString, strum_macros::Display,
)]
pub enum BuiltInExn {
    #[strum(props(p = "General", explain = "nonexhaustive binding failure"))]
    Bind,
    #[strum(props(p = "General"))]
    Chr,
    #[strum(props(p = "Date"))]
    Date,
    #[strum(props(p = "General"))]
    Constraint,
    #[strum(props(p = "General", explain = "divide by zero"))]
    Div,
    #[strum(props(p = "General", explain = "domain error"))]
    Domain,
    #[strum(props(p = "List"))]
    Empty,
    #[strum(props(p = "Interact"))]
    Error,
    #[strum(props(p = "General"))]
    Fail,
    #[strum(props(p = "General", explain = "nonexhaustive match failure"))]
    Match,
    #[strum(props(p = "Option"))]
    Option,
    #[strum(props(p = "General", explain = "overflow"))]
    Overflow,
    #[strum(props(p = "General", explain = "size"))]
    Size,
    #[strum(props(p = "General"))]
    Span,
    #[strum(props(p = "General", explain = "subscript out of bounds"))]
    Subscript,
    #[strum(props(p = "Time"))]
    Time,
    #[strum(props(p = "ListPair"))]
    UnequalLengths,
    #[strum(props(p = "IEEEReal"))]
    Unordered,
}

impl BuiltInExn {
    pub(crate) fn explain(&self) -> Option<&'static str> {
        self.get_str("explain")
    }
}

/*
The following exceptions are in Morel Java but not yet in Morel Rust.

EMPTY("List", "Empty"),
SIZE("General", "Size"),
UNEQUAL_LENGTHS("ListPair", "UnequalLengths"),
 */

/// Built-in datatype: a parameterized type with named constructors.
/// Analogue of morel-java's `BuiltIn.Datatype`. Each variant carries
/// its package (`p`), ML-level name (`name`), and parameter count
/// (`varCount`) as strum properties.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[repr(u8)]
#[derive(
    EnumCount, EnumIter, EnumProperty, EnumString, strum_macros::Display,
)]
pub enum BuiltInDatatype {
    // lint: sort until '#}' where '##[A-Z]'
    #[strum(props(p = "Range"))]
    #[strum(props(name = "continuous_set"))]
    #[strum(props(varCount = "1"))]
    #[strum(props(constructors = "CONTINUOUS_SET"))]
    ContinuousSet,
    #[strum(props(p = "Relational"))]
    #[strum(props(name = "descending"))]
    #[strum(props(varCount = "1"))]
    #[strum(props(constructors = "DESC"))]
    Descending,
    #[strum(props(p = "Range"))]
    #[strum(props(name = "discrete_set"))]
    #[strum(props(varCount = "1"))]
    #[strum(props(constructors = "DISCRETE_SET"))]
    DiscreteSet,
    #[strum(props(p = "Either"))]
    #[strum(props(name = "either"))]
    #[strum(props(varCount = "2"))]
    #[strum(props(constructors = "INL,INR"))]
    Either,
    #[strum(props(p = "General"))]
    #[strum(props(name = "exn"))]
    #[strum(props(varCount = "0"))]
    #[strum(props(
        constructors = "Bind,Chr,Constraint,Div,Domain,Empty,Fail,Match,Overflow,Size,Span,Subscript,UnequalLengths,Unordered"
    ))]
    Exn,
    #[strum(props(p = "Date"))]
    #[strum(props(name = "month"))]
    #[strum(props(varCount = "0"))]
    #[strum(props(
        constructors = "Jan,Feb,Mar,Apr,May,Jun,Jul,Aug,Sep,Oct,Nov,Dec"
    ))]
    Month,
    #[strum(props(p = "Option"))]
    #[strum(props(name = "option"))]
    #[strum(props(varCount = "1"))]
    #[strum(props(constructors = "NONE,SOME"))]
    Option,
    #[strum(props(p = "General"))]
    #[strum(props(name = "order"))]
    #[strum(props(varCount = "0"))]
    #[strum(props(constructors = "LESS,EQUAL,GREATER"))]
    Order,
    #[strum(props(p = "Range"))]
    #[strum(props(name = "range"))]
    #[strum(props(varCount = "1"))]
    #[strum(props(
        constructors = "ALL,AT_LEAST,AT_MOST,CLOSED,CLOSED_OPEN,GREATER_THAN,LESS_THAN,OPEN,OPEN_CLOSED,POINT"
    ))]
    Range,
    #[strum(props(p = "StringCvt"))]
    #[strum(props(name = "radix"))]
    #[strum(props(varCount = "0"))]
    #[strum(props(constructors = "BIN,DEC,HEX,OCT"))]
    StringCvtRadix,
    #[strum(props(p = "StringCvt"))]
    #[strum(props(name = "realfmt"))]
    #[strum(props(varCount = "0"))]
    #[strum(props(constructors = "EXACT,FIX,GEN,SCI"))]
    StringCvtRealfmt,
    #[strum(props(p = "Variant"))]
    #[strum(props(name = "variant"))]
    #[strum(props(varCount = "0"))]
    #[strum(props(
        constructors = "UNIT,BOOL,INT,REAL,CHAR,STRING,LIST,BAG,VECTOR,VARIANT_NONE,VARIANT_SOME,RECORD,CONSTANT,CONSTRUCT"
    ))]
    Variant,
    #[strum(props(p = "Date"))]
    #[strum(props(name = "weekday"))]
    #[strum(props(varCount = "0"))]
    #[strum(props(constructors = "Mon,Tue,Wed,Thu,Fri,Sat,Sun"))]
    Weekday,
}

impl BuiltInDatatype {
    pub fn name(&self) -> &'static str {
        self.get_str("name").unwrap()
    }
    pub fn var_count(&self) -> usize {
        self.get_str("varCount").unwrap().parse().unwrap()
    }
    /// Constructor ML-level names in *logical* (declaration) order
    /// — `LESS, EQUAL, GREATER` for `order`, not alphabetical
    /// `EQUAL, GREATER, LESS`. Mirrors the order in morel-java's
    /// `BuiltIn.Datatype` transform chain.
    pub fn constructor_names(&self) -> Vec<&'static str> {
        self.get_str("constructors")
            .unwrap_or("")
            .split(',')
            .filter(|s| !s.is_empty())
            .collect()
    }
    /// Maps a runtime tag (as stored in `Val::Constructor(tag, _)`)
    /// back to its ML-level constructor name. The tag is the
    /// matching `BuiltInFunction`'s enum discriminant, recovered
    /// in O(1) via `from_repr`; we then check the constructor
    /// actually belongs to this datatype before returning the name.
    pub fn constructor_name_for_tag(&self, tag: usize) -> Option<&'static str> {
        let f = BuiltInFunction::from_repr(tag as u16)?;
        (f.datatype() == Some(self.name())).then(|| f.name())
    }
    /// Looks up a built-in datatype by its ML-level name.
    pub fn from_name(name: &str) -> Option<Self> {
        Self::iter().find(|d| d.name() == name)
    }
}

/// Built-in equality type: a parameterized type that admits structural
/// equality but has no exposed constructors. Analogue of morel-java's
/// `BuiltIn.Eqtype`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[repr(u8)]
#[derive(
    EnumCount, EnumIter, EnumProperty, EnumString, strum_macros::Display,
)]
pub enum BuiltInEqtype {
    // lint: sort until '#}' where '##[A-Z]'
    #[strum(props(name = "bag", varCount = "1"))]
    Bag,
    /// A collection whose orderedness is not yet decided: the
    /// parameter type of a built-in that works on a list and on a bag
    /// alike, such as `Relational.count`. At a use it unifies with
    /// whichever the argument is, and where nothing decides, it reads
    /// back as a bag. Internal, and named so that no program can
    /// write it.
    #[strum(props(name = "$collection", varCount = "1"))]
    Collection,
    #[strum(props(name = "date", varCount = "0"))]
    Date,
    #[strum(props(name = "decimal", varCount = "0"))]
    Decimal,
    #[strum(props(name = "doc", varCount = "0"))]
    Doc,
    #[strum(props(name = "list", varCount = "1"))]
    List,
    #[strum(props(name = "time", varCount = "0"))]
    Time,
    #[strum(props(name = "vector", varCount = "1"))]
    Vector,
}

impl BuiltInEqtype {
    pub fn name(&self) -> &'static str {
        self.get_str("name").unwrap()
    }
    pub fn var_count(&self) -> usize {
        self.get_str("varCount").unwrap().parse().unwrap()
    }
    /// Looks up a built-in equality type by its ML-level name.
    pub fn from_name(name: &str) -> Option<Self> {
        Self::iter().find(|e| e.name() == name)
    }
}

/// Any built-in named type — a primitive, a datatype (with
/// exposed constructors), or an equality type (parameterised but
/// constructorless). Used to look up a type by ML-level name when
/// the caller doesn't care which kind it is, and to ask uniform
/// questions like "what's its arity?".
///
/// The three sub-enums (`PrimitiveType`, `BuiltInDatatype`,
/// `BuiltInEqtype`) have disjoint names, so the lookup is
/// unambiguous.
#[derive(Clone, PartialEq, Debug)]
pub enum BuiltInType {
    Primitive(PrimitiveType),
    Datatype(BuiltInDatatype),
    Eqtype(BuiltInEqtype),
}

impl BuiltInType {
    /// ML-level name (e.g. `"int"`, `"option"`, `"bag"`).
    pub fn name(&self) -> &'static str {
        match self {
            BuiltInType::Primitive(p) => p.as_str(),
            BuiltInType::Datatype(d) => d.name(),
            BuiltInType::Eqtype(e) => e.name(),
        }
    }

    /// Looks up a built-in type by ML-level name. Tries primitives,
    /// then datatypes, then eqtypes — the three namespaces are
    /// disjoint, so the order doesn't change the answer.
    pub fn from_name(name: &str) -> Option<Self> {
        PrimitiveType::parse_name(name)
            .map(Self::Primitive)
            .or_else(|| BuiltInDatatype::from_name(name).map(Self::Datatype))
            .or_else(|| BuiltInEqtype::from_name(name).map(Self::Eqtype))
    }
}

/// Returns the parameter count (arity) of any built-in parameterised
/// type — a [`BuiltInDatatype`] or a [`BuiltInEqtype`] — by its
/// ML-level name. Returns `None` for primitives and for names that
/// aren't built-in types. Used by the type resolver's
/// `TypeKind::App` arity check, which only cares about types that
/// take type arguments.
pub fn builtin_type_arity(name: &str) -> Option<usize> {
    BuiltInDatatype::from_name(name)
        .map(|d| d.var_count())
        .or_else(|| BuiltInEqtype::from_name(name).map(|e| e.var_count()))
}

/// Built-in function or record.
#[repr(u16)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub enum BuiltIn {
    Fn(BuiltInFunction),
    Record(BuiltInRecord),
}

impl BuiltIn {
    /// If the built-in belongs to a record, returns the path of the parent
    /// record and the name of the built-in within its parent.
    pub(crate) fn heritage(&self) -> Option<(&str, &str)> {
        match self {
            BuiltIn::Fn(f) => {
                if let Some(p) = f.get_str("p")
                    && let Some(name) = f.get_str("name")
                {
                    Some((p, name))
                } else {
                    None
                }
            }
            BuiltIn::Record(r) => {
                if let Some(p) = r.get_str("p")
                    && let Some(name) = r.get_str("name")
                {
                    Some((p, name))
                } else {
                    None
                }
            }
        }
    }
}

static BY_NAME: LazyLock<BTreeMap<&str, BuiltIn>> = LazyLock::new(|| {
    let mut map = BTreeMap::new();
    for f in BuiltInFunction::iter() {
        if let Some(op_name) = f.op_name() {
            map.insert(op_name, BuiltIn::Fn(f));
        }
    }
    for r in BuiltInRecord::iter() {
        map.insert(r.get_str("name").unwrap(), BuiltIn::Record(r));
    }
    map
});
/// The members of a structure that have several forms, each with the
/// built-in functions that implement its forms, the first being the one
/// that the structure holds. A call to the member goes to the form whose
/// type accepts the argument.
pub(crate) const STRUCTURE_OVERLOADS: &[(&str, &str, &[BuiltInFunction])] = &[
    (
        "Range",
        "complement",
        &[
            BuiltInFunction::RangeCsComplement,
            BuiltInFunction::RangeDsComplement,
        ],
    ),
    (
        "Range",
        "contains",
        &[
            BuiltInFunction::RangeContains,
            BuiltInFunction::RangeCsContains,
            BuiltInFunction::RangeDsContains,
        ],
    ),
    (
        "Range",
        "ranges",
        &[
            BuiltInFunction::RangeCsRanges,
            BuiltInFunction::RangeDsRanges,
        ],
    ),
];

/// Returns whether `member` of `structure` has several forms (see
/// [`STRUCTURE_OVERLOADS`]).
pub(crate) fn is_structure_overload(structure: &str, member: &str) -> bool {
    STRUCTURE_OVERLOADS
        .iter()
        .any(|(s, m, _)| *s == structure && *m == member)
}

/// Returns each aggregate that has a variant for each type of element
/// and kind of collection, such as `avg`, with the types of its variants,
/// in morel-java's order (see [`BuiltInFunction::overload_rank`]).
pub(crate) fn aggregate_overloads() -> BTreeMap<&'static str, Vec<Type>> {
    let mut variants: BTreeMap<&'static str, Vec<BuiltInFunction>> =
        BTreeMap::new();
    for f in BuiltInFunction::iter() {
        if let Some(name) = f.overloaded_name()
            && f.overload_rank() < 6
        {
            variants.entry(name).or_default().push(f);
        }
    }
    variants
        .into_iter()
        .filter(|(_, fs)| fs.len() > 1)
        .map(|(name, mut fs)| {
            fs.sort_by_key(BuiltInFunction::overload_rank);
            (name, fs.iter().map(|f| (*f.get_type()).clone()).collect())
        })
        .collect()
}

/// Returns the bag and list variants of an overloaded aggregate structure
/// member (e.g. `Test.overCount`), if both exist. An aggregate applied via
/// `over`/`into` dispatches to the variant matching the input collection's
/// kind, mirroring morel-java's rule "if both list and bag forms exist,
/// choose the one that matches the input collection type".
pub(crate) fn aggregate_collection_variants(
    structure: &str,
    member: &str,
) -> Option<(BuiltInFunction, BuiltInFunction)> {
    let mut bag_fn = None;
    let mut list_fn = None;
    for f in BuiltInFunction::iter() {
        if f.parent() == Some(structure) && f.name() == member {
            match collection_param_kind(&f.get_type()) {
                Some(true) => bag_fn = Some(f),
                Some(false) => list_fn = Some(f),
                None => {}
            }
        }
    }
    Some((bag_fn?, list_fn?))
}

/// For a function type `'a bag -> _` returns `Some(true)`, for `'a list -> _`
/// returns `Some(false)`; otherwise `None`. Looks through a `forall`.
fn collection_param_kind(t: &Type) -> Option<bool> {
    let fn_type = match t {
        Type::Forall(inner, _) => inner.as_ref(),
        other => other,
    };
    match fn_type {
        Type::Fn(param, _) => match param.as_ref() {
            Type::Bag(_) => Some(true),
            Type::List(_) => Some(false),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn populate_env(map: &mut BTreeMap<&str, (Type, Option<Val>)>) {
    LIBRARY.with(|lib| {
        // Add built-in records to the environment
        map.extend(lib.structure_map.iter().map(|(r, (type_, v))| {
            (r.name(), ((**type_).clone(), Some(v.clone())))
        }));

        // Add the globals: each built-in function under each of its
        // top-level names. A nullary constructor, `NONE`, is a global
        // too, bound to the function value that stands for it; `List.nil`
        // and `Bag.nil` are the empty list.
        for (f, (t, _)) in &lib.fn_map {
            let value = if f == &BuiltInFunction::ListNil
                || f == &BuiltInFunction::BagNil
            {
                Val::List(Rc::new(Vec::new()))
            } else {
                Val::Fn(*f)
            };
            for name in f.global_names() {
                // An overloaded aggregate's first variant is the one bound.
                if let Some((_, Some(Val::Fn(g)))) = map.get(name)
                    && f.yields_to(g)
                {
                    continue;
                }
                map.insert(name, ((**t).clone(), Some(value.clone())));
            }
        }
    });
}

/// Returns the constructor names of each built-in datatype. Derived
/// from the `constructor = true, datatype = "..."` strum metadata on
/// each built-in function. Used to seed the per-session
/// `datatype_constructors` map; user-declared datatypes are added on
/// top.
pub fn built_in_datatype_constructors() -> HashMap<String, Vec<String>> {
    let mut map: HashMap<String, Vec<String>> = HashMap::new();
    for d in BuiltInDatatype::iter() {
        map.insert(
            d.name().to_string(),
            d.constructor_names()
                .into_iter()
                .map(String::from)
                .collect(),
        );
    }
    map
}

/// Whether `name` is a built-in constructor that takes no argument.
/// `None` if it is not a built-in constructor at all -- a user-declared
/// one, whose argument type the session records instead.
pub fn built_in_constructor_is_nullary(name: &str) -> Option<bool> {
    BuiltInFunction::iter()
        .find(|f| f.is_constructor() && f.name() == name)
        .map(|f| f.is_nullary_constructor())
}

/// Looks up a built-in (function or structure) by name.
pub fn lookup(name: &str) -> Option<BuiltIn> {
    LIBRARY.with(|lib| lib.lookup(name))
}

/// Looks up a structure field by `"Struct.field"` name.
/// Returns the built-in function if found.
pub fn lookup_struct_field(
    struct_name: &str,
    field_name: &str,
) -> Option<BuiltInFunction> {
    BuiltInFunction::iter().find(|f| {
        f.get_str("p") == Some(struct_name)
            && f.get_str("name") == Some(field_name)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every constructor named in a `BuiltInDatatype`'s
    /// `constructors = "..."` prop must correspond to a
    /// `BuiltInFunction` variant with that same ML-level name —
    /// otherwise the datatype claims constructors that don't exist
    /// as runtime functions.
    #[test]
    fn datatype_constructors_match_built_in_functions() {
        let by_name: HashMap<&'static str, BuiltInFunction> =
            BuiltInFunction::iter()
                .filter(BuiltInFunction::is_constructor)
                .map(|f| (f.name(), f))
                .collect();
        let mut missing: Vec<String> = Vec::new();
        for d in BuiltInDatatype::iter() {
            for cn in d.constructor_names() {
                if !by_name.contains_key(cn) {
                    missing.push(format!(
                        "BuiltInDatatype::{} lists constructor {:?}, \
                         but no BuiltInFunction is a constructor with \
                         that name",
                        d.name(),
                        cn,
                    ));
                }
            }
        }
        assert!(missing.is_empty(), "{}", missing.join("\n"));
    }

    /// Every `BuiltInFunction` that flags itself as a constructor
    /// (`is_constructor()` true) must declare which type it
    /// constructs via the `datatype = "..."` strum prop, and the
    /// target must be either a [`BuiltInDatatype`] (in which case
    /// the function's name must appear in that datatype's
    /// `constructors` list) or a [`BuiltInEqtype`] or primitive
    /// type (for pseudo-datatypes like `bool`, `list`, `bag`).
    /// Three failure modes are reported:
    /// - the constructor has no `datatype = "..."` tag at all
    ///   (orphaned constructor — consumers of constructor metadata
    ///   won't see it);
    /// - the tag points to a name that isn't any built-in type;
    /// - the tag points to a `BuiltInDatatype` whose constructor
    ///   list doesn't include this function's name.
    #[test]
    fn built_in_function_constructors_belong_to_datatypes() {
        let datatypes_by_name: HashMap<&'static str, BuiltInDatatype> =
            BuiltInDatatype::iter().map(|d| (d.name(), d)).collect();
        let mut errors: Vec<String> = Vec::new();
        for f in BuiltInFunction::iter() {
            if !f.is_constructor() {
                continue;
            }
            let Some(dt_name) = f.datatype() else {
                errors.push(format!(
                    "BuiltInFunction::{:?} is a constructor but has no \
                     `datatype = \"...\"` tag",
                    f,
                ));
                continue;
            };
            if let Some(dt) = datatypes_by_name.get(dt_name) {
                let ctors = dt.constructor_names();
                if !ctors.contains(&f.name()) {
                    errors.push(format!(
                        "BuiltInFunction::{:?} (name {:?}) claims datatype \
                         {:?}, but that datatype's constructor list is {:?}",
                        f,
                        f.name(),
                        dt_name,
                        ctors,
                    ));
                }
            } else if BuiltInType::from_name(dt_name).is_none() {
                errors.push(format!(
                    "BuiltInFunction::{:?} claims datatype {:?}, but no \
                     built-in type has that name",
                    f, dt_name,
                ));
            }
        }
        assert!(errors.is_empty(), "{}", errors.join("\n"));
    }
}
