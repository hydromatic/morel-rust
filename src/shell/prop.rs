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

// Properties are configuration plumbing; many accessors exist for
// completeness even when the current shell doesn't call them.
#![allow(dead_code)]

use crate::eval::big_int::BigInt;
use std::fmt::{Display, Formatter, Result as FmtResult};
use std::ops::Deref;
use std::path::PathBuf;
use std::rc::Rc;
use std::str::FromStr;

/// A value whose components can be accessed via properties.
pub trait Configurable {
    fn set(&mut self, prop: Prop, val: &PropVal);
    fn get(&self, prop: Prop) -> PropVal;
}

/// A property's Morel type: how the type is written, whether it
/// admits `NONE`, and what it checks of a value.
///
/// The type is written as Morel writes it, conditions included --
/// `(int check i => i >= 0) option` -- so that a condition is stated
/// once, in the type, however many properties share it, and a value
/// the property refuses is answered with the condition it failed.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct PropType {
    /// The type as Morel writes it, conditions included.
    pub name: &'static str,
    /// Whether the type admits `NONE`.
    pub option: bool,
    /// The condition a value must satisfy. `NONE` is never offered to
    /// it.
    pub check: Check,
}

/// The condition a [`PropType`] checks of a value.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Check {
    /// Every value of the type is admitted.
    Any,
    /// An `int` that must not be negative.
    NonNegInt,
    /// An `int` that must be positive.
    PosInt,
    /// An `IntInf.int` that must be positive.
    PosIntInf,
}

impl PropType {
    /// Returns whether `val` satisfies the condition this type checks.
    /// A value of the wrong shape satisfies nothing.
    pub fn checks(&self, val: &PropVal) -> bool {
        match (self.check, val) {
            (Check::Any, _) => true,
            (Check::NonNegInt, PropVal::Int(i)) => *i >= 0,
            (Check::PosInt, PropVal::Int(i)) => *i > 0,
            (Check::PosIntInf, PropVal::BigInt(i)) => {
                !i.is_zero() && !i.is_negative()
            }
            _ => false,
        }
    }
}

/// The property types. A type that checks a condition names it, so the
/// condition is written once however many properties share it.
pub const T_BOOL: PropType = PropType {
    name: "bool",
    option: false,
    check: Check::Any,
};
pub const T_ENUM: PropType = PropType {
    name: "enum",
    option: false,
    check: Check::Any,
};
pub const T_FILE: PropType = PropType {
    name: "file",
    option: false,
    check: Check::Any,
};
pub const T_INT: PropType = PropType {
    name: "int",
    option: false,
    check: Check::Any,
};
pub const T_STRING: PropType = PropType {
    name: "string",
    option: false,
    check: Check::Any,
};
pub const T_STRING_OPT: PropType = PropType {
    name: "string option",
    option: true,
    check: Check::Any,
};

/// The type of a printing property that counts characters or elements:
/// `NONE` is "no limit", and a count, if given, must not be negative.
pub const T_NON_NEG_INT_OPT: PropType = PropType {
    name: "(int check i => i >= 0) option",
    option: true,
    check: Check::NonNegInt,
};

/// The type of a printing property for which zero would mean nothing:
/// `NONE` turns it off instead.
pub const T_POS_INT_OPT: PropType = PropType {
    name: "(int check i => i > 0) option",
    option: true,
    check: Check::PosInt,
};

/// The type of a count that may exceed an `int`, and must be positive.
pub const T_POS_INT_INF: PropType = PropType {
    name: "IntInf.int check i => i > 0",
    option: false,
    check: Check::PosIntInf,
};

/// Tagged value of a property.
#[derive(Clone)]
pub enum PropVal {
    BigInt(Rc<BigInt>),
    Bool(bool),
    Int(i32),
    Output(Output),
    Mode(Mode),
    String(Rc<String>),
    PathBuf(Rc<PathBuf>),
}

impl PropVal {
    pub fn as_big_int(&self) -> Rc<BigInt> {
        match &self {
            PropVal::BigInt(i) => i.clone(),
            _ => todo!("wrong type"),
        }
    }

    pub fn as_bool(&self) -> bool {
        match &self {
            PropVal::Bool(b) => *b,
            _ => todo!("wrong type"),
        }
    }

    pub fn as_int(&self) -> i32 {
        match &self {
            PropVal::Int(i) => *i,
            _ => todo!("wrong type"),
        }
    }

    pub fn as_mode(&self) -> Mode {
        match &self {
            PropVal::Mode(s) => *s,
            _ => todo!("wrong type"),
        }
    }

    pub fn as_output(&self) -> Output {
        match &self {
            PropVal::Output(s) => *s,
            _ => todo!("wrong type"),
        }
    }

    pub fn as_path_buf(&self) -> PathBuf {
        match &self {
            PropVal::PathBuf(p) => (*p).deref().clone(),
            _ => todo!("wrong type"),
        }
    }

    pub fn as_string(&self) -> String {
        match &self {
            PropVal::String(s) => (*s).deref().clone(),
            _ => todo!("wrong type"),
        }
    }
}

impl Display for PropVal {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        match self {
            // lint: sort until '#}' where '#PropVal::'
            PropVal::BigInt(i) => write!(f, "{}", i),
            PropVal::Bool(b) => write!(f, "{}", b),
            PropVal::Int(i) => write!(f, "{}", i),
            PropVal::Mode(m) => {
                let s = format!("{:?}", m).to_uppercase();
                write!(f, "{}", s)
            }
            PropVal::Output(o) => {
                let s = format!("{:?}", o).to_uppercase();
                write!(f, "{}", s)
            }
            PropVal::PathBuf(p) => write!(f, "{}", p.to_string_lossy()),
            PropVal::String(s) => write!(f, "{}", s),
        }
    }
}

macro_rules! define_props {
    ($(
        $variant:ident => {
            doc: $doc:literal,
            camel_name: $camel:literal,
            default: $default:expr,
            type: $type:expr,
        }
    ),* $(,)?) => {
        #[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
        pub enum Prop {
            $(
                #[doc = $doc]
                $variant,
            )*
        }

        impl Prop {
            /// Returns the camelCase name of the property
            pub fn camel_name(self) -> &'static str {
                match self {
                    $(Prop::$variant => $camel,)*
                }
            }

            /// Returns the UPPER_CASE name of the property
            pub fn name(self) -> &'static str {
                match self {
                    $(Prop::$variant => stringify!($variant),)*
                }
            }

            /// Returns whether this property is morel-rust's own, not
            /// morel-java's; `Sys.showAll` does not list it.
            pub fn is_port_only(self) -> bool {
                matches!(
                    self,
                    Prop::Echo | Prop::Idempotent | Prop::Mode | Prop::ShowBanner
                )
            }

            /// Returns whether this property is required: whether its
            /// type is not an option, and so admits no `NONE`.
            pub fn is_required(self) -> bool {
                !self.prop_type().option
            }

            /// Returns the property's Morel type.
            pub fn prop_type(self) -> PropType {
                match self {
                    $(Prop::$variant => $type,)*
                }
            }

            /// Returns the default value of property
            pub fn default_value(self) -> PropVal {
                match self {
                    $(Prop::$variant => $default.unwrap(),)*
                }
            }

            /// Returns the default value of the property, or `None` if it
            /// has none. A property of option type whose default is NONE
            /// is one of those.
            pub fn maybe_default_value(self) -> Option<PropVal> {
                match self {
                    $(Prop::$variant => $default,)*
                }
            }

            /// Returns the documentation for this property
            pub fn documentation(self) -> &'static str {
                match self {
                    $(Prop::$variant => $doc,)*
                }
            }

            /// Looks up a property by name.
            ///
            /// A property has two names, the camelCase name (for example
            /// "printLength") and the UPPER_CASE name ("PRINT_LENGTH");
            /// both are accepted. The match is case-sensitive, and other
            /// spellings (for example "printlength") are not recognized.
            pub fn lookup(prop_name: &str) -> Option<Self> {
                $(
                    if prop_name == $camel
                        || prop_name == upper_name($camel)
                    {
                        return Some(Prop::$variant);
                    }
                )*

                None
            }

            /// Returns all properties in declaration order
            pub fn all() -> &'static [Self] {
                &[$(Prop::$variant,)*]
            }

            pub fn str_to_val(&self, str: &str) -> PropVal {
                match &self {
                    Prop::Directory | Prop::ScriptDirectory => {
                        PropVal::PathBuf(Rc::new(PathBuf::from(str)))
                    }
                    Prop::Output => {
                        PropVal::Output(Output::from_str(str).unwrap())
                    },
                    Prop::InlinePassCount | Prop::StringFold => {
                        PropVal::Int(str.parse().unwrap())
                    },
                    Prop::RangeMaxLength => {
                        PropVal::BigInt(Rc::new(BigInt::parse(str).unwrap()))
                    },
                    _ => todo!("str_to_val: {}", self.camel_name())
                }
            }

            fn get_bool(&self, configurable: &impl Configurable) -> bool {
                match configurable.get(*self) {
                    PropVal::Bool(b) => b,
                    _ => todo!("wrong type")
                }
            }

            pub fn get_int(&self, configurable: &impl Configurable) -> i32 {
                match configurable.get(*self) {
                    PropVal::Int(i) => i,
                    _ => todo!("wrong type")
                }
            }

            pub fn get_output(
                &self,
                configurable: &impl Configurable,
            ) -> Output {
                match configurable.get(*self) {
                    PropVal::Output(x) => x,
                    _ => todo!("wrong type")
                }
            }

            pub fn set_bool(
                &self,
                configurable: &mut impl Configurable,
                b: bool,
            ) {
                configurable.set(*self, &PropVal::Bool(b));
            }

            pub fn set_int(
                &self,
                configurable: &mut impl Configurable,
                i: i32,
            ) {
                configurable.set(*self, &PropVal::Int(i));
            }

            pub fn set_output(
                &self,
                configurable: &mut impl Configurable,
                x: Output,
            ) {
                configurable.set(*self, &PropVal::Output(x));
            }
        }
    };
}

/// Converts a property's camelCase name to its UPPER_CASE name; for
/// example, "printLength" becomes "PRINT_LENGTH".
fn upper_name(camel_name: &str) -> String {
    let mut s = String::with_capacity(camel_name.len() + 4);
    for c in camel_name.chars() {
        if c.is_ascii_uppercase() {
            s.push('_');
        }
        s.push(c.to_ascii_uppercase());
    }
    s
}

/// Creates the banner string for the Morel shell.
pub fn create_banner() -> String {
    let morel_version = env!("CARGO_PKG_VERSION");

    // Get Rust compiler version
    let rust_version = rustc_version::version()
        .map_or_else(|_| "unknown".to_string(), |v| v.to_string());

    // Check if running under WASM
    #[cfg(target_arch = "wasm32")]
    {
        // Get wasm-bindgen version from environment
        let wasm_core = env!("CARGO_PKG_VERSION_MAJOR");
        format!(
            "morel-rust version {} (rust version {}, wasm32 core {}.0)",
            morel_version, rust_version, wasm_core
        )
    }

    #[cfg(not(target_arch = "wasm32"))]
    {
        format!(
            "morel-rust version {} (rust version {})",
            morel_version, rust_version
        )
    }
}

define_props! {
    // lint: sort until '#}' where '##[A-Za-z]+'
    Banner => {
        doc: "String property 'banner' is the startup banner message \
              displayed when launching the Morel shell. This property is \
              read-only and should not be modified via Sys.set.",
        camel_name: "banner",
        default: Some(PropVal::String(Rc::new(create_banner()))),
        type: T_STRING,
    },

    ColorScheme => {
        doc: "String property 'colorScheme' selects the color scheme used for \
               syntax highlighting in the shell: a built-in scheme ('dark', \
               'light' or 'none'), or the name of a user-defined scheme. If \
               unset (the default), the scheme is deduced from the \
               environment (see Sys.deduceColorScheme).",
        camel_name: "colorScheme",
        default: None as Option<PropVal>,
        type: T_STRING_OPT,
    },

    Directory => {
        doc: "File property 'directory' is the path of the directory that the \
               `file` variable maps to in this connection. The default value \
               is the empty string; many tests use the 'src/test/resources' \
               directory; when launched via the `morel` shell script, the \
               default value is the shell's current directory.",
        camel_name: "directory",
        default: Some(PropVal::String(Rc::new(String::new()))),
        type: T_FILE,
    },

    Echo => {
        doc: "Boolean property 'echo' controls whether the shell echoes \
                each read input line back to the output. Used for \
                transcript-style output of script files.",
        camel_name: "echo",
        default: Some(PropVal::Bool(false)),
        type: T_BOOL,
    },

    ExcludeStructures => {
        doc: "String property 'excludeStructures' is a regular expression \
               that controls which built-in structures are excluded from \
               the environment. A structure whose name matches the regex \
               is excluded. Default is '^Test$', which excludes the 'Test' \
               structure.",
        camel_name: "excludeStructures",
        default: Some(PropVal::String(Rc::new(String::from("^Test$")))),
        type: T_STRING,
    },

    Hybrid => {
        doc: "Boolean property 'hybrid' controls whether to try to create a \
               hybrid execution plan that uses Apache Calcite relational \
               algebra wherever possible. Default is false.",
        camel_name: "hybrid",
        default: Some(PropVal::Bool(false)),
        type: T_BOOL,
    },

    Idempotent => {
        doc: "Boolean property 'idempotent' controls whether the shell \
                generates itself on successful execution.",
        camel_name: "idempotent",
        default: Some(PropVal::Bool(false)),
        type: T_BOOL,
    },

    InlinePassCount => {
        doc: "Maximum number of inlining passes.",
        camel_name: "inlinePassCount",
        default: Some(PropVal::Int(5)),
        type: T_INT,
    },

    LineWidth => {
        doc: "Integer property 'lineWidth' controls printing. The length at \
               which lines are wrapped. It is based upon the 'linewidth' \
               property in the PRINTCONTROL signature of the Standard Basis \
               Library. Default is 79.",
        camel_name: "lineWidth",
        default: Some(PropVal::Int(79)),
        type: T_NON_NEG_INT_OPT,
    },

    MatchCoverageEnabled => {
        doc: "Boolean property 'matchCoverageEnabled' controls whether to \
               check the coverage of patterns. If true (the default), Morel \
               warns if patterns are redundant and gives errors if patterns \
               are not exhaustive. If false, Morel does not analyze pattern \
               coverage, and therefore will not give warnings or errors.",
        camel_name: "matchCoverageEnabled",
        default: Some(PropVal::Bool(true)),
        type: T_BOOL,
    },

    MatchStrict => {
        doc: "Boolean property 'matchStrict' controls how the script-test \
               harness matches output. If false (the default), the harness \
               adapts equivalent output (modulo whitespace and bag-element \
               order) to the expected text, so a script stays idempotent \
               across runs where bag iteration order or wrapping may differ. \
               If true, output must match verbatim, so exact formatting (e.g. \
               pretty-printing) can be tested.",
        camel_name: "matchStrict",
        default: Some(PropVal::Bool(false)),
        type: T_BOOL,
    },

    MaxUseDepth => {
        doc: "Integer option property 'maxUseDepth' is how deeply `use` \
               may nest. A `use` at a greater depth fails as if the file \
               could not be opened, rather than recursing until the stack \
               is exhausted. Default is 50. A script that nests `use` more \
               deeply than that is almost certainly recursing, directly or \
               indirectly, into a file it is already reading. NONE means \
               no limit; a depth, if given, must not be negative.",
        camel_name: "maxUseDepth",
        default: Some(PropVal::Int(50)),
        type: T_NON_NEG_INT_OPT,
    },

    Mode => {
        doc: "How much to validate each statement in a script.",
        camel_name: "mode",
        default: Some(PropVal::Mode(Mode::Evaluate)),
        type: T_ENUM,
    },

    Now => {
        doc: "String property 'now' overrides the current time returned by \
               Time.now() and used by Date.localOffset(). Value is an \
               ISO-8601 instant string (e.g. '2024-01-01T00:00:00Z'). If \
               not set, the system clock is used.",
        camel_name: "now",
        default: None as Option<PropVal>,
        type: T_STRING_OPT,
    },


    Output => {
        doc: "String property 'output' controls how values are printed in \
               the shell. Default is 'classic'.",
        camel_name: "output",
        default: Some(PropVal::Output(Output::Classic)),
        type: T_ENUM,
    },

    PrintDepth => {
        doc: "Integer property 'printDepth' controls printing. The depth of \
               nesting of recursive data structure at which ellipsis begins. \
               It is based upon the 'printDepth' property in the \
               PRINTCONTROL signature of the Standard Basis Library. \
               Default is 5.",
        camel_name: "printDepth",
        default: Some(PropVal::Int(5)),
        type: T_NON_NEG_INT_OPT,
    },

    PrintLength => {
        doc: "Integer property 'printLength' controls printing. The length \
               of lists at which ellipsis begins. It is based upon the \
               'printLength' property in the PRINTCONTROL signature of the \
               Standard Basis Library. Default is 12.",
        camel_name: "printLength",
        default: Some(PropVal::Int(12)),
        type: T_NON_NEG_INT_OPT,
    },

    ProductName => {
        doc: "String property 'productName' is the name of the Morel \
              product. This property is read-only and should not be \
              modified via Sys.set.",
        camel_name: "productName",
        default: Some(PropVal::String(Rc::new("morel-rust".to_string()))),
        type: T_STRING,
    },

    ProductVersion => {
        doc: "String property 'productVersion' is the current version of \
              Morel. This property is read-only and should not be modified \
              via Sys.set.",
        camel_name: "productVersion",
        default: Some(PropVal::String(Rc::new(
            env!("CARGO_PKG_VERSION").to_string()
        ))),
        type: T_STRING,
    },

    RangeMaxLength => {
        doc: "IntInf.int property 'rangeMaxLength' is the largest number \
              of values that expanding a range may produce. A domain is \
              finite but not therefore small: without a limit, a range \
              over 'int' would be enumerated until memory ran out. \
              Default is 2^24 - 1, as 'Vector.maxLen' is. The value may \
              be larger than a Morel 'int' can hold, and is then written \
              as a numeral in a string.",
        camel_name: "rangeMaxLength",
        default: Some(PropVal::BigInt(Rc::new(
            BigInt::from_u128((1 << 24) - 1)
        ))),
        type: T_POS_INT_INF,
    },

    RawStrings => {
        doc: "Integer option property 'rawStrings' controls printing. A \
              string value that contains at least this many newlines is \
              printed as a raw string literal, {|...|}, rather than \
              escaped. Only a top-level string value is printed this way, \
              and only if it contains no tab, carriage return, control \
              character or non-ASCII character, and no space before a \
              newline. A raw string is printed in full, regardless of \
              'stringDepth'. Default is SOME 2; SOME 0 prints every such \
              string raw; NONE means that strings are never printed raw.",
        camel_name: "rawStrings",
        default: Some(PropVal::Int(2)),
        type: T_NON_NEG_INT_OPT,
    },

    Relationalize => {
        doc: "Boolean property 'relationalize' controls conversion to \
                relational algebra. Default is false.",
        camel_name: "relationalize",
        default: Some(PropVal::Bool(false)),
        type: T_BOOL,
    },

    ScriptDirectory => {
        doc: "File property 'scriptDirectory' is the path of the directory \
               where the `use` command looks for scripts. When running a \
               script, it is generally set to the directory that contains \
               the script.",
        camel_name: "scriptDirectory",
        default: Some(PropVal::String(Rc::new(String::new()))),
        type: T_FILE,
    },

    ShowBanner => {
        doc: "Boolean property 'showBanner' controls whether to print the \
              banner at the start of the shell. Default is true.",
        camel_name: "showBanner",
        default: Some(PropVal::Bool(true)),
        type: T_BOOL,
    },

    SparkFallback => {
        doc: "Boolean property 'sparkFallback' says whether a query that \
               cannot run on Spark runs locally instead. morel-rust has no \
               Spark adapter, so the property has no effect; it exists so \
               that the properties are morel-java's. Default is true.",
        camel_name: "sparkFallback",
        default: Some(PropVal::Bool(true)),
        type: T_BOOL,
    },

    SparkPushDown => {
        doc: "Boolean property 'sparkPushDown' says whether queries run on \
               Spark. morel-rust has no Spark adapter, so the property has \
               no effect; it exists so that the properties are \
               morel-java's. Default is false.",
        camel_name: "sparkPushDown",
        default: Some(PropVal::Bool(false)),
        type: T_BOOL,
    },

    StringDepth => {
        doc: "Integer property 'stringDepth' is the length of strings at \
               which ellipsis begins. It is based upon the 'stringDepth' \
               property in the PRINTCONTROL signature of the Standard Basis \
               Library. Default is 70.",
        camel_name: "stringDepth",
        default: Some(PropVal::Int(70)),
        type: T_NON_NEG_INT_OPT,
    },

    StringFold => {
        doc: "Integer property 'stringFold' controls how tabular mode \
               renders long strings. When set, strings longer than this \
               value are folded across multiple lines, breaking at word \
               boundaries when possible. Legal values are 1 or greater. If \
               not set (the default), folding is disabled.",
        camel_name: "stringFold",
        default: None as Option<PropVal>,
        type: T_POS_INT_OPT,
    },

    TerminalBackground => {
        doc: "String property 'terminalBackground' is the terminal's \
               background color, of the form 'rgb:RRRR/GGGG/BBBB'. Set by the \
               shell at startup by querying the terminal; used to deduce the \
               color scheme when 'colorScheme' is unset.",
        camel_name: "terminalBackground",
        default: None as Option<PropVal>,
        type: T_STRING_OPT,
    },

    TimeZone => {
        doc: "String property 'timeZone' overrides the local timezone used by \
               Date.fromTimeLocal(), Date.localOffset(), and Date.date when \
               offset=NONE. Value is a timezone ID (e.g. 'UTC' or \
               'America/New_York'). If not set, the JVM default timezone is \
               used.",
        camel_name: "timeZone",
        default: None as Option<PropVal>,
        type: T_STRING_OPT,
    },
}

/// Allowed values for the Output property.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Output {
    /// Classic output type, same as Standard ML. The default.
    Classic,
    /// Tabular output if the value is a list of records, otherwise classic.
    Tabular,
}

impl Display for Output {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        match self {
            Output::Classic => write!(f, "CLASSIC"),
            Output::Tabular => write!(f, "TABULAR"),
        }
    }
}

impl FromStr for Output {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.to_uppercase().as_str() {
            "CLASSIC" => Ok(Output::Classic),
            "TABULAR" => Ok(Output::Tabular),
            // Just the values: the caller knows which property is
            // being set, and builds the message around them.
            _ => Err("'CLASSIC', 'TABULAR'".to_string()),
        }
    }
}

/// How thoroughly to execute a statement.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Mode {
    Parse,
    Validate,
    Evaluate,
}

impl FromStr for Mode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.to_uppercase().as_str() {
            "EVALUATE" => Ok(Mode::Evaluate),
            "PARSE" => Ok(Mode::Parse),
            "VALIDATE" => Ok(Mode::Validate),
            _ => Err("'EVALUATE', 'PARSE', 'VALIDATE'".to_string()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::session::Config as SessionConfig;
    use crate::shell::config::Config;

    #[test]
    fn test_lookup() {
        // Every property can be looked up under either of its names.
        for prop in Prop::all() {
            assert_eq!(Prop::lookup(prop.camel_name()), Some(*prop));
            assert_eq!(
                Prop::lookup(&upper_name(prop.camel_name())),
                Some(*prop)
            );
        }
        assert_eq!(Prop::lookup("directory"), Some(Prop::Directory));
        assert_eq!(Prop::lookup("DIRECTORY"), Some(Prop::Directory));
        assert_eq!(Prop::lookup("printLength"), Some(Prop::PrintLength));
        assert_eq!(Prop::lookup("PRINT_LENGTH"), Some(Prop::PrintLength));
        assert_eq!(Prop::lookup("invalid"), None);

        // Lookup is case-sensitive; no other spelling is recognized.
        assert_eq!(Prop::lookup("printlength"), None);
        assert_eq!(Prop::lookup("PRINTLENGTH"), None);
        assert_eq!(Prop::lookup("PrintLength"), None);
        assert_eq!(Prop::lookup("Directory"), None);
    }

    #[test]
    fn test_documentation() {
        assert!(Prop::Directory.documentation().contains("directory"));
        assert!(Prop::Hybrid.documentation().contains("hybrid"));
    }

    #[test]
    fn test_default_values() {
        let shell_config = Config::default();
        assert_eq!(Prop::LineWidth.get_int(&shell_config), 79);

        let session_config = SessionConfig::default();
        assert!(!Prop::Hybrid.get_bool(&session_config));
        assert_eq!(Prop::Output.get_output(&session_config), Output::Classic);

        let mut session_config2 = SessionConfig::default();
        assert!(!Prop::Hybrid.get_bool(&session_config2));
        Prop::Hybrid.set_bool(&mut session_config2, true);
        assert!(Prop::Hybrid.get_bool(&session_config2));
        Prop::Hybrid.set_bool(&mut session_config2, false);
        assert!(!Prop::Hybrid.get_bool(&session_config2));

        let mut shell_config2 = Config::default();
        Prop::LineWidth.set_int(&mut shell_config2, 100);
        assert_eq!(Prop::LineWidth.get_int(&shell_config2), 100);
    }

    #[test]
    fn test_all_properties() {
        let all_props = Prop::all();
        assert_eq!(all_props.len(), 30);
        // Morel-java's 26, and four of morel-rust's own.
        let port_only = all_props.iter().filter(|p| p.is_port_only()).count();
        assert_eq!(port_only, 4);
        assert!(all_props.contains(&Prop::SparkFallback));
        assert!(all_props.contains(&Prop::SparkPushDown));
        assert!(all_props.contains(&Prop::Directory));
        assert!(all_props.contains(&Prop::LineWidth));
        assert!(all_props.contains(&Prop::MaxUseDepth));
        assert!(all_props.contains(&Prop::Now));
        assert!(all_props.contains(&Prop::ProductName));
        assert!(all_props.contains(&Prop::ProductVersion));
        assert!(all_props.contains(&Prop::ShowBanner));
        assert!(all_props.contains(&Prop::TimeZone));
    }
}
