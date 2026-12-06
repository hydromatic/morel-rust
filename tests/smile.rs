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

mod foodmart;

use morel::compile::rel_translator::take_shadow;
use morel::shell::ScriptTest;
use std::env;
use std::panic::resume_unwind;
use std::thread::Builder;

/// Returns the custom stack size (in bytes) to use when running `file_name`,
/// or `None` to use the default thread stack.
///
/// `type.smli`'s type inference recurses deeply enough to overflow libtest's
/// default thread stack in debug builds (release stack frames are smaller and
/// fit), so it gets a larger stack in debug builds only. `match.smli`
/// evaluates `ack 3 3`, which also recurses deeply. `fixed-point.smli`
/// computes a transitive closure over the states of the USA; its rows are
/// long rather than its recursion deep, but the two together need more than
/// libtest's default. The shell runs it on the main thread, which has enough.
fn custom_stack_size(file_name: &str) -> Option<usize> {
    if file_name.ends_with("/match.smli")
        || file_name.ends_with("/fixed-point.smli")
        || cfg!(debug_assertions) && file_name.ends_with("/type.smli")
    {
        Some(64 * 1024 * 1024)
    } else {
        None
    }
}

/// Runs an idempotent script as a test, using a custom stack size if one is
/// required.
fn run_script(file_name: &str) {
    run_script_with(file_name, custom_stack_size(file_name));
}

/// Runs an idempotent script as a test, optionally on a thread with a custom
/// stack size.
///
/// If `stack_size` is `Some`, spawns a thread with that stack and recursively
/// runs the script (with `None`) on it, propagating any panic (such as the
/// "Files differ" assertion) unchanged; otherwise runs the script inline.
fn run_script_with(file_name: &str, stack_size: Option<usize>) {
    if let Some(stack_size) = stack_size {
        let file = file_name.to_string();
        let handle = Builder::new()
            .stack_size(stack_size)
            .spawn(move || run_script_with(&file, None))
            .expect("failed to spawn test thread");
        if let Err(panic) = handle.join() {
            resume_unwind(panic);
        }
    } else {
        let mut script_test = ScriptTest::default();
        if foodmart::binds_data_sets(file_name) {
            script_test = script_test.with_setup(foodmart::bind);
        }
        script_test.run(file_name).expect("should work");
        // The shadow built a tree for every query the script compiled.
        // A tree that fails an invariant is a finding whichever
        // implementation is wrong, and it would otherwise go
        // unnoticed: nothing in the script reads it.
        let shadow = take_shadow();
        // Reading the tally is what buys coverage -- it took the
        // translator from 958 queries to 1,338 in an afternoon -- and
        // there was no way to read it without editing this file, since
        // it prints only when the assertion below fires. Run
        // `MOREL_SHADOW_TALLY=1 cargo test --test smile -- --nocapture`
        // to see what the translator turned down and why.
        if env::var_os("MOREL_SHADOW_TALLY").is_some() {
            println!(
                "SHADOW {}: {} translated, {} declined\n{}",
                file_name,
                shadow.translated,
                shadow.declined,
                shadow
                    .reasons
                    .iter()
                    .map(|(reason, n)| format!(
                        "{:5}  {}\n         e.g. {}",
                        n,
                        reason,
                        shadow.examples.get(reason).map_or("", String::as_str)
                    ))
                    .collect::<Vec<_>>()
                    .join("\n")
            );
        }
        assert!(
            shadow.invalid.is_empty(),
            "{}: {} invalid trees, of {} translated and {} declined.\n{}\n\nDeclines:\n{}",
            file_name,
            shadow.invalid.len(),
            shadow.translated,
            shadow.declined,
            shadow.invalid.join("\n"),
            shadow
                .reasons
                .iter()
                .map(|(reason, n)| format!("{:5}  {}", n, reason))
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
}

// lint: sort until 'End smile.rs' where '^fn '

#[test]
fn attribute() {
    run_script("tests/script/attribute.smli");
}

#[test]
fn bag() {
    run_script("tests/script/bag.smli");
}

#[test]
fn blog() {
    run_script("tests/script/blog.smli");
}

#[test]
fn built_in() {
    run_script("tests/script/built-in.smli");
}

#[test]
fn built_in_bag() {
    run_script("tests/script/built-in/bag.smli");
}

#[test]
fn built_in_bool() {
    run_script("tests/script/built-in/bool.smli");
}

#[test]
fn built_in_char() {
    run_script("tests/script/built-in/char.smli");
}

#[test]
fn built_in_datalog() {
    run_script("tests/script/built-in/datalog.smli");
}

#[test]
fn built_in_date() {
    run_script("tests/script/built-in/date.smli");
}

#[test]
fn built_in_decimal() {
    run_script("tests/script/built-in/decimal.smli");
}

#[test]
fn built_in_either() {
    run_script("tests/script/built-in/either.smli");
}

#[test]
fn built_in_fn() {
    run_script("tests/script/built-in/fn.smli");
}

#[test]
fn built_in_general() {
    run_script("tests/script/built-in/general.smli");
}

#[test]
fn built_in_ieee_real() {
    run_script("tests/script/built-in/ieee-real.smli");
}

#[test]
fn built_in_int() {
    run_script("tests/script/built-in/int.smli");
}

#[test]
fn built_in_int_inf() {
    run_script("tests/script/built-in/int-inf.smli");
}

#[test]
fn built_in_interact() {
    run_script("tests/script/built-in/interact.smli");
}

#[test]
fn built_in_list() {
    run_script("tests/script/built-in/list.smli");
}

#[test]
fn built_in_list_pair() {
    run_script("tests/script/built-in/list-pair.smli");
}

#[test]
fn built_in_math() {
    run_script("tests/script/built-in/math.smli");
}

#[test]
fn built_in_option() {
    run_script("tests/script/built-in/option.smli");
}

#[test]
fn built_in_order() {
    run_script("tests/script/built-in/order.smli");
}

#[test]
fn built_in_pp() {
    run_script("tests/script/built-in/pp.smli");
}

#[test]
fn built_in_range() {
    run_script("tests/script/built-in/range.smli");
}

#[test]
fn built_in_real() {
    run_script("tests/script/built-in/real.smli");
}

#[test]
fn built_in_relational() {
    run_script("tests/script/built-in/relational.smli");
}

#[test]
fn built_in_string() {
    run_script("tests/script/built-in/string.smli");
}

#[test]
fn built_in_string_cvt() {
    run_script("tests/script/built-in/string-cvt.smli");
}

#[test]
fn built_in_sys() {
    run_script("tests/script/built-in/sys.smli");
}

#[test]
fn built_in_time() {
    run_script("tests/script/built-in/time.smli");
}

#[test]
fn built_in_variant() {
    run_script("tests/script/built-in/variant.smli");
}

#[test]
fn built_in_vector() {
    run_script("tests/script/built-in/vector.smli");
}

#[test]
fn built_in_word() {
    run_script("tests/script/built-in/word.smli");
}

#[test]
fn check() {
    run_script("tests/script/check.smli");
}

#[test]
fn closure() {
    run_script("tests/script/closure.smli");
}

#[test]
fn datalog() {
    run_script("tests/script/datalog.smli");
}

#[test]
fn datatype() {
    run_script("tests/script/datatype.smli");
}

#[test]
fn dual() {
    run_script("tests/script/dual.smli");
}

#[test]
fn dummy() {
    run_script("tests/script/dummy.smli");
}

#[test]
fn exception() {
    run_script("tests/script/exception.smli");
}

#[test]
fn file() {
    run_script("tests/script/file.smli");
}

#[test]
fn fixed_point() {
    run_script("tests/script/fixed-point.smli");
}

#[test]
fn foreign() {
    run_script("tests/script/foreign.smli");
}

#[test]
fn highlight() {
    run_script("tests/script/highlight.smli");
}

#[test]
fn hybrid() {
    run_script("tests/script/hybrid.smli");
}

#[test]
fn idempotent() {
    run_script("tests/script/idempotent.smli");
}

#[test]
fn it() {
    run_script("tests/script/it.smli");
}

#[test]
fn logic() {
    run_script("tests/script/logic.smli");
}

#[test]
fn match_test() {
    run_script("tests/script/match.smli");
}

#[test]
fn misc() {
    run_script("tests/script/misc.smli");
}

#[test]
fn optimize() {
    run_script("tests/script/optimize.smli");
}

#[test]
fn overload() {
    run_script("tests/script/overload.smli");
}

/// Postfix method-call syntax (hydromatic/morel#346).
#[test]
fn parse() {
    run_script("tests/script/parse.smli");
}

#[test]
fn postfix() {
    run_script("tests/script/postfix.smli");
}

#[test]
fn pretty() {
    run_script("tests/script/pretty.smli");
}

#[test]
fn range() {
    run_script("tests/script/range.smli");
}

#[test]
fn regex_example() {
    run_script("tests/script/regex-example.smli");
}

#[test]
fn rel_tree() {
    run_script("tests/script/rel-tree.smli");
}

#[test]
fn relational() {
    run_script("tests/script/relational.smli");
}

#[test]
fn scott() {
    run_script("tests/script/scott.smli");
}

#[test]
fn scott_queries() {
    run_script("tests/script/scott-queries.smli");
}

#[test]
fn signature() {
    run_script("tests/script/signature.smli");
}

#[test]
fn simple() {
    run_script("tests/script/simple.smli");
}

#[test]
fn such_that() {
    run_script("tests/script/such-that.smli");
}

#[test]
fn tail_recursion() {
    run_script("tests/script/tail-recursion.smli");
}

/// Runs only when `MOREL_TPCDS` names the TPC-DS data set; see
/// `ScriptTest`'s handling of `(*) requires:`.
#[test]
fn tpcds_10m() {
    run_script("tests/script/tpcds-10m.smli");
}

#[test]
fn type_() {
    run_script("tests/script/type.smli");
}

#[test]
fn type_alias() {
    run_script("tests/script/type-alias.smli");
}

#[test]
fn type_inference() {
    run_script("tests/script/type-inference.smli");
}

#[test]
fn use_1_sml() {
    run_script("tests/script/use-1.sml");
}

#[test]
fn use_self_sml() {
    run_script("tests/script/use-self.sml");
}

/// `use.sml` is morel-java's but for one line: a type-conflict message
/// naming its two types in the other order. `"x is now " ^ x`, with
/// `x` an int, is `conflict: int vs string` in morel-java and
/// `string vs int` here. It says the same thing about the same two
/// types, so the script runs, and the transcript records what
/// morel-rust says.
///
/// Neither order is a rule either project chose. Each is
/// self-consistent -- the same order whichever way the operands are
/// written -- because the order falls out of the unifier's queue:
/// `WorkQueue::add` normalises a (non-variable, variable) pair by
/// swapping it, so which type is named first follows from the queue
/// discipline and not from any one call site.
#[test]
fn use_sml() {
    run_script("tests/script/use.sml");
}

#[test]
fn variant() {
    run_script("tests/script/variant.smli");
}

#[test]
fn wordle() {
    run_script("tests/script/wordle.smli");
}

// End smile.rs
