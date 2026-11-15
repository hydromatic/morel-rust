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

//! Row sink infrastructure for push-based query evaluation.
//!
//! This module provides an alternative to the pull-based query evaluation in
//! `Code::eval_from`. Instead of accumulating results in vectors, row sinks
//! form a pipeline where rows are pushed downstream.
//!
//! ## Architecture
//!
//! - **RowSink trait**: Defines the protocol (start, accept, result)
//! - **ScanRowSink**: Iterates collections and binds patterns
//! - **WhereRowSink**: Filters rows based on conditions
//! - **UnionRowSink**: Combines multiple collections
//! - **CollectRowSink**: Terminal sink that accumulates results
//!

use crate::eval::code::{Code, EvalEnv, Frame};
use crate::eval::comparator::Comparator;
use crate::eval::val::Val;
use crate::shell::kernel::MorelError;
use indexmap::IndexMap;
use std::collections::HashMap;
use std::fmt::{Debug, Formatter, Result as FmtResult};
use std::rc::Rc;
use std::sync::Arc;

/// Factory for creating row sink pipelines.
///
/// Wraps a function pointer to allow [Clone]/[PartialEq]/[Debug] on the
/// [Code] enum.
pub struct RowSinkFactory(Arc<dyn Fn() -> Box<dyn RowSink>>);

impl RowSinkFactory {
    pub fn new(f: impl Fn() -> Box<dyn RowSink> + 'static) -> Self {
        Self(Arc::new(f))
    }

    pub fn create(&self) -> Box<dyn RowSink> {
        self.0()
    }
}

impl Clone for RowSinkFactory {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl PartialEq for RowSinkFactory {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Debug for RowSinkFactory {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "RowSinkFactory(...)")
    }
}

/// Accepts rows produced by a supplier as part of a `from` step.
///
/// This is a push-based pipeline pattern where:
/// - `start(r, f)` initializes the sink before processing
/// - `accept(r, f)` processes one row from upstream
/// - `result(r, f)` retrieves the final results after all rows are processed
pub trait RowSink {
    /// Initializes the sink before processing rows.
    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError>;

    /// Accepts and processes a single row.
    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError>;

    /// Returns the final results after all rows have been processed.
    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError>;

    /// Writes this sink, and the sinks downstream of it, in the format
    /// that `Sys.plan` prints.
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult;
}

/// Returns whether `code` is the constant `true`. The condition of a scan
/// or join is constant `true` when the step has no filter; morel-java
/// leaves the condition out of the plan in that case, and so do we.
fn is_constant_true(code: &Code) -> bool {
    matches!(code, Code::Constant(_, Val::Bool(true)))
}

/// Writes the operands of a set operator as `arg0 c0, arg1 c1, `, including
/// the trailing separator, so that a `sink` argument can follow.
fn write_args(f: &mut Formatter<'_>, codes: &[Code]) -> FmtResult {
    for (i, code) in codes.iter().enumerate() {
        write!(f, "arg{} {}, ", i, code)?;
    }
    Ok(())
}

/// What a join's scan passes on for an input row.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Emit {
    /// A row for each element that matches.
    Each,
    /// The input row, once, if an element matches: a semi-join. The
    /// scan stops at the first match.
    IfAny,
    /// The input row, once, if no element matches: an anti-join. The
    /// scan stops at the first match.
    IfNone,
}

impl Emit {
    /// The name a join that emits this way has in a plan, after
    /// `prefix`, which is `join` or `hashJoin`.
    fn plan_name(self, hash: bool) -> &'static str {
        match (self, hash) {
            (Emit::Each, false) => "join",
            (Emit::IfAny, false) => "semiJoin",
            (Emit::IfNone, false) => "antiJoin",
            (Emit::Each, true) => "hashJoin",
            (Emit::IfAny, true) => "hashSemiJoin",
            (Emit::IfNone, true) => "hashAntiJoin",
        }
    }
}

/// Implementation of RowSink for a scan or `join` step.
///
/// Iterates over a collection, binds each element to a pattern,
/// evaluates an optional condition, and passes matching rows downstream.
///
/// Although its name is "scan", it is actually a dependent join. The
/// collection is evaluated each time a row is sent to this sink by
/// calling the [RowSink::accept] method. To use this sink as the first step
/// of a pipeline, you must send exactly one row to `accept`.
pub struct ScanRowSink {
    pat_code: Code,
    collection_code: Code,
    condition_code: Code,
    /// Frame slot holding the ordinal of the candidate pair, when the
    /// condition reads it. Counted continuously across the join, because
    /// that is the rate at which the condition is evaluated: the pairs do
    /// not exist until this sink runs, so no earlier step could have
    /// materialized the value as a field.
    ordinal_slot: Option<usize>,
    next_ordinal: i32,
    row_sink: Box<dyn RowSink>,
    /// For a `left join`: the frame slots bound by this scan's pattern, whose
    /// values are wrapped in `SOME` on a match (and set to `NONE` when an
    /// input row matches nothing). Empty for an inner scan/join.
    optional_slots: Vec<usize>,
    /// What to pass on for an input row.
    emit: Emit,
    /// Whether the collection reads nothing of the input row, and so is
    /// evaluated once, for the first row, rather than for each row.
    independent: bool,
    /// The collection, once evaluated, if it is independent.
    collection: Option<Val>,
}

impl ScanRowSink {
    /// Creates a scan sink. `optional_slots` non-empty makes it a `left join`:
    /// matched rows wrap those slots in `SOME`, and an input row with no match
    /// is emitted once with those slots set to `NONE`.
    pub fn new_with_join(
        pat_code: Code,
        collection_code: Code,
        condition_code: Code,
        row_sink: Box<dyn RowSink>,
        optional_slots: Vec<usize>,
        ordinal_slot: Option<usize>,
    ) -> Self {
        Self {
            pat_code,
            collection_code,
            condition_code,
            ordinal_slot,
            next_ordinal: 0,
            row_sink,
            optional_slots,
            emit: Emit::Each,
            independent: false,
            collection: None,
        }
    }

    /// Says whether the collection reads nothing of the input row, so that
    /// it may be evaluated once rather than for each row.
    pub fn with_independent(mut self, independent: bool) -> Self {
        self.independent = independent;
        self
    }

    /// Makes this scan a semi-join or anti-join.
    pub fn with_emit(mut self, emit: Emit) -> Self {
        self.emit = emit;
        self
    }

    /// Writes the candidate pair's ordinal into its slot, if the condition
    /// reads one, and advances the count. Called once per pair, before the
    /// condition is evaluated, whether or not the condition succeeds.
    fn advance_ordinal(&mut self, f: &mut Frame) {
        if let Some(slot) = self.ordinal_slot {
            f.vals[slot] = Val::Int(self.next_ordinal);
            self.next_ordinal += 1;
        }
    }
}

impl RowSink for ScanRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(
            f,
            "{}(pat {}, exp {}",
            self.emit.plan_name(false),
            self.pat_code,
            self.collection_code
        )?;
        if !is_constant_true(&self.condition_code) {
            write!(f, ", condition {}", self.condition_code)?;
        }
        write!(f, ", sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // The pair count runs continuously across the whole join, so it is
        // reset here, once per execution, not per incoming row.
        self.next_ordinal = 0;
        self.collection = None;
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Evaluate the collection to iterate over in the current environment.
        // This is key for joins: each time accept() is called, we iterate
        // the collection in the context of the current row from upstream.
        //
        // For example, in
        //   "from e in emps, d in depts where e.deptno = d.deptno":
        // - The first ScanRowSink iterates over emps, binds each to 'e'.
        // - For each employee, the second ScanRowSink (downstream)
        //   evaluates depts (which may reference 'e') and iterates,
        //   binding each dept to 'd'.
        // - This creates a nested loop = cross join.
        //
        // A collection that reads nothing of the row, as in a cross join of
        // two lists, is evaluated once, for the first row.
        let collection = if let Some(collection) = &self.collection {
            collection.clone()
        } else {
            let collection = self.collection_code.eval_f0(r, f)?;
            if self.independent {
                self.collection = Some(collection.clone());
            }
            collection
        };
        let items = collection.expect_list();

        // Iterate over elements in the collection.
        // For each element, we:
        // 1. Bind it to the pattern (updates frame slots in place).
        // 2. Evaluate the condition.
        // 3. If true, pass the current frame state downstream.
        let left_join = !self.optional_slots.is_empty();
        let mut any_match = false;
        for item in items {
            // Try to bind the pattern to this item.
            // BindSlot will write to f.vals[slot] = item.
            let matched = self.pat_code.eval_f1(r, f, item)?;
            if matched.expect_bool() {
                // Evaluate the condition in the extended environment. For a
                // `left join` the condition sees the raw, unwrapped values.
                self.advance_ordinal(f);
                let condition = self.condition_code.eval_f0(r, f)?;
                if condition.expect_bool() {
                    if self.emit != Emit::Each {
                        // A semi-join or anti-join needs only to know
                        // that an element matches.
                        any_match = true;
                        break;
                    }
                    if left_join {
                        // Wrap the newly scanned fields in `SOME` — they are
                        // optional downstream.
                        for &slot in &self.optional_slots {
                            let v =
                                std::mem::replace(&mut f.vals[slot], Val::Unit);
                            f.vals[slot] = Val::Some(Box::new(v));
                        }
                        any_match = true;
                    }
                    // Pass this row downstream. The downstream sink will see
                    // all bindings from upstream plus our new binding. One
                    // possible 'error' code is EarlyReturn, which indicates
                    // that sending more rows will not change the result.
                    self.row_sink.accept(r, f)?;
                }
            }
        }
        match self.emit {
            Emit::Each => {}
            Emit::IfAny if any_match => return self.row_sink.accept(r, f),
            Emit::IfNone if !any_match => return self.row_sink.accept(r, f),
            Emit::IfAny | Emit::IfNone => return Ok(()),
        }
        if left_join && !any_match {
            // `left join` with no matching right row: emit the input row once
            // with `NONE` for the newly scanned fields.
            for &slot in &self.optional_slots {
                f.vals[slot] = Val::Unit;
            }
            self.row_sink.accept(r, f)?;
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for a `join` (or `left join`) step whose
/// condition has an equality between a key over the input row and a key
/// over the scanned element: a hash join.
///
/// The collection does not read the input row, so it is evaluated once,
/// on the first row of an execution, and its elements put into buckets
/// by their key; each input row then reads only the bucket of its own
/// key, in the order of the collection, and evaluates the whole
/// condition for each element there. The answer, and its order, are
/// those of [ScanRowSink]'s nested loop.
pub struct HashScanRowSink {
    pat_code: Code,
    collection_code: Code,
    condition_code: Code,
    /// Evaluated for each input row, over the row.
    left_key_code: Code,
    /// Evaluated for each element, over the element bound to the pattern.
    right_key_code: Code,
    row_sink: Box<dyn RowSink>,
    /// As for [ScanRowSink]: for a `left join`, the slots bound by the
    /// pattern, wrapped in `SOME` on a match. Empty for an inner join.
    optional_slots: Vec<usize>,
    /// The elements of the collection, by key; built on the first row.
    buckets: Option<Rc<HashMap<Val, Vec<Val>>>>,
    /// What to pass on for an input row.
    emit: Emit,
}

impl HashScanRowSink {
    /// Creates a hash join sink. `optional_slots` non-empty makes it a
    /// `left join`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        pat_code: Code,
        collection_code: Code,
        condition_code: Code,
        left_key_code: Code,
        right_key_code: Code,
        row_sink: Box<dyn RowSink>,
        optional_slots: Vec<usize>,
    ) -> Self {
        Self {
            pat_code,
            collection_code,
            condition_code,
            left_key_code,
            right_key_code,
            row_sink,
            optional_slots,
            buckets: None,
            emit: Emit::Each,
        }
    }

    /// Makes this join a semi-join or anti-join.
    pub fn with_emit(mut self, emit: Emit) -> Self {
        self.emit = emit;
        self
    }

    /// Puts the collection's elements into buckets by key.
    #[allow(clippy::mutable_key_type)] // a hashable key never holds RecCell
    fn build(
        &self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<HashMap<Val, Vec<Val>>, MorelError> {
        let collection = self.collection_code.eval_f0(r, f)?;
        let mut buckets: HashMap<Val, Vec<Val>> = HashMap::new();
        for item in collection.expect_list() {
            if self.pat_code.eval_f1(r, f, item)?.expect_bool() {
                let key = hash_key(self.right_key_code.eval_f0(r, f)?);
                buckets.entry(key).or_default().push(item.clone());
            }
        }
        Ok(buckets)
    }
}

/// Returns a value as a key of a hash join: as Morel's `=` compares it,
/// an empty list is the unit.
fn hash_key(v: Val) -> Val {
    match v {
        Val::List(ref items) if items.is_empty() => Val::Unit,
        other => other,
    }
}

impl RowSink for HashScanRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(
            f,
            "{}(pat {}, exp {}, leftKey {}, rightKey {}, condition {}, \
             sink ",
            self.emit.plan_name(true),
            self.pat_code,
            self.collection_code,
            self.left_key_code,
            self.right_key_code,
            self.condition_code
        )?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // The collection may read what the query does, such as the
        // argument of the function it is in, so it is read again for
        // each execution.
        self.buckets = None;
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        let buckets = if let Some(buckets) = &self.buckets {
            Rc::clone(buckets)
        } else {
            let buckets = Rc::new(self.build(r, f)?);
            self.buckets = Some(Rc::clone(&buckets));
            buckets
        };
        let key = hash_key(self.left_key_code.eval_f0(r, f)?);
        let left_join = !self.optional_slots.is_empty();
        let mut any_match = false;
        for item in buckets.get(&key).into_iter().flatten() {
            if !self.pat_code.eval_f1(r, f, item)?.expect_bool() {
                continue;
            }
            // The condition is evaluated only for the elements of the
            // bucket, so one that would raise for a pair whose keys
            // differ does not.
            if !self.condition_code.eval_f0(r, f)?.expect_bool() {
                continue;
            }
            if self.emit != Emit::Each {
                // A semi-join or anti-join needs only to know that an
                // element matches.
                any_match = true;
                break;
            }
            if left_join {
                for &slot in &self.optional_slots {
                    let v = std::mem::replace(&mut f.vals[slot], Val::Unit);
                    f.vals[slot] = Val::Some(Box::new(v));
                }
                any_match = true;
            }
            self.row_sink.accept(r, f)?;
        }
        match self.emit {
            Emit::Each => {}
            Emit::IfAny if any_match => return self.row_sink.accept(r, f),
            Emit::IfNone if !any_match => return self.row_sink.accept(r, f),
            Emit::IfAny | Emit::IfNone => return Ok(()),
        }
        if left_join && !any_match {
            for &slot in &self.optional_slots {
                f.vals[slot] = Val::Unit;
            }
            self.row_sink.accept(r, f)?;
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for a `right join` or `full join` step.
///
/// Unlike [ScanRowSink] (a dependent, nested-loop join), the source collection
/// of a `right`/`full` join must be independent of the input row, so it is
/// materialized once in [RowSink::start]. Each input row probes the
/// materialized source: matching source rows are emitted with the input
/// (left) fields wrapped in `SOME`; source rows that no input row matches are
/// emitted in [RowSink::result] with the left fields set to `NONE`.
///
/// For a `full join` the source fields are themselves optional, so they are
/// wrapped in `SOME` on a match, and an input row that matches no source row
/// is emitted with the source fields set to `NONE`.
pub struct BuildJoinRowSink {
    pat_code: Code,
    collection_code: Code,
    condition_code: Code,
    row_sink: Box<dyn RowSink>,
    /// Frame slots bound by upstream (the "left" / input fields). Wrapped in
    /// `SOME` for emitted matches and set to `NONE` for unmatched source rows.
    left_slots: Vec<usize>,
    /// Frame slots bound by this scan's pattern (the "right" / source fields).
    source_slots: Vec<usize>,
    /// `true` for a `full join`: the source fields are optional too.
    optional_source: bool,
    /// `true` for a `full join`: emit input rows that match no source row.
    full_join: bool,
    /// The materialized source collection (filled in `start`).
    source_items: Vec<Val>,
    /// Per source row: whether some input row matched it.
    matched: Vec<bool>,
}

impl BuildJoinRowSink {
    pub fn new(
        pat_code: Code,
        collection_code: Code,
        condition_code: Code,
        row_sink: Box<dyn RowSink>,
        left_slots: Vec<usize>,
        source_slots: Vec<usize>,
        optional_source: bool,
        full_join: bool,
    ) -> Self {
        Self {
            pat_code,
            collection_code,
            condition_code,
            row_sink,
            left_slots,
            source_slots,
            optional_source,
            full_join,
            source_items: Vec::new(),
            matched: Vec::new(),
        }
    }

    /// Wraps the given frame slots in `SOME`.
    fn wrap_some(f: &mut Frame, slots: &[usize]) {
        for &slot in slots {
            let v = std::mem::replace(&mut f.vals[slot], Val::Unit);
            f.vals[slot] = Val::Some(Box::new(v));
        }
    }
}

impl RowSink for BuildJoinRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(
            f,
            "buildJoin(pat {}, exp {}",
            self.pat_code, self.collection_code
        )?;
        if !is_constant_true(&self.condition_code) {
            write!(f, ", condition {}", self.condition_code)?;
        }
        write!(f, ", sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // The source is independent of the input row, so materialize it once.
        let collection = self.collection_code.eval_f0(r, f)?;
        self.source_items = collection.expect_list().to_vec();
        self.matched = vec![false; self.source_items.len()];
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Probe the materialized source with the raw (unwrapped) input and
        // source values, collecting the source rows this input row matches.
        let mut matches: Vec<usize> = Vec::new();
        for idx in 0..self.source_items.len() {
            if self
                .pat_code
                .eval_f1(r, f, &self.source_items[idx])?
                .expect_bool()
                && self.condition_code.eval_f0(r, f)?.expect_bool()
            {
                matches.push(idx);
                self.matched[idx] = true;
            }
        }

        // The input (left) fields are optional in the result, so wrap them in
        // `SOME` while emitting this input row's matches.
        let raw_left: Vec<Val> =
            self.left_slots.iter().map(|&s| f.vals[s].clone()).collect();
        Self::wrap_some(f, &self.left_slots);

        for &idx in &matches {
            self.pat_code.eval_f1(r, f, &self.source_items[idx])?;
            if self.optional_source {
                Self::wrap_some(f, &self.source_slots);
            }
            self.row_sink.accept(r, f)?;
        }

        // `full join`: an input row matching no source row is emitted once with
        // the source fields set to `NONE`.
        if self.full_join && matches.is_empty() {
            for &slot in &self.source_slots {
                f.vals[slot] = Val::Unit;
            }
            self.row_sink.accept(r, f)?;
        }

        // Restore the raw input values for the next input row.
        for (i, &slot) in self.left_slots.iter().enumerate() {
            f.vals[slot] = raw_left[i].clone();
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        // Emit source rows that no input row matched, with the input (left)
        // fields set to `NONE`.
        for idx in 0..self.source_items.len() {
            if !self.matched[idx] {
                for &slot in &self.left_slots {
                    f.vals[slot] = Val::Unit;
                }
                self.pat_code.eval_f1(r, f, &self.source_items[idx])?;
                if self.optional_source {
                    Self::wrap_some(f, &self.source_slots);
                }
                self.row_sink.accept(r, f)?;
            }
        }
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for a `where` step.
///
/// Evaluates a boolean condition and only passes rows downstream if true.
pub struct WhereRowSink {
    filter_code: Code,
    row_sink: Box<dyn RowSink>,
}

impl WhereRowSink {
    pub fn new(filter_code: Code, row_sink: Box<dyn RowSink>) -> Self {
        Self {
            filter_code,
            row_sink,
        }
    }
}

impl RowSink for WhereRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "where(condition {}, sink ", self.filter_code)?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        let condition = self.filter_code.eval_f0(r, f)?;
        if condition.expect_bool() {
            self.row_sink.accept(r, f)?;
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Reads a set-operation (`union`/`intersect`/`except`) row from the given
/// frame slots, in the canonical field-name order that matches the elements of
/// the operation's argument collections. When `wrap`, the slot values form one
/// record/tuple value (`Val::List`); otherwise the single slot holds the row.
fn read_set_op_row(slots: &[usize], wrap: bool, f: &Frame) -> Val {
    if slots.is_empty() {
        // A wildcard scan ('from _ in ...') binds no variables, so its rows
        // are unit -- the same value the operand collection holds, which is
        // what makes them comparable.
        return Val::Unit;
    }
    if wrap {
        Val::List(Rc::new(slots.iter().map(|&s| f.vals[s].clone()).collect()))
    } else {
        f.vals[slots[0]].clone()
    }
}

/// Writes a set-operation row back into the given frame slots (the inverse of
/// [`read_set_op_row`]) so that downstream steps see the bindings.
fn write_set_op_row(slots: &[usize], wrap: bool, f: &mut Frame, row: &Val) {
    if slots.is_empty() {
        // A wildcard scan ('from _ in ...') binds no variables, so the row
        // carries nothing to write; it is a unit value, not a list.
        return;
    }
    if wrap {
        let items = row.expect_list();
        for (i, &slot) in slots.iter().enumerate() {
            f.vals[slot] = items[i].clone();
        }
    } else {
        f.vals[slots[0]] = row.clone();
    }
}

/// Implementation of RowSink for a `union` step.
///
/// First accepts rows from upstream, then evaluates additional collections
/// and passes their elements downstream.
pub struct UnionRowSink {
    slots: Vec<usize>,
    wrap: bool,
    codes: Vec<Code>,
    row_sink: Box<dyn RowSink>,
}

impl UnionRowSink {
    pub fn new(
        slots: Vec<usize>,
        wrap: bool,
        codes: Vec<Code>,
        row_sink: Box<dyn RowSink>,
    ) -> Self {
        Self {
            slots,
            wrap,
            codes,
            row_sink,
        }
    }
}

impl RowSink for UnionRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "union(")?;
        write_args(f, &self.codes)?;
        write!(f, "sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.row_sink.accept(r, f)
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        // Process additional collections from the union.
        let codes = self.codes.clone();
        for code in &codes {
            let collection = code.eval_f0(r, f)?;
            let items = collection.expect_list();
            for item in items {
                write_set_op_row(&self.slots, self.wrap, f, item);
                self.row_sink.accept(r, f)?;
            }
        }
        self.row_sink.result(r, f)
    }
}

/// Row sink that returns true as soon as any row is found.
///
/// Used for `exists` queries to avoid materializing the full result set.
/// This provides O(1) space complexity instead of O(n).
///
/// After the first row is accepted, signals [MorelError::EarlyReturn] to
/// request early termination. Additional [ExistsRowSink::accept] calls are
/// safe but unnecessary (idempotent).
#[derive(Default)]
pub struct ExistsRowSink {
    found: bool,
}

impl ExistsRowSink {
    pub fn new() -> Self {
        Self::default()
    }
}

impl RowSink for ExistsRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "exists")
    }

    fn start(
        &mut self,
        _r: &mut EvalEnv,
        _f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.found = false;
        Ok(())
    }

    fn accept(
        &mut self,
        _r: &mut EvalEnv,
        _f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.found = true;
        // Signal completion - no more rows are needed.
        Err(MorelError::EarlyReturn)
    }

    fn result(
        &mut self,
        _r: &mut EvalEnv,
        _f: &mut Frame,
    ) -> Result<Val, MorelError> {
        Ok(Val::Bool(self.found))
    }
}

/// Implementation of RowSink that collects results into a list.
///
/// This is the terminal sink at the end of the pipeline.
/// See also [ExistsRowSink].
pub struct CollectRowSink {
    code: Code,
    list: Vec<Val>,
}

impl CollectRowSink {
    pub fn new(code: Code) -> Self {
        Self {
            code,
            list: Vec::new(),
        }
    }
}

impl RowSink for CollectRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "collect({})", self.code)
    }

    fn start(
        &mut self,
        _r: &mut EvalEnv,
        _f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.list.clear();
        Ok(())
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        let value = self.code.eval_f0(r, f)?;
        self.list.push(value);
        Ok(())
    }

    fn result(
        &mut self,
        _r: &mut EvalEnv,
        _f: &mut Frame,
    ) -> Result<Val, MorelError> {
        Ok(Val::List(Rc::new(self.list.clone())))
    }
}

/// Implementation of RowSink for an `order` step.
///
/// Accumulates all rows during accept(), then sorts them in result()
/// based on evaluating an order expression, and passes them downstream
/// in sorted order.
///
/// The comparator determines how order keys are compared, allowing for
/// different sort orders (ascending, descending, custom).
pub struct OrderRowSink {
    order_code: Code,
    comparator: Arc<dyn Comparator>,
    /// The actual frame slot indices for the active bindings at this step.
    /// Used to save and restore the frame when sorting rows.
    binding_slots: Vec<usize>,
    row_sink: Box<dyn RowSink>,
    rows: Vec<Val>,
}

impl OrderRowSink {
    pub fn new(
        order_code: Code,
        comparator: Arc<dyn Comparator>,
        binding_slots: Vec<usize>,
        row_sink: Box<dyn RowSink>,
    ) -> Self {
        Self {
            order_code,
            comparator,
            binding_slots,
            row_sink,
            rows: Vec::new(),
        }
    }

    /// Saves the current row's frame slots into a Val for later restoration.
    fn save_row(&self, f: &Frame) -> Val {
        if self.binding_slots.len() == 1 {
            f.vals[self.binding_slots[0]].clone()
        } else {
            Val::List(
                self.binding_slots
                    .iter()
                    .map(|&s| f.vals[s].clone())
                    .collect::<Vec<_>>()
                    .into(),
            )
        }
    }

    /// Restores frame slots from a previously saved row Val.
    fn restore_row(&self, f: &mut Frame, row: Val) {
        if self.binding_slots.len() == 1 {
            f.vals[self.binding_slots[0]] = row;
        } else {
            let items = row.expect_list();
            for (&slot, item) in self.binding_slots.iter().zip(items) {
                f.vals[slot] = item.clone();
            }
        }
    }
}

impl RowSink for OrderRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "order(code {}, sink ", self.order_code)?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.rows.clear();
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        _r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.rows.push(self.save_row(f));
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        // Create tuples of (row_val, order_key) for stable sorting.
        let mut rows_with_keys: Vec<(Val, Val)> = Vec::new();

        for row in &self.rows {
            // Restore the frame to this row's state and evaluate the key.
            self.restore_row(f, row.clone());
            let order_key = self.order_code.eval_f0(r, f)?;
            rows_with_keys.push((row.clone(), order_key));
        }

        // Sort by the order keys using the comparator.
        rows_with_keys.sort_by(|a, b| self.comparator.compare(&a.1, &b.1));

        // Pass sorted rows downstream, catching EarlyReturn to allow
        // short-circuit sinks (take, exists) to terminate early while still
        // delivering the final result.
        for (row, _key) in rows_with_keys {
            self.restore_row(f, row);
            match self.row_sink.accept(r, f) {
                Ok(()) => {}
                Err(MorelError::EarlyReturn) => break,
                Err(e) => return Err(e),
            }
        }

        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for a `skip` step.
///
/// Skips the first N rows and passes the rest downstream.
pub struct SkipRowSink {
    skip_code: Code,
    row_sink: Box<dyn RowSink>,
    remaining: i32,
}

impl SkipRowSink {
    pub fn new(skip_code: Code, row_sink: Box<dyn RowSink>) -> Self {
        Self {
            skip_code,
            row_sink,
            remaining: 0,
        }
    }
}

impl RowSink for SkipRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "skip(count {}, sink ", self.skip_code)?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Evaluate the skip count.
        let skip_val = self.skip_code.eval_f0(r, f)?;
        self.remaining = skip_val.expect_int();
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        if self.remaining > 0 {
            self.remaining -= 1;
        } else {
            self.row_sink.accept(r, f)?;
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for a `take` step.
///
/// Takes the first N rows and ignores the rest.
/// After taking N rows, signals `EarlyReturn` to short-circuit upstream
/// processing.
pub struct TakeRowSink {
    take_code: Code,
    row_sink: Box<dyn RowSink>,
    remaining: i32,
}

impl TakeRowSink {
    pub fn new(take_code: Code, row_sink: Box<dyn RowSink>) -> Self {
        Self {
            take_code,
            row_sink,
            remaining: 0,
        }
    }
}

impl RowSink for TakeRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "take(count {}, sink ", self.take_code)?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Evaluate the take count.
        let take_val = self.take_code.eval_f0(r, f)?;
        self.remaining = take_val.expect_int();
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        if self.remaining > 0 {
            self.remaining -= 1;
            self.row_sink.accept(r, f)?;
        }
        // If we've taken all requested rows, signal early termination.
        if self.remaining == 0 {
            return Err(MorelError::EarlyReturn);
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for an `intersect` step.
///
/// Computes the intersection of the upstream collection with additional
/// collections.
pub struct IntersectRowSink {
    slots: Vec<usize>,
    wrap: bool,
    /// `true` for `intersect distinct`: the input is deduplicated before the
    /// intersection (`distinct(A) ∩ B`), so the result has no duplicates.
    distinct: bool,
    codes: Vec<Code>,
    row_sink: Box<dyn RowSink>,
    seen: Vec<Val>,
}

impl IntersectRowSink {
    pub fn new(
        slots: Vec<usize>,
        wrap: bool,
        distinct: bool,
        codes: Vec<Code>,
        row_sink: Box<dyn RowSink>,
    ) -> Self {
        Self {
            slots,
            wrap,
            distinct,
            codes,
            row_sink,
            seen: Vec::new(),
        }
    }
}

impl RowSink for IntersectRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "intersect(distinct {}, ", self.distinct)?;
        write_args(f, &self.codes)?;
        write!(f, "sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.seen.clear();
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        _r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Collect the current row value. For the `distinct` variant the input
        // is deduplicated here, so the difference/intersection below yields a
        // duplicate-free result.
        let row_val = read_set_op_row(&self.slots, self.wrap, f);
        if !self.distinct || !self.seen.contains(&row_val) {
            self.seen.push(row_val);
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        // For each collection on the right, we need to limit the
        // multiplicities. For example: [3,2,1,3,2] intersect [2,3,2,4]
        // should return [3,2,2] (3 once, 2 twice).
        let codes = self.codes.clone();
        for code in &codes {
            let collection = code.eval_f0(r, f)?;
            let items_slice = collection.expect_list();
            let mut items = items_slice.to_vec();

            // Filter seen to only include items that appear in the right
            // collection, respecting multiplicity. We consume from items
            // as we match.
            let mut new_seen = Vec::new();
            for val in &self.seen {
                // Find and consume one occurrence of val from items.
                if let Some(pos) = items.iter().position(|item| item == val) {
                    new_seen.push(val.clone());
                    items.remove(pos);
                }
            }
            self.seen = new_seen;
        }

        // Pass the remaining items downstream.
        for item in &self.seen {
            write_set_op_row(&self.slots, self.wrap, f, item);
            self.row_sink.accept(r, f)?;
        }
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for an `except` step.
///
/// Removes elements from the upstream collection that appear in additional
/// collections.
pub struct ExceptRowSink {
    slots: Vec<usize>,
    wrap: bool,
    /// `true` for `except distinct`: the input is deduplicated before the
    /// difference (`distinct(A) − B`), so the result has no duplicates.
    distinct: bool,
    codes: Vec<Code>,
    row_sink: Box<dyn RowSink>,
    seen: Vec<Val>,
}

impl ExceptRowSink {
    pub fn new(
        slots: Vec<usize>,
        wrap: bool,
        distinct: bool,
        codes: Vec<Code>,
        row_sink: Box<dyn RowSink>,
    ) -> Self {
        Self {
            slots,
            wrap,
            distinct,
            codes,
            row_sink,
            seen: Vec::new(),
        }
    }
}

impl RowSink for ExceptRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "except(distinct {}, ", self.distinct)?;
        write_args(f, &self.codes)?;
        write!(f, "sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.seen.clear();
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        _r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Collect the current row value. For the `distinct` variant the input
        // is deduplicated here, so the difference/intersection below yields a
        // duplicate-free result.
        let row_val = read_set_op_row(&self.slots, self.wrap, f);
        if !self.distinct || !self.seen.contains(&row_val) {
            self.seen.push(row_val);
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        // For except, we need to respect multiplicities. For example:
        // [1,2,3,4,5,1,5,1,2] except [2,4] should return [1,3,5,1,5,1,2]
        // (2 appears twice on left, once on right, so output once).
        let codes = self.codes.clone();
        for code in &codes {
            let collection = code.eval_f0(r, f)?;
            let items_slice = collection.expect_list();
            let mut items = items_slice.to_vec();

            // Remove items from seen that match items in the except list.
            // We consume from items as we match to respect multiplicity.
            let mut new_seen = Vec::new();
            for val in &self.seen {
                // Try to find and consume one occurrence from the exclude list.
                if let Some(pos) = items.iter().position(|item| item == val) {
                    items.remove(pos);
                    // Item was in except list, so skip it (don't add to
                    // new_seen).
                } else {
                    // Item was NOT in except list, so keep it.
                    new_seen.push(val.clone());
                }
            }
            self.seen = new_seen;
        }

        // Pass the remaining items downstream.
        for item in &self.seen {
            write_set_op_row(&self.slots, self.wrap, f, item);
            self.row_sink.accept(r, f)?;
        }
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for a `group` step.
///
/// Accumulates rows by group key, evaluates aggregate functions over each
/// group, and passes results downstream.
pub struct GroupRowSink {
    key_code: Code,
    /// The compiled aggregate expression, if any.
    aggregate_code: Option<Code>,
    /// Frame slot to write `rows_val` before evaluating the aggregate.
    /// None if the aggregate does not reference `elements`.
    elements_slot: Option<usize>,
    /// Frame slots to write the aggregate output fields into.
    /// For a record aggregate with N fields, this has N entries.
    agg_output_slots: Vec<usize>,
    /// True when the aggregate is a record type and its Val::List
    /// should be destructured into individual output slots.
    agg_is_record: bool,
    /// Frame slot indices of the scan bindings for row accumulation.
    scan_slots: Vec<usize>,
    /// Frame slots for the key fields. Each slot receives one element of the
    /// key value. For scalar keys (e.g. `group i`), one slot receives the
    /// value directly. For record/tuple keys, each slot receives the
    /// corresponding element from the tuple.
    key_slots: Vec<usize>,
    /// True when the key is a record or tuple (Val::List), so each element
    /// must be unpacked into its slot. False for scalar keys.
    key_is_record: bool,
    row_sink: Box<dyn RowSink>,

    /// We use IndexMap instead of HashMap because we need to iterate in order
    /// of insertion.
    map: IndexMap<Val, Vec<Val>>,
}

impl GroupRowSink {
    pub fn new(
        key_code: Code,
        aggregate_code: Option<Code>,
        elements_slot: Option<usize>,
        agg_output_slots: Vec<usize>,
        agg_is_record: bool,
        scan_slots: Vec<usize>,
        key_slots: Vec<usize>,
        key_is_record: bool,
        row_sink: Box<dyn RowSink>,
    ) -> Self {
        Self {
            key_code,
            aggregate_code,
            elements_slot,
            agg_output_slots,
            agg_is_record,
            scan_slots,
            key_slots,
            key_is_record,
            row_sink,
            map: IndexMap::new(),
        }
    }
}

impl RowSink for GroupRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "group(key {}", self.key_code)?;
        if let Some(aggregate_code) = &self.aggregate_code {
            write!(f, ", agg {}", aggregate_code)?;
        }
        write!(f, ", sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.map.clear();
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Evaluate the group key in the current row context.
        let key = self.key_code.eval_f0(r, f)?;

        // Extract the current row values from frame slots.
        let row_val = if self.scan_slots.len() == 1 {
            f.vals[self.scan_slots[0]].clone()
        } else {
            Val::List(
                self.scan_slots
                    .iter()
                    .map(|&s| f.vals[s].clone())
                    .collect::<Vec<_>>()
                    .into(),
            )
        };

        // Add to the appropriate group.
        self.map.entry(key).or_default().push(row_val);

        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        // Handle empty input with empty group key: emit one row.
        // This handles queries like
        // "from e in [] group {} compute count" → [0]
        if self.map.is_empty() && self.key_slots.is_empty() {
            self.map.insert(Val::List(Rc::new(vec![])), vec![]);
        }

        // What the aggregate's output slots hold before any group is
        // emitted. An aggregate named after the function it applies
        // -- `my_sum over e.id`, with `my_sum` bound by a `let`
        // around the query -- writes its result into the slot the
        // function was read from, so the slots are put back before
        // each group's aggregate is evaluated.
        let saved: Vec<Val> = self
            .agg_output_slots
            .iter()
            .map(|slot| f.vals[*slot].clone())
            .collect();

        // For each group, evaluate aggregates and emit.
        for (key, rows) in &self.map {
            for (slot, val) in self.agg_output_slots.iter().zip(&saved) {
                f.vals[*slot] = val.clone();
            }
            // 1. Bind group key fields to frame.
            if self.key_is_record {
                // Record/tuple key: unpack each element into its slot.
                let fields = key.expect_list();
                for (i, slot) in self.key_slots.iter().enumerate() {
                    f.vals[*slot] = fields[i].clone();
                }
            } else if let Some(&slot) = self.key_slots.first() {
                // Scalar key: store the value directly in the single slot.
                f.vals[slot] = key.clone();
            }
            // key_slots.is_empty(): empty key, nothing to write.

            // 2. Evaluate the aggregate expression (if present).
            if let Some(agg_code) = &self.aggregate_code {
                let rows_val = Val::List(Rc::new(rows.clone()));

                // Bind 'elements' to rows_val if the aggregate uses it.
                if let Some(slot) = self.elements_slot {
                    f.vals[slot] = rows_val.clone();
                }

                // Evaluate the aggregate expression with eval_f0.
                let agg_val = agg_code.eval_f0(r, f)?;

                // Destructure aggregate result into output slots.
                // - Record aggregate (Val::List): one field per slot.
                // - Scalar aggregate: goes directly to agg_output_slots[0].
                if self.agg_is_record {
                    // Record aggregate: destructure into output slots.
                    let fields = agg_val.expect_list();
                    for (i, slot) in self.agg_output_slots.iter().enumerate() {
                        f.vals[*slot] = fields[i].clone();
                    }
                } else if let Some(&slot) = self.agg_output_slots.first() {
                    // Scalar aggregate result.
                    f.vals[slot] = agg_val;
                }
            }

            // 3. Pass the complete row downstream. A downstream `take`
            // signals `EarlyReturn` once it has enough rows; that is a
            // request to stop feeding it, not an error, and it must not
            // escape -- the rows are emitted from here rather than from
            // `accept`, so nothing above would catch it.
            match self.row_sink.accept(r, f) {
                Ok(()) => {}
                Err(MorelError::EarlyReturn) => break,
                Err(e) => return Err(e),
            }
        }

        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for a standalone `compute` step.
///
/// Accumulates all rows, then evaluates the compute expression once and
/// returns the result as a scalar (not wrapped in a list).
pub struct ComputeRowSink {
    compute_code: Code,
    /// Frame slot to write accumulated rows before evaluating compute.
    /// None if the compute expression does not reference `elements`.
    elements_slot: Option<usize>,
    /// Frame slot indices of the scan bindings. Used to read the
    /// current row values for accumulation into `elements`.
    scan_slots: Vec<usize>,
    rows: Vec<Val>,
}

impl ComputeRowSink {
    pub fn new(
        compute_code: Code,
        elements_slot: Option<usize>,
        scan_slots: Vec<usize>,
    ) -> Self {
        Self {
            compute_code,
            elements_slot,
            scan_slots,
            rows: Vec::new(),
        }
    }
}

impl RowSink for ComputeRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "compute(code {})", self.compute_code)
    }

    fn start(
        &mut self,
        _r: &mut EvalEnv,
        _f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.rows.clear();
        Ok(())
    }

    fn accept(
        &mut self,
        _r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Accumulate rows only if `elements` is needed.
        if self.elements_slot.is_some() {
            let row_val = if self.scan_slots.len() == 1 {
                f.vals[self.scan_slots[0]].clone()
            } else {
                Val::List(
                    self.scan_slots
                        .iter()
                        .map(|&s| f.vals[s].clone())
                        .collect::<Vec<_>>()
                        .into(),
                )
            };
            self.rows.push(row_val);
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        // Bind 'elements' to the accumulated rows if needed.
        if let Some(slot) = self.elements_slot {
            f.vals[slot] = Val::List(Rc::new(self.rows.clone()));
        }

        // Evaluate the compute expression once and return the scalar result.
        self.compute_code.eval_f0(r, f)
    }
}

/// Implementation of RowSink for a non-terminal `yield` step.
///
/// When a `yield` step is followed by more steps (e.g., `yield expr
/// where ...`), this sink evaluates the yield expression, writes the
/// result into the "current" frame slot (slot 0 for closures with no
/// bound vars), and forwards the row to the downstream sink. Downstream
/// steps (such as `where current mod 2 = 1`) can then read the yielded
/// value via `current`.
pub struct YieldRowSink {
    yield_code: Code,
    /// If non-empty, the yielded record's fields are written to these frame
    /// slots (one slot per field, in the same order as the record's fields).
    /// If empty, the yielded value is written to `current_slot` instead.
    field_slots: Vec<usize>,
    current_slot: usize,
    /// Additional slot for the implicit label (e.g. `deptno` slot for
    /// `yield e.deptno`). If Some, the yielded value is also written here.
    label_slot: Option<usize>,
    row_sink: Box<dyn RowSink>,
}

impl YieldRowSink {
    /// Creates a scalar sink that also writes to a named label slot.
    pub fn new_scalar(
        yield_code: Code,
        current_slot: usize,
        label_slot: Option<usize>,
        row_sink: Box<dyn RowSink>,
    ) -> Self {
        Self {
            yield_code,
            field_slots: Vec::new(),
            current_slot,
            label_slot,
            row_sink,
        }
    }

    /// Creates a sink that unpacks a record's fields into separate frame slots.
    pub fn new_record(
        yield_code: Code,
        field_slots: Vec<usize>,
        row_sink: Box<dyn RowSink>,
    ) -> Self {
        Self {
            yield_code,
            field_slots,
            current_slot: 0,
            label_slot: None,
            row_sink,
        }
    }
}

impl RowSink for YieldRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "yield(codes [{}], sink ", self.yield_code)?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        let val = self.yield_code.eval_f0(r, f)?;
        // Save the frame slots we are about to overwrite, so that callers
        // higher in the pipeline (e.g. an enclosing join's scan loop) still
        // see the original values after we return.
        if self.field_slots.is_empty() {
            // Scalar (or whole-record) yield: write to current_slot
            // and optionally to the implicit label slot.
            let saved = f.vals[self.current_slot].clone();
            let saved_label = self.label_slot.map(|s| f.vals[s].clone());
            f.vals[self.current_slot] = val.clone();
            if let Some(s) = self.label_slot {
                f.vals[s] = val;
            }
            let result = self.row_sink.accept(r, f);
            f.vals[self.current_slot] = saved;
            if let Some((s, sv)) = self.label_slot.zip(saved_label) {
                f.vals[s] = sv;
            }
            result
        } else {
            // Record yield: unpack each field into its own frame slot.
            let saved: Vec<Val> = self
                .field_slots
                .iter()
                .map(|&s| f.vals[s].clone())
                .collect();
            for (field_idx, &slot) in self.field_slots.iter().enumerate() {
                f.vals[slot] = val.get_field(field_idx).unwrap().clone();
            }
            let result = self.row_sink.accept(r, f);
            for (&slot, sv) in self.field_slots.iter().zip(saved) {
                f.vals[slot] = sv;
            }
            result
        }
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for an `unorder` step.
///
/// `unorder` is a pass-through that changes the query result type from
/// `list` to `bag`, signaling that downstream processing no longer depends
/// on row order. At runtime there is nothing to do — rows pass straight
/// through to the downstream sink.
pub struct UnorderRowSink {
    row_sink: Box<dyn RowSink>,
}

impl UnorderRowSink {
    pub fn new(row_sink: Box<dyn RowSink>) -> Self {
        Self { row_sink }
    }
}

impl RowSink for UnorderRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "unorder(sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.row_sink.accept(r, f)
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Implementation of RowSink for an `ordinal` step.
///
/// Wraps a downstream sink and increments a frame slot (the ordinal counter)
/// before forwarding each row. The ordinal starts at 0 and increases by 1
/// for every row accepted.
pub struct OrdinalRowSink {
    ordinal_slot: usize,
    next_ordinal: i32,
    row_sink: Box<dyn RowSink>,
}

impl OrdinalRowSink {
    pub fn new(ordinal_slot: usize, row_sink: Box<dyn RowSink>) -> Self {
        Self {
            ordinal_slot,
            next_ordinal: 0_i32,
            row_sink,
        }
    }
}

impl RowSink for OrdinalRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "ordinal(sink ")?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.next_ordinal = 0;
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Write the current ordinal into the frame slot, then advance.
        f.vals[self.ordinal_slot] = Val::Int(self.next_ordinal);
        self.next_ordinal += 1;
        self.row_sink.accept(r, f)
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}

/// Combined sink for a `where` step whose filter expression uses the live
/// ordinal counter AND where `ordinal` is also a yielded field that must be
/// preserved in the output.
///
/// It writes the live counter into `ordinal_slot` for filter evaluation, then
/// restores the original field value before passing the row downstream.  When
/// `preserve_field` is false (ordinal is only a live counter, not a field) the
/// sink behaves like `OrdinalRowSink → WhereRowSink`.
pub struct OrdinalFilterRowSink {
    ordinal_slot: usize,
    filter_code: Code,
    row_sink: Box<dyn RowSink>,
    next_ordinal: i32,
    preserve_field: bool,
}

impl OrdinalFilterRowSink {
    pub fn new(
        ordinal_slot: usize,
        filter_code: Code,
        row_sink: Box<dyn RowSink>,
        preserve_field: bool,
    ) -> Self {
        Self {
            ordinal_slot,
            filter_code,
            row_sink,
            next_ordinal: 0,
            preserve_field,
        }
    }
}

impl RowSink for OrdinalFilterRowSink {
    fn fmt_plan(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "ordinalFilter(condition {}, sink ", self.filter_code)?;
        self.row_sink.fmt_plan(f)?;
        write!(f, ")")
    }

    fn start(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        self.next_ordinal = 0;
        self.row_sink.start(r, f)
    }

    fn accept(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<(), MorelError> {
        // Optionally save the original field value before overwriting it.
        let saved = if self.preserve_field {
            Some(f.vals[self.ordinal_slot].clone())
        } else {
            None
        };

        // Write the live counter into the ordinal slot.
        f.vals[self.ordinal_slot] = Val::Int(self.next_ordinal);
        self.next_ordinal += 1;

        // Evaluate the filter in the context of the live counter.
        let passes = self.filter_code.eval_f0(r, f)?.expect_bool();

        // Restore the original field value so downstream sees the yielded
        // ordinal value, not the ephemeral counter.
        if let Some(orig) = saved {
            f.vals[self.ordinal_slot] = orig;
        }

        if passes {
            self.row_sink.accept(r, f)?;
        }
        Ok(())
    }

    fn result(
        &mut self,
        r: &mut EvalEnv,
        f: &mut Frame,
    ) -> Result<Val, MorelError> {
        self.row_sink.result(r, f)
    }
}
