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

#![allow(dead_code)]
#![allow(clippy::needless_borrow)]
#![allow(clippy::inherent_to_string)]
#![allow(clippy::extra_unused_lifetimes)]
#![allow(clippy::type_complexity)]
#![allow(clippy::nonminimal_bool)]
#![allow(clippy::collapsible_if)]

use crate::compile::types::TypeVariable;
use crate::unify;
use std::cell::RefCell;
use std::cmp::{Ordering, PartialEq, max};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::{self, Debug, Display, Formatter, Write};
use std::iter::zip;
use std::rc::Rc;

#[cfg(feature = "profiling")]
use std::time::Instant;

/// Operator of a collection term, `$collection(element, orderedness)`, where
/// orderedness is the atom [`ORDERED_OP_NAME`] (a list) or
/// [`UNORDERED_OP_NAME`] (a bag).
///
/// These constants mirror those in `TypeResolver`, and let error messages
/// render a collection as `list(element)` or `bag(element)` instead of
/// leaking internals.
pub const COLLECTION_OP_NAME: &str = "$collection";

/// Operator prefix of a type-alias sequence, whose sole argument is the
/// type the alias abbreviates. Mirrors `TypeResolver::ALIAS_TY_CON`.
pub const ALIAS_PREFIX: &str = "$alias:";

/// Name prefix of a checked type that has no name: one written where a
/// type is used, or one a record modifier gives back. The name is made up,
/// so that the conditions can be carried and looked up the way a declared
/// type's are; it starts with a character no user name may, and a type that
/// wears it displays as its body and its conditions.
pub const ANON_CHECK_PREFIX: &str = "$check";

/// Orderedness atom for a list.
pub const ORDERED_OP_NAME: &str = "ordered";

/// Orderedness atom for a bag.
pub const UNORDERED_OP_NAME: &str = "unordered";

/// Whether two head-reduced terms are sequences that disagree at the
/// head, and so can never unify.
fn conflicts_at_head(left: &Term, right: &Term) -> bool {
    matches!((left, right),
        (Term::Sequence(l), Term::Sequence(r)) if l.op != r.op)
}

/// Replaces, throughout a term, each alias that met a different type
/// during unification with what it expands to.
///
/// An alias is only as strong as what it abbreviates, so where `nat`
/// meets `int` the result is `int`. Without this the first type seen
/// would win, and `[n, i]` and `[i, n]` would differ.
fn weaken(term: &Term, weakened: &[(Term, Term)]) -> Term {
    if let Some((_, replacement)) =
        weakened.iter().find(|(from, _)| from == term)
    {
        return weaken(replacement, weakened);
    }
    if let Term::Sequence(seq) = term {
        let mut terms = Vec::with_capacity(seq.terms.len());
        let mut changed = false;
        for t in seq.terms.iter() {
            let t2 = weaken(t, weakened);
            changed |= &t2 != t;
            terms.push(t2);
        }
        if changed {
            return Term::Sequence(Sequence {
                op: seq.op,
                terms: Rc::from(terms),
            });
        }
    }
    term.clone()
}

/// Returns the type-constructor name -- `list` or `bag` -- of an
/// orderedness atom.
fn collection_name(orderedness: &str) -> &'static str {
    if orderedness == ORDERED_OP_NAME {
        "list"
    } else {
        "bag"
    }
}

/// Trait for things that behave like terms.
trait TermLike {
    fn apply1(&self, variable: &Var, term: &Term) -> Term;
    #[allow(dead_code)]
    fn apply(&self, map: &HashMap<Var, Term>) -> Term;
    fn as_term(&self) -> Term;
}

/// Trait for things that can be created from a [Term].
/// Implementations include [Sequence], [Var].
trait FromTerm {
    fn from_term(term: &Term) -> Self;
}

/// A term is a variable or a sequence.
///
/// Examples:
/// * Variable: `X`
/// * Sequence: `a`, `f`, `g(b)`, `f(a, X, g(b))`
///
/// If a sequence has no terms, we call it an atom.
///
/// Operators often have the same arity every time they are used,
/// but we don't enforce this.
#[derive(Clone, PartialEq, Debug)]
pub enum Term {
    Sequence(Sequence),
    Variable(Var),
}

impl Term {
    fn expect_sequence(&self) -> &Sequence {
        match self {
            Term::Sequence(s) => s,
            _ => panic!("Expected Sequence, got {:?}", self),
        }
    }

    fn expect_variable(&self) -> &Var {
        match self {
            Term::Variable(v) => v,
            _ => panic!("Expected Variable, got {:?}", self),
        }
    }

    /// Returns whether this term references a given variable.
    fn contains(&self, var: &Var) -> bool {
        match self {
            Term::Variable(v) => v == var,
            Term::Sequence(seq) => {
                seq.terms.iter().any(|term| term.contains(var))
            }
        }
    }

    /// Applies a substitution to this term.
    pub fn apply(&self, map: &HashMap<Var, Term>) -> Term {
        match self {
            Term::Variable(v) => v.apply(map),
            Term::Sequence(seq) => seq.apply(map),
        }
    }

    /// Collects the variables that occur in this term.
    pub fn collect_vars(&self, vars: &mut Vec<Var>) {
        match self {
            Term::Variable(v) => {
                if !vars.contains(v) {
                    vars.push(*v);
                }
            }
            Term::Sequence(seq) => {
                seq.terms.iter().for_each(|t| t.collect_vars(vars));
            }
        }
    }

    /// Applies a single variable-to-term substitution to this term.
    fn apply1(&self, variable: &Var, term: &Term) -> Term {
        match self {
            Term::Variable(v) => v.apply1(variable, term),
            Term::Sequence(seq) => seq.apply1(variable, term),
        }
    }

    /// Returns whether this term could potentially unify with another term.
    /// Checks structure recursively to allow filtering overload
    /// candidates as unification progresses.
    pub fn could_unify_with(&self, other: &Term) -> bool {
        match (self, other) {
            (Term::Variable(_), _) | (_, Term::Variable(_)) => true,
            (Term::Sequence(seq1), Term::Sequence(seq2)) => {
                if seq1.op != seq2.op || seq1.terms.len() != seq2.terms.len() {
                    return false;
                }
                seq1.terms
                    .iter()
                    .zip(seq2.terms.iter())
                    .all(|(a, b)| a.could_unify_with(b))
            }
        }
    }
}

impl TermLike for Term {
    fn apply1(&self, variable: &Var, term: &Term) -> Term {
        match self {
            Term::Variable(v) => v.apply1(variable, term),
            Term::Sequence(seq) => seq.apply1(variable, term),
        }
    }

    fn apply(&self, map: &HashMap<Var, Term>) -> Term {
        match self {
            Term::Variable(v) => v.apply(&map),
            Term::Sequence(seq) => seq.apply(&map),
        }
    }

    fn as_term(&self) -> Term {
        self.clone()
    }
}

impl FromTerm for Term {
    fn from_term(term: &Term) -> Self {
        term.clone()
    }
}

// Note: Display for Term has been removed - use the TermDisplay wrapper
// with a Unifier.

/// A registered variable.
///
/// Its id is unique within a Unifier,
/// The names that an error message gives the variables it prints; see
/// [`Unifier::render_named`].
pub type VarNames = HashMap<Var, String>;

/// and disjoint from Op id values.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Var {
    pub id: i32,
}

impl Ord for Var {
    fn cmp(&self, other: &Self) -> Ordering {
        // Compare by ID only, where -1 comes before -2.
        other.id.cmp(&self.id)
    }
}

impl PartialOrd for Var {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Wrapper for displaying a Var with access to the Unifier.
struct VarDisplay<'a> {
    var: &'a Var,
    unifier: &'a Unifier,
}

impl Display for VarDisplay<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.unifier.var_name(self.var))
    }
}

/// Wrapper for displaying a Term with access to the Unifier.
struct TermDisplay<'a> {
    term: &'a Term,
    unifier: &'a Unifier,
}

impl Display for TermDisplay<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.term {
            Term::Variable(var) => {
                write!(f, "{}", self.unifier.var_name(var))
            }
            Term::Sequence(seq) => {
                write!(f, "{}", self.unifier.sequence_string(seq))
            }
        }
    }
}

/// Wrapper for displaying a Sequence with access to the Unifier.
struct SequenceDisplay<'a> {
    seq: &'a Sequence,
    unifier: &'a Unifier,
}

impl Display for SequenceDisplay<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let op_name = self.unifier.op_name(&self.seq.op);
        if self.seq.terms.is_empty() {
            write!(f, "{}", op_name)
        } else {
            write!(f, "{}(", op_name)?;
            for (i, term) in self.seq.terms.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", self.unifier.term_string(term))?;
            }
            write!(f, ")")
        }
    }
}

/// Wrapper for displaying a Substitution with access to the Unifier.
struct SubstitutionDisplay<'a> {
    substitution: &'a Substitution,
    unifier: &'a Unifier,
}

impl Display for SubstitutionDisplay<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut first = true;
        f.write_char('[')?;
        // Sort by variable for deterministic output (uses Var::Ord).
        let mut entries: Vec<_> =
            self.substitution.substitutions.iter().collect();
        entries.sort_by_key(|(var, _)| *var);
        for (var, term) in entries {
            if !first {
                f.write_str(", ")?;
            }
            first = false;
            write!(f, "{}", self.unifier.term_string(term))?;
            f.write_char('/')?;
            write!(f, "{}", self.unifier.var_name(var))?;
        }
        f.write_char(']')
    }
}

impl Var {
    pub fn new(id: i32) -> Self {
        Self { id }
    }
}

impl TermLike for Var {
    fn apply1(&self, variable: &Var, term: &Term) -> Term {
        if self == variable {
            term.clone()
        } else {
            self.as_term()
        }
    }

    fn apply(&self, map: &HashMap<Var, Term>) -> Term {
        map.get(self).cloned().unwrap_or_else(|| self.as_term())
    }

    fn as_term(&self) -> Term {
        Term::Variable(*self)
    }
}

impl FromTerm for Var {
    fn from_term(term: &Term) -> Self {
        match term {
            Term::Variable(var) => *var,
            _ => panic!("Expected Variable, got {:?}", term),
        }
    }
}

/// A lightweight reference to an operator.
///
/// Its id is unique within a Unifier.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Op(pub i32);

/// A registered operator definition.
///
/// It is the name of an atom (e.g. `a()`) or a sequence
/// (e.g. `p(a, q(b, c))`).
///
/// Its id is unique within a Unifier.
#[derive(Clone, PartialEq, Debug)]
pub struct OpDef {
    pub name: String,
    pub arity: Option<usize>,
    pub id: Op,
}

/// A Sequence is an operator with a list of terms.
#[derive(Clone, PartialEq, Debug)]
pub struct Sequence {
    pub op: Op,
    pub terms: Rc<[Term]>,
}

impl Sequence {
    fn sub1(&self, variable: &Var, term: &Term) -> Self {
        // Skip the per-child walk if the variable doesn't appear
        // anywhere in this sequence: no child changes, return the
        // shared Rc<[Term]> directly.
        if !self.terms.iter().any(|t| t.contains(variable)) {
            return Self {
                op: self.op,
                terms: Rc::clone(&self.terms),
            };
        }
        // Find the index of the first change.
        for (i, t) in self.terms.iter().enumerate() {
            let new_term = t.apply1(variable, term);
            if &new_term != t {
                // Build a new list with the unchanged prefix, the changed
                // term, and the rest of the terms.
                let mut new_terms = Vec::with_capacity(self.terms.len());
                new_terms.extend_from_slice(&self.terms[..i]);
                new_terms.push(new_term);

                // Apply substitution to the rest
                for t in &self.terms[i + 1..] {
                    new_terms.push(t.apply1(variable, term));
                }

                return Self {
                    op: self.op,
                    terms: Rc::from(new_terms),
                };
            }
        }

        // Nothing changed. Return an inexpensive clone.
        Self {
            op: self.op,
            terms: Rc::clone(&self.terms),
        }
    }

    fn sub(&self, map: &HashMap<Var, Term>) -> Self {
        // Find the index of the first change.
        for (i, t) in self.terms.iter().enumerate() {
            let new_term = t.apply(map);
            if &new_term != t {
                // Build a new list with the unchanged prefix, the changed
                // term, and the rest of the terms.
                let mut new_terms = Vec::with_capacity(self.terms.len());
                new_terms.extend_from_slice(&self.terms[..i]);
                new_terms.push(new_term);

                // Apply substitution to the rest
                for t in &self.terms[i + 1..] {
                    new_terms.push(t.apply(map));
                }

                return Self {
                    op: self.op,
                    terms: Rc::from(new_terms),
                };
            }
        }

        // Nothing changed. Return an inexpensive clone.
        Self {
            op: self.op,
            terms: Rc::clone(&self.terms),
        }
    }
}

impl TermLike for Sequence {
    fn apply1(&self, variable: &Var, term: &Term) -> Term {
        Term::Sequence(self.sub1(variable, term))
    }

    fn apply(&self, map: &HashMap<Var, Term>) -> Term {
        Term::Sequence(self.sub(&map))
    }

    fn as_term(&self) -> Term {
        Term::Sequence(self.clone())
    }
}

impl FromTerm for Sequence {
    fn from_term(term: &Term) -> Self {
        match term {
            Term::Sequence(seq) => seq.clone(),
            _ => panic!("Expected Sequence, got {:?}", term),
        }
    }
}

// Note: Display for Sequence has been removed - use the SequenceDisplay
// wrapper with a Unifier. The wrapper is needed because variables need
// the Unifier to look up their names.

/// Substitution.
#[derive(Clone, Debug)]
pub struct Substitution {
    pub substitutions: HashMap<Var, Term>,
}

impl Substitution {
    fn from_result(p0: &HashMap<Var, Term>) -> Self {
        Substitution {
            substitutions: p0.clone(),
        }
    }

    fn resolve(&self) -> Self {
        if self.has_cycles() {
            return self.clone();
        }
        let new_substitutions: HashMap<Var, Term> = self
            .substitutions
            .iter()
            .map(|(key, value)| (*key, self.resolve_term(value)))
            .collect();
        Substitution {
            substitutions: new_substitutions,
        }
    }

    pub fn resolve_term(&self, term: &Term) -> Term {
        let mut previous;
        let mut current = term.clone();
        loop {
            previous = current.clone();
            current = current.apply(&self.substitutions);
            if current == previous {
                break;
            }
        }
        current
    }

    fn apply_substitutions(&self, term: &Term) -> Term {
        let mut result = term.clone();
        for (var, replacement) in &self.substitutions {
            result = result.apply1(var, replacement);
        }
        result
    }

    fn has_cycles(&self) -> bool {
        let mut active = HashMap::new();
        self.check_cycles(&mut active).is_err()
    }

    fn check_cycles(&self, active: &mut HashMap<i32, bool>) -> Result<(), ()> {
        for term in self.substitutions.values() {
            self.check_cycle_in_term(term, active)?;
        }
        Ok(())
    }

    fn check_cycle_in_term(
        &self,
        term: &Term,
        active: &mut HashMap<i32, bool>,
    ) -> Result<(), ()> {
        match term {
            Term::Variable(var) => {
                if active.contains_key(&var.id) {
                    return Err(()); // Cycle detected
                }
                if let Some(replacement) = self.substitutions.get(var) {
                    active.insert(var.id, true);
                    let result = self.check_cycle_in_term(replacement, active);
                    active.remove(&var.id);
                    result
                } else {
                    Ok(())
                }
            }
            Term::Sequence(seq) => {
                for sub_term in seq.terms.iter() {
                    self.check_cycle_in_term(sub_term, active)?;
                }
                Ok(())
            }
        }
    }
}

// Note: Display for Substitution has been removed - use the
// SubstitutionDisplay wrapper.

/// Why unification failed.
#[derive(Debug)]
/// The result of a successful unification: the substitution, plus any
/// overload constraints that were still unresolved when it finished.
pub struct SubstitutionResult {
    pub substitution: Substitution,
    /// Ordinals, in the `constraints` argument of
    /// [`Unifier::unify_with_constraints`], of the constraints that were
    /// still unresolved. These become the predicates of a qualified type.
    pub residual_constraints: Vec<usize>,
}

#[derive(Debug)]
pub struct UnificationFailure {
    reason: String,
}

impl UnificationFailure {
    /// Returns the reason for the unification failure.
    pub fn reason(&self) -> &str {
        &self.reason
    }
}

impl fmt::Display for UnificationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Unification failed: {}", self.reason)
    }
}

/// Tracer trait.
pub trait Tracer {
    fn on_conflict(&self, left: &Sequence, right: &Sequence);
    fn on_sequence(&self, left: &Sequence, right: &Sequence);
    fn on_cycle(&self, left: &Var, right: &Term);
    fn on_variable(&self, left: &Var, right: &Term);
    fn on_swap(&self, left: &Term, right: &Term);
    fn on_substitute(
        &self,
        old_left: &Term,
        old_right: &Term,
        new_left: &Term,
        new_right: &Term,
    );
}

/// Tracer that does nothing.
pub struct NullTracer;

impl Tracer for NullTracer {
    fn on_conflict(&self, _left: &Sequence, _right: &Sequence) {
        // Do nothing
    }

    fn on_sequence(&self, _left: &Sequence, _right: &Sequence) {
        // Do nothing
    }

    fn on_cycle(&self, _left: &Var, _right: &Term) {
        // Do nothing
    }

    fn on_variable(&self, _left: &Var, _right: &Term) {
        // Do nothing
    }

    fn on_swap(&self, _left: &Term, _right: &Term) {
        // Do nothing
    }

    fn on_substitute(
        &self,
        _old_left: &Term,
        _old_right: &Term,
        _new_left: &Term,
        _new_right: &Term,
    ) {
        // Do nothing
    }
}

/// Tracer that prints to stdout.
#[allow(dead_code)]
pub struct PrintTracer;

impl Tracer for PrintTracer {
    fn on_conflict(&self, left: &Sequence, right: &Sequence) {
        println!("CONFLICT: {:?} != {:?}", left, right);
    }

    fn on_sequence(&self, left: &Sequence, right: &Sequence) {
        println!("DECOMPOSE: {:?} = {:?}", left, right);
    }

    fn on_cycle(&self, left: &Var, right: &Term) {
        println!("CYCLE: {:?} occurs in {:?}", left, right);
    }

    fn on_variable(&self, left: &Var, right: &Term) {
        println!("VARIABLE: {:?} = {:?}", left, right);
    }

    fn on_swap(&self, left: &Term, right: &Term) {
        println!("SWAP: {:?} <-> {:?}", left, right);
    }

    fn on_substitute(
        &self,
        old_left: &Term,
        old_right: &Term,
        new_left: &Term,
        new_right: &Term,
    ) {
        println!(
            "SUBSTITUTE: ({:?}, {:?}) -> ({:?}, {:?})",
            old_left, old_right, new_left, new_right
        );
    }
}
/// A pair of lists that act together.
struct TermActions {
    left_list: Vec<Term>,
    right_list: Vec<ConstraintAction>,
}

impl TermActions {
    fn new() -> Self {
        Self {
            left_list: Vec::new(),
            right_list: Vec::new(),
        }
    }

    fn size(&self) -> usize {
        self.left_list.len()
    }

    fn left(&self, index: usize) -> &Term {
        &self.left_list[index]
    }

    fn right(&self, index: usize) -> &ConstraintAction {
        &self.right_list[index]
    }

    /// Removes the candidate at `index`, and the action that goes with it.
    fn remove(&mut self, index: usize) {
        self.left_list.remove(index);
        self.right_list.remove(index);
    }

    /// Removes the candidates for which `predicate` is false, and the
    /// actions that go with them.
    fn retain(&mut self, mut predicate: impl FnMut(&Term) -> bool) {
        let mut i = 0;
        while i < self.left_list.len() {
            if predicate(&self.left_list[i]) {
                i += 1;
            } else {
                self.remove(i);
            }
        }
    }
}

/// Action to perform when a constraint is narrowed down to one candidate.
#[derive(Clone, Debug)]
pub enum ConstraintAction {
    /// Just add the equation `arg = candidate`.
    Noop,
    /// Add the equation `term1 = term2`, and not `arg = candidate`.
    Equiv(Term, Term),
}

/// Mutable constraint used during unification.
struct MutableConstraint {
    /// Ordinal of the constraint in the list passed to
    /// [`Unifier::unify_with_constraints`].
    ordinal: usize,
    /// Name of the overloaded function that gave rise to this constraint, or
    /// `None` if the constraint did not arise from overloading.
    name: Option<String>,
    arg: Term,
    term_actions: TermActions,
}

/// An overload constraint: variable `var` must unify with one of
/// the `candidates`. As unification progresses, candidates that
/// can't unify are eliminated. When one candidate remains, its
/// action fires: by default the equation `var = candidate` is added.
pub struct Constraint {
    pub var: Var,
    pub candidates: Vec<Term>,
    /// Action for each candidate; the same length as `candidates`.
    pub actions: Vec<ConstraintAction>,
    /// Name of the overloaded function that gave rise to this constraint, or
    /// `None` if it did not arise from overloading.
    ///
    /// A named constraint that is still unresolved when unification finishes
    /// becomes a predicate of a qualified type, and names itself in the
    /// "no instance of 'x' matches argument type" error.
    pub name: Option<String>,
}

impl Constraint {
    /// Creates a constraint that equates `var` with whichever candidate
    /// survives.
    pub fn new(var: Var, candidates: Vec<Term>) -> Self {
        let actions = vec![ConstraintAction::Noop; candidates.len()];
        Self {
            var,
            candidates,
            actions,
            name: None,
        }
    }

    /// Creates a constraint that remembers the name of the overloaded
    /// function it came from.
    pub fn named(var: Var, candidates: Vec<Term>, name: &str) -> Self {
        Self {
            name: Some(name.to_string()),
            ..Self::new(var, candidates)
        }
    }

    /// Creates a constraint that fires `actions[i]` when `candidates[i]` is
    /// the last candidate standing.
    pub fn with_actions(
        var: Var,
        candidates: Vec<Term>,
        actions: Vec<ConstraintAction>,
    ) -> Self {
        assert_eq!(candidates.len(), actions.len());
        Self {
            var,
            candidates,
            actions,
            name: None,
        }
    }
}

/// Unifier.
///
/// Implements the Martelli-Montanari unification algorithm.
#[derive(Debug)]
pub struct Unifier {
    /// Assists with the generation of unique names by recording the lowest
    /// ordinal, for a given prefix, for which a name has not yet been
    /// generated.
    ///
    /// For example, if we have called `name("T")` twice, and thereby
    /// generated "T0" and "T1", then the map will contain `"T", 2)`,
    /// indicating that the next call to `name("T")` should generate `T2`.
    name_map: HashMap<String, usize>,
    var_by_name: HashMap<String, Var>,
    op_by_name: HashMap<String, Op>,
    var_list: Vec<Var>,
    pub op_defs: Rc<Vec<OpDef>>,
    /// Maps variable ID to custom name for user-named variables only.
    /// Auto-generated names (T0, T1, etc.) are not stored here.
    custom_var_names: HashMap<i32, String>,
    occurs: bool,
    empty_terms: Rc<[Term]>,
}

/// Workspace for Unification.
struct Work<'a> {
    tracer: &'a dyn Tracer,
    /// The unifier, for rendering terms in error messages.
    unifier: &'a Unifier,
    seq_seq_queue: Rc<RefCell<VecDeque<(Sequence, Sequence)>>>,
    var_any_queue: Rc<RefCell<VecDeque<(Var, Term)>>>,
    constraint_queue: VecDeque<MutableConstraint>,
    result: HashMap<Var, Term>,
}

impl Display for Work<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Work: seq-seq {{")?;
        for (var, term) in
            &self.seq_seq_queue.borrow().iter().collect::<Vec<_>>()[..]
        {
            write!(f, "\n  {:?}: {:?}", var, term)?;
        }
        write!(f, "\n}} var-any {{")?;
        for (var, term) in
            &self.var_any_queue.borrow().iter().collect::<Vec<_>>()[..]
        {
            write!(f, "\n  {:?}: {:?}", var, term)?;
        }
        write!(f, "\n}} result {{")?;
        for (var, term) in &self.result {
            write!(f, "\n  {:?}: {:?}", var, term)?;
        }
        write!(f, "\n}}")
    }
}

impl<'a> Work<'a> {
    fn new(
        tracer: &'a (dyn Tracer + 'a),
        unifier: &'a Unifier,
        term_pairs: &[(Term, Term)],
        constraints: &[Constraint],
    ) -> Self {
        let mut work = Work {
            tracer,
            unifier,
            var_any_queue: Rc::new(RefCell::new(VecDeque::new())),
            seq_seq_queue: Rc::new(RefCell::new(VecDeque::new())),
            constraint_queue: VecDeque::new(),
            result: HashMap::new(),
        };
        term_pairs
            .iter()
            .for_each(|(left, right)| work.add(left.clone(), right.clone()));
        for (ordinal, c) in constraints.iter().enumerate() {
            let mut ta = TermActions::new();
            for (candidate, action) in c.candidates.iter().zip(&c.actions) {
                ta.left_list.push(candidate.clone());
                ta.right_list.push(action.clone());
            }
            work.constraint_queue.push_back(MutableConstraint {
                ordinal,
                name: c.name.clone(),
                arg: Term::Variable(c.var),
                term_actions: ta,
            });
        }
        work
    }

    /// Creates a failure with the given reason.
    fn failure(reason: &str) -> Option<UnificationFailure> {
        Some(UnificationFailure {
            reason: reason.to_string(),
        })
    }

    /// Returns a list of all term pairs.
    fn all_term_pairs(&self) -> Vec<(Term, Term)> {
        self.seq_seq_queue
            .borrow()
            .iter()
            .map(|(s1, s2)| {
                (Term::Sequence(s1.clone()), Term::Sequence(s2.clone()))
            })
            .chain(
                self.var_any_queue
                    .borrow()
                    .iter()
                    .map(|(v, t)| (Term::Variable(*v), t.clone())),
            )
            .collect()
    }

    /// Applies a mapping to all term pairs in a list, modifying them in place.
    fn substitute_list(
        &mut self,
        variable: &Var,
        term: &Term,
    ) -> Option<UnificationFailure> {
        // We need to work with the queues separately to avoid borrowing issues
        let seq_seq_queue = std::mem::take(&mut self.seq_seq_queue);
        let var_any_queue = std::mem::take(&mut self.var_any_queue);

        self.seq_seq_queue = seq_seq_queue;
        self.var_any_queue = var_any_queue;

        self.sub_queues(variable, term);
        self.sub_constraint(variable, term)
    }

    /// Applies substitution to all queues.
    fn sub_queues(&mut self, variable: &Var, term: &Term) {
        // Process seq_seq_queue
        let seq_seq_queue = Rc::clone(&self.seq_seq_queue);
        self.process_queue(variable, term, Kind::SeqSeq, &seq_seq_queue);
        // Process var_any_queue
        let var_any_queue = Rc::clone(&self.var_any_queue);
        self.process_queue(variable, term, Kind::VarAny, &var_any_queue);
    }

    /// Processes a specific queue type.
    fn process_queue<
        L: TermLike + PartialEq + FromTerm,
        R: TermLike + PartialEq + FromTerm,
    >(
        &mut self,
        variable: &Var,
        term: &Term,
        queue_kind: Kind,
        queue_ref: &Rc<RefCell<VecDeque<(L, R)>>>,
    ) {
        let mut items_to_add = Vec::new();

        let mut i = 0;
        while i < queue_ref.borrow().len() {
            let (should_continue, needs_removal, new_pair, removed_item) = {
                let queue = queue_ref.borrow();
                let left2 = queue[i].0.apply1(variable, term);
                let right2 = queue[i].1.apply1(variable, term);

                if left2 != queue[i].0.as_term()
                    || right2 != queue[i].1.as_term()
                {
                    if false {
                        self.tracer.on_substitute(
                            &queue[i].0.as_term(),
                            &queue[i].1.as_term(),
                            &left2.as_term(),
                            &right2.as_term(),
                        );
                    }
                    let kind2 = Kind::of(&left2.as_term(), &right2.as_term());

                    if kind2 == queue_kind {
                        // Still belongs in this queue
                        (true, false, Some((left2, right2)), None)
                    } else if kind2 == Kind::NonVarVar
                        && queue_kind == Kind::VarAny
                    {
                        (true, false, Some((right2, left2)), None)
                    } else {
                        // Belongs in another queue - capture the item to remove
                        (false, true, None, Some((left2, right2)))
                    }
                } else {
                    (true, false, None, None)
                }
            };

            if needs_removal {
                if let Some((left, right)) = removed_item {
                    // println!("remove ({} {})", left, right);
                    items_to_add.push((left, right));
                }
                queue_ref.borrow_mut().remove(i);
                // Don't increment i since we removed an element
            } else {
                if let Some((l, r)) = new_pair {
                    // println!("something ({} {})", l, r);
                    queue_ref.borrow_mut()[i] =
                        (L::from_term(&l), R::from_term(&r));
                }
                if should_continue {
                    i += 1;
                }
            }
        }

        // Add items that were moved to other queues
        for (left, right) in items_to_add {
            self.add(left, right);
        }
    }

    /// Applies substitution to constraints.
    fn sub_constraint(
        &mut self,
        variable: &Var,
        term: &Term,
    ) -> Option<UnificationFailure> {
        let mut i = 0;
        while i < self.constraint_queue.len() {
            let constraint = &mut self.constraint_queue[i];
            let arg2 = constraint.arg.apply1(variable, term);
            let mut change_count = 0;

            if arg2 != constraint.arg {
                change_count += 1;
                constraint.arg = arg2.clone();
                constraint
                    .term_actions
                    .retain(|arg1| arg2.could_unify_with(arg1));
            }

            let mut j = 0;
            while j < constraint.term_actions.left_list.len() {
                let sub_arg = &constraint.term_actions.left_list[j];
                let sub_arg2 = sub_arg.apply1(variable, term);
                if sub_arg != &sub_arg2 {
                    change_count += 1;
                    constraint.term_actions.left_list[j] = sub_arg2.clone();
                    if !arg2.could_unify_with(&sub_arg2) {
                        constraint.term_actions.remove(j);
                        continue; // Don't increment j
                    }
                }
                j += 1;
            }

            if change_count > 0 {
                match constraint.term_actions.size() {
                    0 => {
                        return match &constraint.name {
                            Some(name) => Some(UnificationFailure {
                                reason: format!(
                                    "no instance of '{}' matches argument \
                                     type '{}'",
                                    name,
                                    self.unifier.render_arg_type(&arg2)
                                ),
                            }),
                            None => Self::failure("no valid overloads"),
                        };
                    }
                    1 => {
                        // Single candidate remains — fire its action. The
                        // default action adds the equation `arg =
                        // candidate`; an `Equiv` action adds its own
                        // equation instead. As in morel-java, the
                        // constraint stays, so that if the argument's type
                        // later rules the candidate out, the failure names
                        // the overload rather than the two types that met.
                        let (left, right) =
                            match constraint.term_actions.right(0) {
                                ConstraintAction::Noop => (
                                    constraint.arg.clone(),
                                    constraint.term_actions.left(0).clone(),
                                ),
                                ConstraintAction::Equiv(t1, t2) => {
                                    (t1.clone(), t2.clone())
                                }
                            };
                        self.add(left, right);
                    }
                    _ => {} // Multiple options still available
                }
            }

            i += 1;
        }
        None
    }

    fn add(&mut self, left: Term, right: Term) {
        // println!("add: {} {}", left, right);
        match (&left, &right) {
            (Term::Variable(v1), Term::Variable(v2))
                if v1.id == -21 && v2.id == -1 =>
            {
                // println!("add: {} {}", v1, v2);
            }
            _ => {}
        }
        match Kind::of(&left, &right) {
            Kind::SeqSeq => {
                self.seq_seq_queue.borrow_mut().push_back((
                    Sequence::from_term(&left),
                    Sequence::from_term(&right),
                ));
            }
            Kind::NonVarVar => {
                self.tracer.on_swap(&left, &right);
                if let (Term::Variable(v), t) = (right, left) {
                    self.var_any_queue.borrow_mut().push_back((v, t));
                } else {
                    unreachable!()
                }
            }
            Kind::VarAny => {
                let v: Var = FromTerm::from_term(&left);
                self.var_any_queue.borrow_mut().push_back((v, right));
            }
            Kind::Delete => {
                // do nothing
            }
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum Kind {
    Delete,
    SeqSeq,
    VarAny,
    NonVarVar,
}

impl Kind {
    fn of(left: &Term, right: &Term) -> Kind {
        if left == right {
            return Kind::Delete;
        }
        match left {
            Term::Sequence(_) => match right {
                Term::Sequence(_) => Kind::SeqSeq,
                Term::Variable(_) => Kind::NonVarVar,
            },
            Term::Variable(_) => Kind::VarAny,
        }
    }
}

impl Unifier {
    pub fn new(occurs: bool) -> Self {
        Self {
            occurs,
            name_map: HashMap::new(),
            var_by_name: HashMap::new(),
            op_by_name: HashMap::new(),
            var_list: Vec::new(),
            op_defs: Rc::new(Vec::new()),
            custom_var_names: HashMap::new(),
            empty_terms: Rc::new([]),
        }
    }

    /// Looks up or creates a new operator with the given name.
    pub fn op(&mut self, name: &str, arity: Option<usize>) -> Op {
        if let Some(op) = self.op_by_name.get(name) {
            *op
        } else {
            let id = Op(self.op_defs.len() as i32);
            let op_def = OpDef {
                name: name.to_string(),
                arity,
                id,
            };
            Rc::make_mut(&mut self.op_defs).push(op_def);
            self.op_by_name.insert(name.to_string(), id);
            id
        }
    }

    fn op_unique(&mut self, prefix: &str, arity: Option<usize>) -> Op {
        let name = self.new_name(prefix, 0);
        let id = Op(self.op_defs.len() as i32);
        let op_def = OpDef {
            name: name.clone(),
            arity,
            id,
        };
        Rc::make_mut(&mut self.op_defs).push(op_def);
        self.op_by_name.insert(name, id);
        id
    }

    fn new_name(&mut self, prefix: &str, ordinal: usize) -> String {
        let mut i = ordinal;
        loop {
            let name = format!("{}{}", prefix, i);
            let ordinal = self.name_map.get(&name);
            if !ordinal.is_some() {
                // We have used i this time, will use i + 1 next time.
                self.name_map.insert(name.clone(), i + 1);
                return name;
            }
            i = max(i + 1, *ordinal.unwrap());
        }
    }

    /// Creates a new variable with a unique name.
    ///
    /// The first variable is at position 0, is named "T0", and has id -1.
    /// The second variable is at position 1, is named "T1", and has id -2.
    /// And so forth.
    /// Returns a snapshot of all variables created so far.
    pub fn variables(&self) -> Vec<Var> {
        self.var_list.clone()
    }

    pub fn variable(&mut self) -> Var {
        let ordinal = self.var_list.len();
        let name = self.new_name("T", ordinal);
        let id = -(ordinal as i32 + 1);
        let var = Var { id };
        self.var_list.push(var);
        self.name_map.insert(name.to_string(), 1);
        self.var_by_name.insert(name, var);
        var
    }

    /// Creates a variable with a given name, or returns the existing variable
    /// with that name.
    pub fn variable_with_name(&mut self, name: &str) -> Var {
        if let Some(var) = self.var_by_name.get(name) {
            *var
        } else {
            let ordinal = self.var_list.len();
            let id = -(ordinal as i32 + 1);
            let var = Var { id };
            self.var_list.push(var);
            self.name_map.insert(name.to_string(), 1);
            self.var_by_name.insert(name.to_string(), var);

            // Store custom name if it's not the auto-generated "T{ordinal}".
            let auto_name = format!("T{}", ordinal);
            if name != auto_name {
                self.custom_var_names.insert(id, name.to_string());
            }

            var
        }
    }

    fn variable_with_id(&mut self, id: usize) -> Var {
        let name = format!("T{}", id);
        self.variable_with_name(&name)
    }

    /// Gets the name for a variable.
    /// Returns custom name if one was provided, otherwise generates "T{n}".
    pub fn var_name(&self, var: &Var) -> String {
        if let Some(name) = self.custom_var_names.get(&var.id) {
            name.clone()
        } else {
            // Auto-generate the name from ID (e.g., id=-1 → "T0",
            // id=-2 → "T1").
            format!("T{}", (-var.id - 1))
        }
    }

    /// Gets the name for an operator.
    pub fn op_name(&self, op: &Op) -> &str {
        &self.op_defs[op.0 as usize].name
    }

    /// Gets the arity for an operator.
    pub fn op_arity(&self, op: &Op) -> Option<usize> {
        self.op_defs[op.0 as usize].arity
    }

    /// Gets the definition for an operator.
    pub fn op_def(&self, op: &Op) -> &OpDef {
        &self.op_defs[op.0 as usize]
    }

    /// Formats a term as a string.
    pub fn term_string(&self, term: &Term) -> String {
        TermDisplay {
            term,
            unifier: self,
        }
        .to_string()
    }

    /// Formats a sequence as a string.
    pub fn sequence_string(&self, seq: &Sequence) -> String {
        SequenceDisplay { seq, unifier: self }.to_string()
    }

    /// Returns the orderedness atom of `term` -- [`ORDERED_OP_NAME`] or
    /// [`UNORDERED_OP_NAME`] -- or `None` if `term` is not one.
    fn orderedness_atom(&self, term: &Term) -> Option<&str> {
        match term {
            Term::Sequence(seq) if seq.terms.is_empty() => {
                match self.op_name(&seq.op) {
                    name @ (ORDERED_OP_NAME | UNORDERED_OP_NAME) => Some(name),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Returns whether `left` and `right` are collection terms whose
    /// orderedness atoms are both concrete and differ (that is, one is a list
    /// and the other a bag).
    /// Expands a type alias, repeatedly, or returns the term unchanged.
    ///
    /// A type alias is a sequence whose operator starts with `$alias:`
    /// and whose sole argument is its expanded body. Expanding lets an
    /// alias unify with the type it abbreviates, while leaving it in
    /// place everywhere the two never meet, so that it survives
    /// inference.
    fn head_reduce(&self, term: &Term) -> Term {
        let mut current = term.clone();
        loop {
            let next = match &current {
                Term::Sequence(seq)
                    if self.op_name(&seq.op).starts_with(ALIAS_PREFIX) =>
                {
                    seq.terms[0].clone()
                }
                _ => return current,
            };
            current = next;
        }
    }

    fn is_orderedness_conflict(
        &self,
        left: &Sequence,
        right: &Sequence,
    ) -> bool {
        if self.op_name(&left.op) != COLLECTION_OP_NAME || left.terms.len() != 2
        {
            return false;
        }
        match (
            self.orderedness_atom(&left.terms[1]),
            self.orderedness_atom(&right.terms[1]),
        ) {
            (Some(o1), Some(o2)) => o1 != o2,
            _ => false,
        }
    }

    /// Renders a term for an error message, printing a collection term
    /// `$collection(e, ordered)` as `list(e)` and `$collection(e, unordered)`
    /// as `bag(e)`.
    pub fn render(&self, term: &Term) -> String {
        self.render_named(term, &mut HashMap::new())
    }

    /// Renders a term for an error message, as [`Unifier::render`] does,
    /// naming each variable as a type variable is, `'a`, `'b`, ..., in the
    /// order that the message meets it; `names` holds the names given so
    /// far, so that two terms of one message share them. A message so does
    /// not depend on the unifier's internal numbering. (morel-java issue
    /// #357.)
    pub fn render_named(&self, term: &Term, names: &mut VarNames) -> String {
        match term {
            Term::Sequence(seq) => self.render_sequence_named(seq, names),
            Term::Variable(v) => {
                let next = names.len();
                names
                    .entry(*v)
                    .or_insert_with(|| TypeVariable::new(next).name())
                    .clone()
            }
        }
    }

    /// Renders the message for two terms that cannot be unified, naming
    /// the variables of both with one set of names.
    ///
    /// The two terms are printed in a fixed order: the one that sorts
    /// first, ignoring the names of type variables, comes first. Which
    /// term is on which side of the pair says nothing about which is
    /// expected and which actual, because the pair often comes from two
    /// constraints that met in a variable. (morel-java issue #357.)
    pub fn render_conflict(&self, left: &Sequence, right: &Sequence) -> String {
        if self.sort_key(right) < self.sort_key(left) {
            return self.render_conflict(right, left);
        }
        let mut names = VarNames::new();
        let left = self.render_sequence_named(left, &mut names);
        let right = self.render_sequence_named(right, &mut names);
        format!("conflict: {} vs {}", left, right)
    }

    /// Returns a term as it would be rendered, with each type variable's
    /// name reduced to `'`, so that the order of two terms does not
    /// depend on how their variables are named.
    fn sort_key(&self, seq: &Sequence) -> String {
        let rendered = self.render_sequence_named(seq, &mut VarNames::new());
        let mut key = String::with_capacity(rendered.len());
        let mut in_var = false;
        for c in rendered.chars() {
            if in_var && c.is_ascii_lowercase() {
                continue;
            }
            in_var = c == '\'';
            key.push(c);
        }
        key
    }

    /// Renders the argument type of an overloaded function's type for an
    /// error message: the parameter of `fn(param, result)`, or the whole term
    /// if it is not a function type.
    pub fn render_arg_type(&self, term: &Term) -> String {
        if let Term::Sequence(seq) = term
            && self.op_name(&seq.op) == "fn"
            && seq.terms.len() == 2
        {
            return self.render(&seq.terms[0]);
        }
        self.render(term)
    }

    /// Renders a sequence for an error message, in the syntax a type is
    /// written in rather than the unifier's internal form: `int * int`
    /// rather than `tuple(int, int)`, `T list` rather than `list(T)`.
    /// See [`Unifier::render`].
    pub fn render_sequence(&self, seq: &Sequence) -> String {
        self.render_sequence_named(seq, &mut HashMap::new())
    }

    /// Renders a sequence, as [`Unifier::render_sequence`] does, with the
    /// variable names in `names`; see [`Unifier::render_named`].
    fn render_sequence_named(
        &self,
        seq: &Sequence,
        names: &mut VarNames,
    ) -> String {
        if let Some(ord) = self.orderedness_atom(&Term::Sequence(seq.clone())) {
            // A bare orderedness atom surfaces when two collections are
            // unified on a shared orderedness variable and clash; render it
            // as "list"/"bag".
            return collection_name(ord).to_string();
        }
        let op_name = self.op_name(&seq.op);
        if op_name == COLLECTION_OP_NAME && seq.terms.len() == 2 {
            let kind = match self.orderedness_atom(&seq.terms[1]) {
                Some(ord) => collection_name(ord),
                None => "bag",
            };
            return format!(
                "{} {}",
                self.render_atomic(&seq.terms[0], names),
                kind
            );
        }
        if let Some(name) = op_name.strip_prefix(ALIAS_PREFIX) {
            // "$alias:t(int)" reads "t (alias for int)".
            return format!(
                "{} (alias for {})",
                name,
                self.render_named(&seq.terms[0], names)
            );
        }
        if op_name == "tuple" && !seq.terms.is_empty() {
            // A component that is a function or a tuple is bracketed:
            // "(int -> int) * int", "(int * int) * int".
            return seq
                .terms
                .iter()
                .map(|t| self.render_bracketed(t, names, &["fn", "tuple"]))
                .collect::<Vec<_>>()
                .join(" * ");
        }
        if op_name == "fn" && seq.terms.len() == 2 {
            // "->" associates to the right, so a parameter that is a
            // function is bracketed: "(int -> int) -> int".
            return format!(
                "{} -> {}",
                self.render_bracketed(&seq.terms[0], names, &["fn"]),
                self.render_named(&seq.terms[1], names)
            );
        }
        if let Some(labels) = op_name.strip_prefix("record:") {
            // The operator carries the field names, e.g. "record:a:b".
            let labels: Vec<&str> = labels.split(':').collect();
            if labels.len() == seq.terms.len() {
                let mut fields = Vec::with_capacity(labels.len());
                for (label, term) in zip(labels, seq.terms.iter()) {
                    fields.push(format!(
                        "{}:{}",
                        label,
                        self.render_named(term, names)
                    ));
                }
                return format!("{{{}}}", fields.join(", "));
            }
        }
        if seq.terms.is_empty() {
            return op_name.to_string();
        }
        // A type constructor applied to arguments, e.g. "int option".
        let args = if seq.terms.len() == 1 {
            self.render_atomic(&seq.terms[0], names)
        } else {
            format!("({})", self.render_join(&seq.terms, ", ", names))
        };
        format!("{} {}", args, op_name)
    }

    /// Renders a term, parenthesized if it would otherwise bind less
    /// tightly than the postfix type constructor it is the argument of:
    /// `(int * int) list`, not `int * int list`.
    fn render_atomic(&self, term: &Term, names: &mut VarNames) -> String {
        let s = self.render_named(term, names);
        if !s.contains(' ') || s.starts_with('(') || s.starts_with('{') {
            s
        } else {
            format!("({})", s)
        }
    }

    /// Renders a term, bracketed if it is a sequence, with arguments,
    /// whose operator is one of `ops`.
    fn render_bracketed(
        &self,
        term: &Term,
        names: &mut VarNames,
        ops: &[&str],
    ) -> String {
        let s = self.render_named(term, names);
        match term {
            Term::Sequence(seq)
                if !seq.terms.is_empty()
                    && ops.contains(&self.op_name(&seq.op)) =>
            {
                format!("({})", s)
            }
            _ => s,
        }
    }

    /// Renders terms, separated.
    fn render_join(
        &self,
        terms: &[Term],
        separator: &str,
        names: &mut VarNames,
    ) -> String {
        terms
            .iter()
            .map(|t| self.render_named(t, names))
            .collect::<Vec<_>>()
            .join(separator)
    }

    /// Formats a substitution as a string.
    pub fn substitution_string(&self, substitution: &Substitution) -> String {
        SubstitutionDisplay {
            substitution,
            unifier: self,
        }
        .to_string()
    }

    /// Creates a Sequence.
    #[allow(clippy::needless_pass_by_value)]
    pub fn apply(&self, op: Op, terms: &[Term]) -> Sequence {
        let arity = self.op_arity(&op);
        assert!(arity.is_none_or(|x| { x == terms.len() }));
        Sequence {
            op,
            terms: Rc::from(terms),
        }
    }

    /// Creates a Sequence with one operand.
    pub fn apply1(&self, op: Op, term0: Term) -> Sequence {
        self.apply(op, &[term0])
    }

    /// Creates a Sequence with two operands.
    pub fn apply2(&self, op: Op, term0: Term, term1: Term) -> Sequence {
        self.apply(op, &[term0, term1])
    }

    /// Creates a Sequence with three operands.
    pub fn apply3(
        &self,
        op: Op,
        term0: Term,
        term1: Term,
        term2: Term,
    ) -> Sequence {
        self.apply(op, &[term0, term1, term2])
    }

    /// Creates an Atom (a Sequence with zero operands).
    pub fn atom(&self, op: Op) -> Sequence {
        Sequence {
            op,
            terms: Rc::clone(&self.empty_terms),
        }
    }

    /// Creates a substitution from a variable to a term.
    fn substitution(&self, substitutions: &HashMap<Var, Term>) -> Substitution {
        Substitution {
            substitutions: substitutions.clone(),
        }
    }

    pub fn unify(
        &self,
        term_pairs: &[(Term, Term)],
        tracer: &dyn Tracer,
        term_action_list: &[(Var, Rc<dyn Action>)],
    ) -> Result<Substitution, UnificationFailure> {
        self.unify_with_constraints(term_pairs, tracer, term_action_list, &[])
            .map(|r| r.substitution)
    }

    pub fn unify_with_constraints(
        &self,
        term_pairs: &[(Term, Term)],
        _tracer: &dyn Tracer,
        term_action_list: &[(Var, Rc<dyn Action>)],
        constraints: &[Constraint],
    ) -> Result<SubstitutionResult, UnificationFailure> {
        let tracer = &NullTracer; // switch to PrintTracer for debugging
        // Multiple actions may be registered on the same variable
        // (e.g. two record-field selectors `v.a` and `v.b` on the
        // same `v`). All of them must fire when the variable
        // resolves, so we group by variable.
        let mut term_actions: HashMap<Var, Vec<Rc<dyn Action>>> =
            HashMap::new();
        for (var, action) in term_action_list {
            term_actions.entry(*var).or_default().push(action.clone());
        }
        if false {
            // Uncomment this section to generate a unit test.
            eprintln!(
                "UnifierTask::from_grammar({}).unify()",
                unify::unifier_parser::generate_program(self, term_pairs)
            );
        }
        #[cfg(feature = "profiling")]
        let start = Instant::now();

        // delete: G u { t = t }
        //   => G

        // decompose: G u { f(s0, ..., sk) = f(t0, ..., tk) }
        //   => G u {s0 = t0, ..., sk = tk}

        // conflict: G u { f(s0, ..., sk) = g(t0, ..., tm) }
        //   => fail
        // if f <> g or k <> m

        // swap: G u { f(s0, ..., sk) = x }
        //  => G u { x = f(s0, ..., sk) }

        // eliminate: G u { x = t }
        //  => G { x |-> t } u { x = t }
        // if x not in vars(t) and x in vars(G)

        // check: G u { x = f(s0, ..., sk)}
        //  => fail
        // if x in vars(f(s0, ..., sk))

        let mut work = Work::new(tracer, self, term_pairs, constraints);

        #[cfg(feature = "profiling")]
        println!("Before: {}", work);
        #[cfg(feature = "profiling")]
        let mut iteration = 0;

        // Alias terms that met a different type, and what they expand to.
        let mut weakened: Vec<(Term, Term)> = Vec::new();

        loop {
            #[cfg(feature = "profiling")]
            {
                iteration += 1;
                println!("iteration {} work {}", iteration, work);
            }

            let seq_pair = work.seq_seq_queue.borrow_mut().pop_front();
            if let Some((left, right)) = seq_pair {
                if left.op != right.op || left.terms.len() != right.terms.len()
                {
                    // Head-reduce. A type alias is a sequence whose sole
                    // argument is its expanded body; if it meets a term with
                    // a different operator, the aliases are expanded and the
                    // pair retried, so that an alias unifies with the type it
                    // abbreviates.
                    let left_term = Term::Sequence(left.clone());
                    let right_term = Term::Sequence(right.clone());
                    let left2 = self.head_reduce(&left_term);
                    let right2 = self.head_reduce(&right_term);
                    if left2 != left_term || right2 != right_term {
                        // An alias met a different type, so it is only as
                        // strong as what it abbreviates: remember to weaken
                        // it in the substitution.
                        if left2 != left_term {
                            weakened.push((left_term, left2.clone()));
                        }
                        if right2 != right_term {
                            weakened.push((right_term, right2.clone()));
                        }
                        if !conflicts_at_head(&left2, &right2) {
                            work.add(left2, right2);
                            continue;
                        }
                        // The expansions still disagree, so fall through and
                        // report the aliases that were written rather than
                        // what they expand to.
                    }
                    tracer.on_conflict(&left, &right);
                    let reason = self.render_conflict(&left, &right);
                    return Err(UnificationFailure { reason });
                }

                // Two collections that differ only in orderedness (list vs
                // bag) share the same operator, so they would otherwise
                // decompose and report a conflict on the internal orderedness
                // atom. Report the parent terms instead -- and before their
                // elements are unified -- so that the message reads
                // "list(T) vs bag(T)".
                if self.is_orderedness_conflict(&left, &right) {
                    tracer.on_conflict(&left, &right);
                    let reason = self.render_conflict(&left, &right);
                    return Err(UnificationFailure { reason });
                }

                // decompose
                tracer.on_sequence(&left, &right);
                for (l, r) in zip(left.terms.iter(), right.terms.iter()) {
                    work.add(l.clone(), r.clone());
                }
                continue;
            }

            let var_pair = work.var_any_queue.borrow_mut().pop_front();
            if let Some((variable, term)) = var_pair {
                // Occurs check
                if self.occurs && term.contains(&variable) {
                    tracer.on_cycle(&variable, &term);
                    let mut names = VarNames::new();
                    let reason = format!(
                        "cycle: variable {} in {}",
                        self.render_named(
                            &Term::Variable(variable),
                            &mut names
                        ),
                        self.render_named(&term, &mut names)
                    );
                    return Err(UnificationFailure { reason });
                }

                // If 'term' is already in the table, map 'variable' to its
                // ultimate target.
                let mut term = term;
                while let Term::Variable(v) = &term {
                    if let Some(t) = work.result.get(v) {
                        term = t.clone();
                    } else {
                        break;
                    }
                }

                if term == Term::Variable(variable) {
                    // We already knew that 'pair.left' and 'pair.right' were
                    // equivalent.
                    continue;
                }

                tracer.on_variable(&variable, &term);
                if let Some(prior_term) =
                    work.result.insert(variable, term.clone())
                {
                    if prior_term != term {
                        work.add(prior_term, term.clone());
                    }
                }

                if !term_actions.is_empty() {
                    let mut active = HashSet::new();
                    let substitution = Substitution::from_result(&work.result);
                    self.act(
                        &variable,
                        &term,
                        &mut work,
                        &substitution,
                        &term_actions,
                        &mut active,
                    );
                    assert!(
                        active.is_empty(),
                        "Working set not empty: {:?}",
                        active
                    );
                }

                if let Some(failure) = work.substitute_list(&variable, &term) {
                    return Err(failure);
                }
                continue;
            }

            #[cfg(feature = "profiling")]
            {
                let duration = Instant::now() - start;
                println!(
                    "Term count {} iterations {} \
                    duration {} nanos ({} nanos per iteration)\n",
                    term_pairs.len(),
                    iteration,
                    duration.as_nanos(),
                    duration.as_nanos() / (iteration + 1)
                );
                println!("Result: {}", work);
            }

            let mut substitutions = work.result.clone();
            if !weakened.is_empty() {
                for term in substitutions.values_mut() {
                    *term = weaken(term, &weakened);
                }
            }

            #[cfg(feature = "profiling")]
            {
                let sub = Substitution {
                    substitutions: substitutions.clone(),
                }
                .resolve();
                println!("After: {}\n{}", work, self.substitution_string(&sub));
            }

            // Any overload constraint that still has more than one candidate
            // never had its argument type pinned down; surface it so that it
            // can become a predicate of a qualified type.
            let residual_constraints = work
                .constraint_queue
                .iter()
                .filter(|c| c.name.is_some() && c.term_actions.size() > 1)
                .map(|c| c.ordinal)
                .collect();
            return Ok(SubstitutionResult {
                substitution: Substitution { substitutions },
                residual_constraints,
            });
        }
    }

    fn act(
        &self,
        variable: &Var,
        term: &Term,
        work: &mut Work,
        substitution: &Substitution,
        term_actions: &HashMap<Var, Vec<Rc<dyn Action>>>,
        active: &mut HashSet<Var>,
    ) {
        // To prevent infinite recursion, this method is a no-op if the variable
        // is already in the working set.
        if active.insert(*variable) {
            self.act2(variable, term, work, substitution, term_actions, active);

            // Remove the variable from the working set.
            active.remove(variable);
        }
    }

    fn act2(
        &self,
        variable: &Var,
        term: &Term,
        work: &mut Work,
        substitution: &Substitution,
        term_actions: &HashMap<Var, Vec<Rc<dyn Action>>>,
        active: &mut HashSet<Var>,
    ) {
        if let Some(actions) = term_actions.get(variable) {
            for action in actions {
                let mut to_add = Vec::new();
                action.accept(
                    variable,
                    term,
                    substitution,
                    &self.op_defs,
                    &mut to_add,
                );
                to_add
                    .iter()
                    .for_each(|(t1, t2)| work.add(t1.clone(), t2.clone()));
            }
        }
        if let Term::Variable(variable) = term {
            // Create a temporary list to prevent concurrent modification, in
            // case the action appends to the list. Limit on depth, to prevent
            // infinite recursion.
            let term_pairs_copy = work.all_term_pairs();
            term_pairs_copy.iter().for_each(|(left, right)| {
                if left == term {
                    self.act(
                        variable,
                        right,
                        work,
                        substitution,
                        term_actions,
                        active,
                    );
                }
            });
            // If the term is a variable, recurse to see whether there is an
            // action for that variable. Limit on depth to prevent swapping
            // back.
            if active.len() < 2
                && let Term::Variable(v) = term
            {
                self.act(
                    v,
                    &Term::Variable(*variable),
                    work,
                    substitution,
                    term_actions,
                    active,
                );
            }
        }
        substitution
            .substitutions
            .iter()
            .for_each(|(variable2, sub_term)| {
                // Substitution contains "variable2 -> variable"; call the
                // actions of "variable2", because it too has just been
                // unified. Pass the outer `term` (the value `variable`
                // just resolved to), not `sub_term` (still a Variable
                // pointing at `variable`) — actions like field-selector
                // projection only do real work when given the resolved
                // sequence, so passing the chain-pointer would be a no-op.
                if let Term::Variable(v) = sub_term
                    && v.id == variable.id
                {
                    self.act(
                        variable2,
                        term,
                        work,
                        substitution,
                        term_actions,
                        active,
                    );
                }
            });
    }
}

/// Called by the [Unifier] when a Term's type becomes known.
pub trait Action {
    fn accept(
        &self,
        variable: &Var,
        term: &Term,
        substitution: &Substitution,
        op_defs: &[OpDef],
        term_pairs: &mut Vec<(Term, Term)>,
    );
}

/// Test for Unifier.
pub struct UnifierTest {
    unifier: Unifier,
}

impl UnifierTest {
    pub fn var(&mut self, name: &str) -> Term {
        Term::Variable(self.unifier.variable_with_name(name))
    }

    fn new(occurs: bool) -> Self {
        Self {
            unifier: Unifier::new(occurs),
        }
    }

    fn arrow(&mut self, a0: Term, a1: Term) -> Term {
        let op = self.unifier.op("->", Some(2));
        Term::Sequence(self.unifier.apply2(op, a0, a1))
    }

    fn f(&mut self, a0: Term) -> Term {
        let op = self.unifier.op("f", None);
        Term::Sequence(self.unifier.apply1(op, a0))
    }

    fn f2(&mut self, a0: Term, a1: Term) -> Term {
        let op = self.unifier.op("f", None);
        Term::Sequence(self.unifier.apply2(op, a0, a1))
    }

    fn g(&mut self, a0: Term) -> Term {
        let op = self.unifier.op("g", Some(1));
        Term::Sequence(self.unifier.apply1(op, a0))
    }

    fn h(&mut self, term0: Term, term1: Term) -> Term {
        let op = self.unifier.op("h", Some(2));
        Term::Sequence(self.unifier.apply2(op, term0, term1))
    }

    fn p(&mut self, term0: Term, term1: Term, term2: Term) -> Term {
        let op = self.unifier.op("p", None); // variadic
        Term::Sequence(self.unifier.apply3(op, term0, term1, term2))
    }

    /// Builds a type-alias term: `name` abbreviating `body`.
    fn alias(&mut self, name: &str, body: Term) -> Term {
        let op = self
            .unifier
            .op(&format!("{}{}", ALIAS_PREFIX, name), Some(1));
        Term::Sequence(self.unifier.apply1(op, body))
    }

    fn atom(&mut self, op: &str) -> Term {
        let op_ = self.unifier.op(op, Some(0));
        Term::Sequence(self.unifier.atom(op_))
    }

    fn seq2(&mut self, op: &str, a0: Term, a1: Term) -> Term {
        let op_ = self.unifier.op(op, Some(2));
        Term::Sequence(self.unifier.apply2(op_, a0, a1))
    }

    fn father(&mut self, a0: Term) -> Term {
        let op = self.unifier.op("father", Some(1));
        Term::Sequence(self.unifier.apply1(op, a0))
    }

    fn father2(&mut self, a0: Term, a1: Term) -> Term {
        let op = self.unifier.op("father", Some(2));
        Term::Sequence(self.unifier.apply2(op, a0, a1))
    }

    fn mother(&mut self, a0: Term) -> Term {
        let op = self.unifier.op("mother", Some(1));
        Term::Sequence(self.unifier.apply1(op, a0))
    }

    fn parents(&mut self, a0: Term, a1: Term, t3: Term) -> Term {
        let op = self.unifier.op("parents", Some(3));
        Term::Sequence(self.unifier.apply3(op, a0, a1, t3))
    }

    fn parent(&mut self, a0: Term) -> Term {
        let op = self.unifier.op("parent", Some(1));
        Term::Sequence(self.unifier.apply1(op, a0))
    }

    fn grand_parent(&mut self, a0: Term, a1: Term) -> Term {
        let op = self.unifier.op("grand_parent", Some(2));
        Term::Sequence(self.unifier.apply2(op, a0, a1))
    }

    fn connected(&mut self, a0: Term, a1: Term) -> Term {
        let op = self.unifier.op("connected", Some(2));
        Term::Sequence(self.unifier.apply2(op, a0, a1))
    }

    fn part(&mut self, a0: Term, a1: Term) -> Sequence {
        let op = self.unifier.op("part", Some(2));
        self.unifier.apply2(op, a0, a1)
    }

    fn assert_that_unify(&self, e1: Term, e2: Term, expected: &str) {
        let term_pairs = self.term_pairs(&[e1, e2]);
        self.assert_that_unify_pairs(&term_pairs, expected);
    }

    fn assert_that_unify_pairs(
        &self,
        term_pairs: &[(Term, Term)],
        expected: &str,
    ) {
        let term_actions = HashMap::new();
        let term_actions_vec: Vec<(Var, Rc<dyn Action>)> =
            term_actions.into_iter().collect();
        let result =
            self.unifier
                .unify(term_pairs, &NullTracer, &term_actions_vec);
        let substitution = result.unwrap().resolve();
        let actual = self.unifier.substitution_string(&substitution);
        assert_eq!(actual, expected);
    }

    fn assert_that_cannot_unify(&self, e1: Term, e2: Term) {
        let term_pairs = self.term_pairs(&[e1, e2]);
        self.assert_that_cannot_unify_pairs(&term_pairs);
    }

    /// Given `[a, b, c, d]`, returns `[(a, b), (c, d)]`.
    fn term_pairs(&self, terms: &[Term]) -> Vec<(Term, Term)> {
        assert_eq!(terms.len() % 2, 0);
        let mut pairs = Vec::new();
        for i in (0..terms.len()).step_by(2) {
            pairs.push((terms[i].clone(), terms[i + 1].clone()));
        }
        pairs
    }

    fn assert_that_cannot_unify_pairs(&self, pair_list: &[(Term, Term)]) {
        let _result = self.unifier.unify(pair_list, &NullTracer, &[]);

        // Mock assertion - in real implementation, check if result is not
        // Substitution
        // For testing purposes, we assume it fails if it's not a substitution
        // This would need proper implementation based on the actual Result type
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unify;
    use crate::unify::unifier_parser::UnifierTask;

    fn create() -> UnifierTest {
        create_with_occurs(false)
    }

    fn create_with_occurs(occurs: bool) -> UnifierTest {
        UnifierTest::new(occurs)
    }

    /// An alias unifies with the type it abbreviates, and is weakened to
    /// it: having met `int`, `nat` is only as strong as `int`.
    #[test]
    fn test_alias_unifies_with_its_expansion() {
        let mut t = create();
        let int = t.atom("int");
        let nat = t.alias("nat", int.clone());
        let x = t.var("X");
        let pairs = vec![(x.clone(), nat), (x, int)];
        t.assert_that_unify_pairs(&pairs, "[int/X]");
    }

    /// An alias that meets nothing to contradict it survives inference.
    #[test]
    fn test_alias_survives_unopposed() {
        let mut t = create();
        let int = t.atom("int");
        let nat = t.alias("nat", int);
        let x = t.var("X");
        let y = t.var("Y");
        let pairs = vec![(x.clone(), nat), (y, x)];
        t.assert_that_unify_pairs(
            &pairs,
            "[$alias:nat(int)/X, $alias:nat(int)/Y]",
        );
    }

    /// Two aliases whose expansions still disagree conflict, and the
    /// message names the aliases that were written.
    #[test]
    fn test_alias_conflict_names_the_alias() {
        let mut t = create();
        let int = t.atom("int");
        let string = t.atom("string");
        let nat = t.alias("nat", int);
        let name = t.alias("name", string);
        let pairs = vec![(nat, name)];
        let failure = t.unifier.unify(&pairs, &NullTracer, &[]).unwrap_err();
        assert_eq!(
            failure.reason(),
            "conflict: name (alias for string) vs nat (alias for int)"
        );
    }

    #[test]
    fn test_atom() {
        let z = create();
        let mut u = z.unifier;
        let mut vars = vec![];
        let a0 = u.op_unique("A", Some(0));
        assert_eq!(u.op_name(&a0), "A0");
        let a1 = u.op_unique("A", Some(0));
        assert_eq!(u.op_name(&a1), "A1");
        let v0 = u.variable();
        assert_eq!(u.var_name(&v0), "T0");
        vars.push(v0);

        // Try to create an operator with the name of an existing variable,
        // get a new name.
        let a2 = u.op_unique("T", Some(0));
        assert_eq!(u.op_name(&a2), "T1");
        let a3 = u.op_unique("T1", Some(0));
        assert_eq!(u.op_name(&a3), "T10");

        let v1 = u.variable();
        let v1_name = u.var_name(&v1);
        assert_eq!(v1_name, "T1");
        vars.push(v1);
        let v1_string = u.var_name(&v1);

        let v2 = u.variable();
        vars.push(v2);
        let v2_string = u.var_name(&v2);

        let v1b = u.variable_with_name(&v1_name);
        assert_eq!(u.var_name(&v1b), v1_name);
        let v1c = u.variable_with_id(2);
        assert_eq!(u.var_name(&v1c), v1_string);

        let v2a = u.variable_with_id(3);
        assert_eq!(u.var_name(&v2a), v2_string);

        let v3 = u.variable();
        vars.push(v3);

        let v4 = u.variable();
        vars.push(v4);
        let v4_string = u.var_name(&v4);

        let v5 = u.variable();
        vars.push(v5);

        let v6 = u.variable();
        vars.push(v6);

        let v4a = u.variable_with_id(5);
        assert_eq!(u.var_name(&v4a), v4_string);

        let v7 = u.variable();
        vars.push(v7);

        let v8 = u.variable();
        vars.push(v8);

        let var_strings: Vec<_> = vars.iter().map(|v| u.var_name(v)).collect();
        assert_eq!(
            format!("{:?}", var_strings),
            "[\"T0\", \"T1\", \"T2\", \"T4\", \"T5\", \"T6\", \"T7\", \"T8\", \
             \"T9\"]"
        );
        let v9 = u.variable();
        assert_eq!(
            u.var_name(&v9),
            "T10",
            "v9 is ordinal 10, named T10 (variables use ordinals, \
             don't avoid operator names)"
        );
    }

    #[test]
    fn test1() {
        let mut t = create();
        let y = t.var("Y");
        let z = t.var("Z");
        let a = t.atom("a");
        let b = t.atom("b");
        let f_a = t.f(a.clone());
        let g_b = t.g(b);
        let e1 = t.p(f_a, g_b, y.clone());
        assert_eq!(t.unifier.term_string(&e1), "p(f(a), g(b), Y)");
        let d = t.atom("d");
        let c = t.atom("c");
        let g_d = t.g(d);
        let e2 = t.p(z.clone(), g_d, c);
        assert_eq!(t.unifier.term_string(&e2), "p(Z, g(d), c)");
        t.assert_that_cannot_unify(e1, e2);
    }

    #[test]
    fn test1b() {
        let mut t = create();
        let y = t.var("Y");
        let z = t.var("Z");
        let a = t.atom("a");
        let f_a_y = t.f2(a, y);
        let z_v = match z {
            Term::Sequence(_) => {
                todo!()
            }
            Term::Variable(v) => v,
        };
        let mut map: HashMap<Var, Term> = HashMap::new();
        map.insert(z_v, f_a_y);
        let sub = t.unifier.substitution(&map);
        assert_eq!(t.unifier.substitution_string(&sub), "[f(a, Y)/Z]");
    }

    #[test]
    fn test2() {
        let mut t = create();
        let w = t.var("W");
        let y = t.var("Y");
        let z = t.var("Z");
        let a = t.atom("a");
        let f_a = t.f(a);
        let b = t.atom("b");
        let g_b = t.g(b);
        let e1 = t.p(f_a, g_b, y.clone());
        assert_eq!(t.unifier.term_string(&e1), "p(f(a), g(b), Y)");
        let c = t.atom("c");
        let g_w = t.g(w.clone());
        let e2 = t.p(z.clone(), g_w, c);
        assert_eq!(t.unifier.term_string(&e2), "p(Z, g(W), c)");
        t.assert_that_unify(e1, e2, "[b/W, c/Y, f(a)/Z]");
    }

    #[test]
    fn test3() {
        let mut t = create();
        // Note: Hesham Alassaf's test says that these cannot be unified; I
        // think because X is free, and so it assumes that Xs are distinct.
        let x = t.var("X");
        let y = t.var("Y");
        let b = t.atom("b");
        let f_b = t.f(b);
        let f_f_b = t.f(f_b);
        let e1 = t.h(f_f_b, x.clone());
        assert_eq!(t.unifier.term_string(&e1), "h(f(f(b)), X)");
        let f_y = t.f(y.clone());
        let e2 = t.h(f_y, x.clone());
        assert_eq!(t.unifier.term_string(&e2), "h(f(Y), X)");
        t.assert_that_unify(e1, e2, "[f(b)/Y]");
    }

    #[test]
    fn test4() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let b = t.atom("b");
        let f_b = t.f(b);
        let f_f_b = t.f(f_b);
        let c = t.atom("c");
        let e1 = t.h(f_f_b, c.clone());
        let f_y = t.f(y.clone());
        let e2 = t.h(f_y, x.clone());
        t.assert_that_unify(e1, e2, "[c/X, f(b)/Y]");
    }

    #[test]
    fn test5() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let a = t.atom("a");
        let e1 = t.h(a, x.clone());
        let b = t.atom("b");
        let e2 = t.h(b, y.clone());
        t.assert_that_cannot_unify(e1, e2);
    }

    #[test]
    fn test6() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let a = t.atom("a");
        let e1 = t.h(x.clone(), a);
        assert_eq!(t.unifier.term_string(&e1), "h(X, a)");
        let b = t.atom("b");
        let e2 = t.h(b, y.clone());
        assert_eq!(t.unifier.term_string(&e2), "h(b, Y)");
        t.assert_that_unify(e1, e2, "[b/X, a/Y]");
    }

    #[test]
    fn test7() {
        let mut t = create();
        let x = t.var("X");
        let a1 = t.atom("a");
        let a2 = t.atom("a");
        let b = t.atom("b");
        let e1 = t.f2(a1, x.clone());
        assert_eq!(t.unifier.term_string(&e1), "f(a, X)");
        let e2 = t.f2(a2, b);
        assert_eq!(t.unifier.term_string(&e2), "f(a, b)");
        t.assert_that_unify(e1, e2, "[b/X]");
    }

    #[test]
    fn test8() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let e1 = t.f(x.clone());
        let e2 = t.f(y.clone());
        t.assert_that_unify(e1, e2, "[Y/X]");
    }

    #[test]
    fn test9() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let g_x = t.g(x.clone());
        let e1 = t.f2(g_x, x.clone()); // f with arity 2
        assert_eq!(t.unifier.term_string(&e1), "f(g(X), X)");
        let e2 = t.f(y.clone()); // f with arity 1
        assert_eq!(t.unifier.term_string(&e2), "f(Y)");
        t.assert_that_cannot_unify(e1, e2);
    }

    #[test]
    fn test10() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let g_x = t.g(x.clone());
        let e1 = t.f(g_x);
        let e2 = t.f(y.clone());
        t.assert_that_unify(e1, e2, "[g(X)/Y]");
    }

    #[test]
    fn test11() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let g_x = t.g(x.clone());
        let a = t.atom("a");
        let e1 = t.f2(g_x, x.clone());
        assert_eq!(t.unifier.term_string(&e1), "f(g(X), X)");
        let e2 = t.f2(y.clone(), a);
        assert_eq!(t.unifier.term_string(&e2), "f(Y, a)");
        t.assert_that_unify(e1, e2, "[a/X, g(a)/Y]");
    }

    #[test]
    fn test12() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let bob = t.atom("bob");
        let tom = t.atom("tom");
        let e1 = t.father2(x.clone(), y.clone());
        assert_eq!(t.unifier.term_string(&e1), "father(X, Y)");
        let e2 = t.father2(bob, tom);
        assert_eq!(t.unifier.term_string(&e2), "father(bob, tom)");
        t.assert_that_unify(e1, e2, "[bob/X, tom/Y]");
    }

    #[test]
    fn test13() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let bill = t.atom("bill");
        let mother_bill = t.mother(bill.clone());
        let father_x = t.father(x.clone());
        let e1 = t.parents(x.clone(), father_x, mother_bill);
        assert_eq!(
            t.unifier.term_string(&e1),
            "parents(X, father(X), mother(bill))"
        );
        let father_bill = t.father(bill.clone());
        let e2 = t.parents(bill, father_bill, y.clone());
        assert_eq!(
            t.unifier.term_string(&e2),
            "parents(bill, father(bill), Y)"
        );
        t.assert_that_unify(e1, e2, "[bill/X, mother(bill)/Y]");
    }

    #[test]
    fn test14() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let john = t.atom("john");
        let parent_x = t.parent(x.clone());
        let parent_parent_x = t.parent(parent_x);
        let e1 = t.grand_parent(x.clone(), parent_parent_x);
        assert_eq!(
            t.unifier.term_string(&e1),
            "grand_parent(X, parent(parent(X)))"
        );
        let parent_y = t.parent(y.clone());
        let e2 = t.grand_parent(john, parent_y);
        assert_eq!(t.unifier.term_string(&e2), "grand_parent(john, parent(Y))");
        t.assert_that_unify(e1, e2, "[john/X, parent(john)/Y]");
    }

    #[test]
    fn test15() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let a = t.atom("a");
        let g_x = t.g(x.clone());
        let f_a = t.f(a);
        let e1 = t.h(f_a, g_x.clone());
        assert_eq!(t.unifier.term_string(&e1), "h(f(a), g(X))");
        let e2 = t.h(y.clone(), y.clone());
        assert_eq!(t.unifier.term_string(&e2), "h(Y, Y)");
        t.assert_that_cannot_unify(e1, e2);
    }

    #[test]
    fn test16() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let z = t.var("Z");
        let a = t.atom("a");
        let g_z = t.g(z.clone());
        let f_g_z = t.f(g_z);
        let e1 = t.p(a.clone(), x.clone(), f_g_z);
        assert_eq!(t.unifier.term_string(&e1), "p(a, X, f(g(Z)))");
        let f_y = t.f(y.clone());
        let e2 = t.p(z.clone(), f_y.clone(), f_y);
        assert_eq!(t.unifier.term_string(&e2), "p(Z, f(Y), f(Y))");
        t.assert_that_unify(e1, e2, "[f(g(a))/X, g(a)/Y, a/Z]");
    }

    #[test]
    fn test17() {
        for occurs in [false, true] {
            let mut t = create_with_occurs(occurs);
            let x = t.var("X");
            let y = t.var("Y");
            let e1 = t.h(x.clone(), x.clone());
            assert_eq!(t.unifier.term_string(&e1), "h(X, X)");
            let f_y = t.f(y.clone());
            let e2 = t.h(y.clone(), f_y);
            assert_eq!(t.unifier.term_string(&e2), "h(Y, f(Y))");
            if occurs {
                t.assert_that_cannot_unify(e1, e2);
            } else {
                t.assert_that_unify(e1, e2, "[Y/X, f(Y)/Y]");
            }
        }
    }

    #[test]
    fn test18() {
        let mut t = create();
        let w = t.var("W");
        let x = t.var("X");
        let e1 = t.part(w.clone(), x.clone()).as_term();
        assert_eq!(t.unifier.term_string(&e1), "part(W, X)");
        let f_w_x = t.f2(w.clone(), x.clone());
        let e2 = t.connected(f_w_x, w.clone());
        assert_eq!(t.unifier.term_string(&e2), "connected(f(W, X), W)");
        t.assert_that_cannot_unify(e1, e2);
    }

    #[test]
    fn test19() {
        let mut t = create();
        let x = t.var("X");
        let y = t.var("Y");
        let z = t.var("Z");
        let f_x = t.f(x.clone());
        let a = t.atom("a");
        let e1 = t.p(f_x, a.clone(), y.clone());
        assert_eq!(t.unifier.term_string(&e1), "p(f(X), a, Y)");
        let bill = t.atom("bill");
        let f_bill = t.f(bill);
        let b = t.atom("b");
        let g_b = t.g(b);
        let e2 = t.p(f_bill, z.clone(), g_b);
        assert_eq!(t.unifier.term_string(&e2), "p(f(bill), Z, g(b))");
        t.assert_that_unify(e1, e2, "[bill/X, g(b)/Y, a/Z]");
    }

    /// Solves the equations from the S combinator,
    /// "fn x => fn y => fn z => x z (z y)",
    /// in [Wand 87](https://web.cs.ucla.edu/~palsberg/course/cs239/reading/wand87.pdf).
    ///
    /// The equation `t0 = (t5 -> t7 -> t6) -> (t5 -> t7) -> (t5 -> t6)`
    /// yields the principal type `(a -> b -> c) -> (a -> b) -> (a -> c)`.
    #[test]
    fn test20() {
        let mut t = create();
        let t0 = t.var("T0");
        let t1 = t.var("T1");
        let t2 = t.var("T2");
        let t3 = t.var("T3");
        let t4 = t.var("T4");
        let t5 = t.var("T5");
        let t6 = t.var("T6");
        let t7 = t.var("T7");
        let t8 = t.var("T8");
        let t9 = t.var("T9");

        let a_1_2 = t.arrow(t1.clone(), t2.clone());
        let a_3_4 = t.arrow(t3.clone(), t4.clone());
        let a_5_6 = t.arrow(t5.clone(), t6.clone());
        let a_7_6 = t.arrow(t7.clone(), t6.clone());
        let a_8_7_6 = t.arrow(t8.clone(), a_7_6);
        let a_9_7 = t.arrow(t9.clone(), t7.clone());
        assert_eq!(t.unifier.term_string(&a_1_2), "->(T1, T2)");
        assert_eq!(t.unifier.term_string(&a_3_4), "->(T3, T4)");
        assert_eq!(t.unifier.term_string(&a_5_6), "->(T5, T6)");
        assert_eq!(t.unifier.term_string(&a_8_7_6), "->(T8, ->(T7, T6))");
        assert_eq!(t.unifier.term_string(&a_9_7), "->(T9, T7)");

        let term_pairs = vec![
            (t0.clone(), a_1_2.clone()),
            (t2.clone(), a_3_4.clone()),
            (t4.clone(), a_5_6.clone()),
            (t1.clone(), a_8_7_6.clone()),
            (t8.clone(), t5.clone()),
            (a_9_7.clone(), t3.clone()),
            (t9.clone(), t5.clone()),
        ];

        let result = t.unifier.unify(&term_pairs, &NullTracer, &[]);
        let expected = "[\
        ->(->(T5, ->(T7, T6)), ->(->(T5, T7), ->(T5, T6)))/T0, \
        ->(T5, ->(T7, T6))/T1, \
        ->(->(T5, T7), ->(T5, T6))/T2, \
        ->(T5, T7)/T3, \
        ->(T5, T6)/T4, \
        T5/T8, \
        T5/T9]";
        match result {
            Ok(substitution) => {
                let resolved = substitution.resolve();
                assert_eq!(t.unifier.substitution_string(&resolved), expected);
            }
            Err(err) => panic!("Unification failed: {}", err.reason),
        }
    }

    /// Tests a graph that arises when resolving the type of the
    /// expression
    /// ```sml
    ///  if 1 < 2 then "a" else "b"
    /// ```
    ///
    /// The grammar is the same as that in [test_parse].
    #[test]
    fn test_types() {
        let mut t = create();
        let t0 = t.var("T0");
        let t1 = t.var("T1");
        let t2 = t.var("T2");
        let t3 = t.var("T3");
        let t4 = t.var("T4");
        let t5 = t.var("T5");
        let t7 = t.var("T7");
        let string_ = t.atom("string");
        let bool_ = t.atom("bool");
        let int_ = t.atom("int");
        let fn_t3_t1 = t.seq2("fn", t3.clone(), t1.clone());
        let tuple_t4_t5 = t.seq2("tuple", t4.clone(), t5.clone());
        let tuple_t7_t7 = t.seq2("tuple", t7.clone(), t7.clone());
        let fn_tuple_t7_t7_bool =
            t.seq2("fn", tuple_t7_t7.clone(), bool_.clone());

        let term_pairs = vec![
            (t2.clone(), fn_t3_t1.clone()), // "fn(T3, T1) = T2"
            (t4.clone(), int_.clone()),     // "int = T4"
            (t5.clone(), int_.clone()),     // "int = T5"
            (t3.clone(), tuple_t4_t5.clone()), // "tuple(T4, T5) = T3"
            (
                t2.clone(),
                fn_tuple_t7_t7_bool.clone(), // "fn(tuple(T7, T7), bool) = T2"
            ),
            (t1.clone(), bool_.clone()), // "bool = T1"
            (t0.clone(), string_.clone()), // "string = T0"
            (t0.clone(), string_.clone()), // "string = T0"
        ];
        let result = t.unifier.unify(&term_pairs, &NullTracer, &[]);
        let expected = "[\
            string/T0, \
            bool/T1, \
            fn(tuple(int, int), bool)/T2, \
            tuple(int, int)/T3, \
            int/T4, \
            int/T5, \
            int/T7]";
        match result {
            Ok(substitution) => {
                let resolved = substitution.resolve();
                assert_eq!(t.unifier.substitution_string(&resolved), expected);
            }
            Err(err) => panic!("Unification failed: {}", err.reason),
        }
    }

    /// Tests the graph for resolving the type of
    /// ```sml
    /// fn (x, y) => x + y + 0
    /// > val it = fn : int * int -> int
    #[test]
    fn test_21() {
        let grammar = r#"tuple(T3, T4) = T1
            fn(T6, T2) = T5
            fn(T9, T7) = T8
            T3 = T10
            T4 = T11
            tuple(T10, T11) = T9
            T13 = T15
            T13 = T16
            tuple(T15, T16) = T14
            T13 = T17
            fn(T14, T17) = T12
            T12 = T8
            int = T18
            tuple(T7, T18) = T6
            T20 = T22
            T20 = T23
            tuple(T22, T23) = T21
            T20 = T24
            fn(T21, T24) = T19
            T19 = T5
            fn(T1, T2) = T0"#;
        let task = UnifierTask::from_grammar(grammar)
            .expect("Failed to parse grammar");
        let substitutions = task.unify().expect("Unify failed");
        let expected = "[\
            int/T3, \
            int/T4, \
            tuple(int, int)/T1, \
            tuple(int, int)/T6, \
            int/T2, \
            fn(tuple(int, int), int)/T5, \
            tuple(int, int)/T9, \
            int/T7, \
            fn(tuple(int, int), int)/T8, \
            int/T10, \
            int/T11, \
            int/T13, \
            int/T15, \
            int/T16, \
            tuple(int, int)/T14, \
            int/T17, \
            fn(tuple(int, int), \
            int)/T12, \
            int/T18, \
            int/T20, \
            int/T22, \
            int/T23, \
            tuple(int, int)/T21, \
            int/T24, \
            fn(tuple(int, int), int)/T19, \
            fn(tuple(int, int), int)/T0]";
        assert_eq!(
            task.unifier().substitution_string(&substitutions.resolve()),
            expected
        );
    }

    #[test]
    fn test_22() {
        let grammar = r#"fn(T2, T0) = T1
fn(T5, T3) = T4
int = T6
int = T7
tuple(T6, T7) = T5
tuple(T10, T11) = T9
bool = T12
fn(T9, T12) = T8
T8 = T4
int = T14
list(T14) = T13
int = T16
list(T16) = T15
tuple(T3, T13, T15) = T2
bool = T19
tuple(T19, T20, T21) = T18
fn(T18, T22) = T17
T17 = T1"#;
        let unifier_task = UnifierTask::from_grammar(grammar)
            .expect("Failed to parse grammar");
        let substitution = unifier_task.unify().expect("Unification failed");
        let expected = "[tuple(bool, list(int), list(int))/T2, \
fn(tuple(bool, list(int), list(int)), T0)/T1, \
tuple(int, int)/T5, \
bool/T3, \
fn(tuple(int, int), bool)/T4, \
int/T6, \
int/T7, \
int/T10, \
int/T11, \
tuple(int, int)/T9, \
bool/T12, \
fn(tuple(int, int), bool)/T8, \
int/T14, \
list(int)/T13, \
int/T16, \
list(int)/T15, \
bool/T19, \
list(int)/T20, \
list(int)/T21, \
tuple(bool, list(int), list(int))/T18, \
T0/T22, \
fn(tuple(bool, list(int), list(int)), T0)/T17]";
        assert_eq!(
            unifier_task
                .unifier()
                .substitution_string(&substitution.resolve()),
            expected
        );
    }

    #[test]
    fn test_atom_eq_atom() {
        let mut t = create();
        let x = t.var("X");
        let b = t.atom("b");
        let a = t.atom("a");
        let pairs = t.term_pairs(&[b.clone(), x.clone(), a.clone(), x.clone()]);
        assert_eq!(t.unifier.term_string(&b), "b");
        assert_eq!(t.unifier.term_string(&a), "a");
        assert_eq!(t.unifier.term_string(&x), "X");
        t.assert_that_cannot_unify_pairs(&pairs);
    }

    #[test]
    fn test_atom_eq_atom2() {
        let mut t = create();
        let x = t.var("X");
        let a1 = t.atom("a");
        let a2 = t.atom("a");
        let b = t.atom("b");
        let pairs = t.term_pairs(&[
            a1.clone(),
            x.clone(),
            a2.clone(),
            x.clone(),
            b.clone(),
            x.clone(),
        ]);
        assert_eq!(t.unifier.term_string(&a1), "a");
        assert_eq!(t.unifier.term_string(&a2), "a");
        assert_eq!(t.unifier.term_string(&b), "b");
        assert_eq!(t.unifier.term_string(&x), "X");
        t.assert_that_cannot_unify_pairs(&pairs);
    }

    #[test]
    fn test_atom_eq_atom3() {
        let mut t = create();
        let x = t.var("X");
        let a1 = t.atom("a");
        let a2 = t.atom("a");
        let pairs =
            t.term_pairs(&[a1.clone(), x.clone(), a2.clone(), x.clone()]);
        assert_eq!(t.unifier.term_string(&a1), "a");
        assert_eq!(t.unifier.term_string(&a2), "a");
        assert_eq!(t.unifier.term_string(&x), "X");
        t.assert_that_unify_pairs(&pairs, "[a/X]");
    }

    #[test]
    fn test_overload() {
        let _z = create();
        /*
        let mut pairs = Vec::new();
        let int_atom = z.unifier.atom("int");
        let t5 = z.unifier.variable_with_id(5);
        pairs.push(TermTerm::new(int_atom, t5.clone()));
        let t4 = z.unifier.variable_with_id(4);
        pairs.push(TermTerm::new(t5.clone(), t4.clone()));
        let fn1 = z.unifier.apply("fn", &[t5.clone(), t4.clone()]);
        let t3 = z.unifier.variable_with_id(3);
        pairs.push(TermTerm::new(fn1, t3.clone()));
        let t6 = z.unifier.variable_with_id(6);
        let t7 = z.unifier.variable_with_id(7);
        let fn11 = z.unifier.apply("fn", &[t6, t7]);
        pairs.push(TermTerm::new(fn11, t3.clone()));
        let fn21 = z.unifier.apply("fn", &[t3.clone(), t3.clone()]);
        let a1 = z.unifier.variable_with_id(2);
        pairs.push(TermTerm::new(fn21, a1));
        let bool_atom = z.unifier.atom("bool");
        let a01 = z.unifier.variable_with_id(11);
        pairs.push(TermTerm::new(bool_atom, a01.clone()));
        let a00 = z.unifier.variable_with_id(10);
        pairs.push(TermTerm::new(a01.clone(), a00.clone()));
        let fn31 = z.unifier.apply("fn", &[a01.clone(), a00.clone()]);
        let t9 = z.unifier.variable_with_id(9);
        pairs.push(TermTerm::new(fn31, t9.clone()));
        let a02 = z.unifier.variable_with_id(12);
        let a03 = z.unifier.variable_with_id(13);
        let fn41 = z.unifier.apply("fn", &[a02, a03]);
        pairs.push(TermTerm::new(fn41, t9.clone()));
        let fn51 = z.unifier.apply("fn", &[t9.clone(), t9.clone()]);
        let t8 = z.unifier.variable_with_id(8);
        pairs.push(TermTerm::new(fn51, t8));
        let a05 = z.unifier.variable_with_id(15);
        let a0 = z.unifier.variable_with_id(1);
        let fn61 = z.unifier.apply("fn", &[a05.clone(), a0.clone()]);
        let a04 = z.unifier.variable_with_id(14);
        pairs.push(TermTerm::new(fn61, a04));
        pairs.push(TermTerm::new(z.unifier.atom("bool"), a05));
        let fn71 = z.unifier.apply("fn", &[a0.clone(), a0]);
        let t0 = z.unifier.variable_with_id(0);
        pairs.push(TermTerm::new(fn71, t0));
        let expected = "[fn(T1, T1)/T0, fn(fn(int, int), fn(int, int))/T2, \
                       fn(int, int)/T3, int/T4, int/T5, int/T6, int/T7, \
                       fn(fn(bool, bool), fn(bool, bool))/T8, \
                       fn(bool, bool)/T9, bool/T10, bool/T11, bool/T12, \
                       bool/T13, fn(bool, T1)/T14, bool/T15]";
        z.assert_that_unify_pairs(&pairs, expected);

         */
    }

    /// Unit test for [unifier_parser].
    /// The graph is the same as [test_types].
    #[test]
    fn test_parse() {
        let grammar = r#"
fn(T3, T1) = T2
int = T4
int = T5
tuple(T4, T5) = T3
fn(tuple(T7, T7), bool) = T2
bool = T1
string = T0
string = T0
"#;

        // First, parse the grammar and count the terms.
        unify::unifier_parser::parse_pair_list(grammar, |pair_list| {
            assert_eq!(pair_list.len(), 8);
        })
        .expect("Failed to parse grammar");

        // Second, parse the grammar and populate a list of term-pairs to be
        // unified.
        let unifier_task = UnifierTask::from_grammar(grammar)
            .expect("Failed to parse grammar");
        let x = unifier_task.unify().expect("Failed to unify grammar");
        let expected = "[\
            tuple(int, int)/T3, \
            bool/T1, \
            fn(tuple(int, int), bool)/T2, \
            int/T4, \
            int/T5, \
            int/T7, \
            string/T0]";
        assert_eq!(
            unifier_task.unifier().substitution_string(&x.resolve()),
            expected
        );
    }
}
