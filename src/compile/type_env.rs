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

use crate::compile::library::BuiltIn;
use crate::compile::type_resolver::TypeResolver;
use crate::eval::code::LIBRARY;
use crate::eval::val::Val;
use crate::unify::unifier::{Term, Var};
use regex::Regex;
use std::collections::HashMap;
use std::fmt::{self, Display, Formatter};
use std::rc::Rc;

/// What kind of value is bound?
#[derive(Clone, Debug)]
pub enum BindType {
    Val(Term),
    Constructor(Term),
}

/// Environment for type resolution, mapping names to terms.
pub trait TypeEnv {
    /// Gets the term associated with a name.
    /// May consult or modify the `unifier` to construct the [Term].
    fn get(&self, name: &str, t: &mut TypeResolver) -> Option<BindType>;

    /// Whether an explicit binding in this environment, or an enclosing
    /// one, binds `name`.
    ///
    /// The standard basis does not count: [FunTypeEnv] answers for it,
    /// and skips itself here. So this is how a reference to something
    /// the program bound -- a `let`, a `fun`, a pattern variable, a
    /// top-level declaration -- is told from a reference to a built-in
    /// of the same name, which is what decides whether the built-in is
    /// shadowed.
    fn binds(&self, name: &str) -> bool;

    /// Binds a name to a term, returning a new environment.
    fn bind(&self, name: String, term: Term) -> Rc<dyn TypeEnv>;

    /// Binds multiple names to terms.
    fn bind_all(&self, bindings: &[(String, Term)]) -> Rc<dyn TypeEnv>;

    /// Creates a builder.
    fn builder(&self) -> TypeEnvBuilder;
}

impl TypeEnv for EmptyTypeEnv {
    fn get(&self, _name: &str, _t: &mut TypeResolver) -> Option<BindType> {
        None
    }

    fn binds(&self, _name: &str) -> bool {
        false
    }

    fn bind(&self, name: String, term: Term) -> Rc<dyn TypeEnv> {
        SimpleTypeEnv::with_parent_and_binding(
            Rc::new(self.clone()),
            name,
            term,
        )
    }

    fn bind_all(&self, bindings: &[(String, Term)]) -> Rc<dyn TypeEnv> {
        SimpleTypeEnv::with_parent_and_bindings(Rc::new(self.clone()), bindings)
    }

    fn builder(&self) -> TypeEnvBuilder {
        TypeEnvBuilder {
            env: Rc::new(self.clone()) as Rc<dyn TypeEnv>,
        }
    }
}

impl TypeEnv for SimpleTypeEnv {
    fn get(&self, name: &str, t: &mut TypeResolver) -> Option<BindType> {
        if let Some(b) = self.bindings.get(name) {
            Some(BindType::Val(b.clone()))
        } else {
            self.parent.get(name, t)
        }
    }

    fn binds(&self, name: &str) -> bool {
        self.bindings.contains_key(name) || self.parent.binds(name)
    }

    fn bind(&self, name: String, term: Term) -> Rc<dyn TypeEnv> {
        let mut new_bindings = self.bindings.clone();
        new_bindings.insert(name, term);
        Rc::new(SimpleTypeEnv {
            parent: self.parent.clone(),
            bindings: new_bindings,
        })
    }

    fn bind_all(&self, bindings: &[(String, Term)]) -> Rc<dyn TypeEnv> {
        let mut new_bindings = self.bindings.clone();
        for (name, term) in bindings {
            new_bindings.insert(name.clone(), term.clone());
        }
        Rc::new(SimpleTypeEnv {
            parent: self.parent.clone(),
            bindings: new_bindings,
        })
    }

    fn builder(&self) -> TypeEnvBuilder {
        TypeEnvBuilder {
            env: Rc::new(self.clone()),
        }
    }
}

impl TypeEnv for FunTypeEnv {
    fn get(&self, name: &str, tr: &mut TypeResolver) -> Option<BindType> {
        let result = LIBRARY.with(|lib| match lib.lookup(name)? {
            BuiltIn::Fn(f) => {
                let term = tr.type_to_term(lib.fn_type(f));
                Some(if f.is_constructor() {
                    BindType::Constructor(Term::Variable(term))
                } else {
                    BindType::Val(Term::Variable(term))
                })
            }
            BuiltIn::Record(r) => {
                if self
                    .exclude
                    .as_ref()
                    .is_some_and(|re| re.is_match(r.name()))
                {
                    return None;
                }
                let t = lib.structure_type(r)?;
                Some(BindType::Val(Term::Variable(tr.type_to_term(t))))
            }
        });
        if result.is_some() {
            return result;
        }
        self.parent.get(name, tr)
    }

    /// The basis binds many names, and none of them count here: this is
    /// the environment a shadowing binding shadows.
    fn binds(&self, name: &str) -> bool {
        self.parent.binds(name)
    }

    fn bind(&self, name: String, term: Term) -> Rc<dyn TypeEnv> {
        // Cannot mutate a FunTypeEnv. Create a SimpleTypeEnv with this
        // FunTypeEnv as its parent.
        SimpleTypeEnv::with_parent_and_binding(
            Rc::new(self.clone()),
            name,
            term,
        )
    }

    fn bind_all(&self, bindings: &[(String, Term)]) -> Rc<dyn TypeEnv> {
        // Cannot mutate a FunTypeEnv. Create a SimpleTypeEnv with this
        // FunTypeEnv as its parent.
        SimpleTypeEnv::with_parent_and_bindings(Rc::new(self.clone()), bindings)
    }

    fn builder(&self) -> TypeEnvBuilder {
        TypeEnvBuilder {
            env: Rc::new(self.clone()),
        }
    }
}

/// Empty type environment.
#[derive(Clone, Debug)]
pub struct EmptyTypeEnv;

/// Simple type environment backed by a HashMap,
/// delegating to a parent.
#[derive(Clone)]
pub struct SimpleTypeEnv {
    pub parent: Rc<dyn TypeEnv>,
    pub bindings: HashMap<String, Term>,
}

impl SimpleTypeEnv {
    /// Creates a new SimpleTypeEnv with a parent and a single binding.
    pub fn with_parent_and_binding(
        parent: Rc<dyn TypeEnv>,
        name: String,
        term: Term,
    ) -> Rc<dyn TypeEnv> {
        let mut bindings = HashMap::new();
        bindings.insert(name, term);
        Rc::new(SimpleTypeEnv { parent, bindings })
    }

    /// Creates a new SimpleTypeEnv with a parent and multiple bindings.
    pub fn with_parent_and_bindings(
        parent: Rc<dyn TypeEnv>,
        bindings: &[(String, Term)],
    ) -> Rc<dyn TypeEnv> {
        let binding_map = bindings.iter().cloned().collect();
        Rc::new(SimpleTypeEnv {
            parent,
            bindings: binding_map,
        })
    }
}

/// Type environment that marks some of its parent's names as
/// constructors: those of a datatype declared in a `let`, so that a
/// pattern that names one is a constructor pattern, not a variable.
#[derive(Clone)]
pub struct ConstructorTypeEnv {
    pub parent: Rc<dyn TypeEnv>,
    pub constructors: Vec<String>,
}

impl TypeEnv for ConstructorTypeEnv {
    fn get(&self, name: &str, t: &mut TypeResolver) -> Option<BindType> {
        match self.parent.get(name, t) {
            Some(BindType::Val(term))
                if self.constructors.iter().any(|c| c == name) =>
            {
                Some(BindType::Constructor(term))
            }
            other => other,
        }
    }

    fn binds(&self, name: &str) -> bool {
        self.parent.binds(name)
    }

    fn bind(&self, name: String, term: Term) -> Rc<dyn TypeEnv> {
        SimpleTypeEnv::with_parent_and_binding(
            Rc::new(self.clone()),
            name,
            term,
        )
    }

    fn bind_all(&self, bindings: &[(String, Term)]) -> Rc<dyn TypeEnv> {
        SimpleTypeEnv::with_parent_and_bindings(Rc::new(self.clone()), bindings)
    }

    fn builder(&self) -> TypeEnvBuilder {
        TypeEnvBuilder {
            env: Rc::new(self.clone()),
        }
    }
}

/// Simple type environment backed by a function from names to terms.
/// Delegates to a parent.
#[derive(Clone)]
pub struct FunTypeEnv {
    pub parent: Rc<dyn TypeEnv>,
    /// Built-in structures whose name matches are not in the
    /// environment; see the `excludeStructures` property.
    pub exclude: Option<Rc<Regex>>,
}

impl FunTypeEnv {
    /// Creates the environment of built-ins, without the structures whose
    /// name matches `exclude`.
    pub fn new(exclude: Option<Rc<Regex>>) -> Self {
        Self {
            parent: Rc::new(EmptyTypeEnv {}),
            exclude,
        }
    }
}

/// Type environment that binds one name to a *type scheme*, and delegates
/// everything else to a parent.
///
/// A scheme is a resolved term plus the variables that are generalized over
/// it. Each lookup instantiates the scheme: it copies the term, replacing
/// each generalized variable with a fresh one, so the name can be used at
/// several types (Hindley-Milner let-polymorphism).
#[derive(Clone)]
pub struct SchemeTypeEnv {
    pub parent: Rc<dyn TypeEnv>,
    pub name: String,
    pub term: Term,
    pub gen_vars: Vec<Var>,
    /// The overload constraints that the binding left unresolved and
    /// that constrain its generalized variables -- the predicates of its
    /// qualified type: each its overload's name, the term it constrains,
    /// and the candidate instances' types. Each lookup re-creates them
    /// on the instantiated variables, as a top-level qualified type's
    /// lookup does.
    pub predicates: Vec<(String, Term, Vec<Term>)>,
}

impl TypeEnv for SchemeTypeEnv {
    fn get(&self, name: &str, t: &mut TypeResolver) -> Option<BindType> {
        if name != self.name {
            return self.parent.get(name, t);
        }
        let fresh: HashMap<Var, Term> = self
            .gen_vars
            .iter()
            .map(|g| (*g, Term::Variable(t.variable())))
            .collect();
        for (overload, term, candidates) in &self.predicates {
            t.add_predicate_constraint(
                overload,
                &term.apply(&fresh),
                candidates,
            );
        }
        Some(BindType::Val(self.term.apply(&fresh)))
    }

    fn binds(&self, name: &str) -> bool {
        name == self.name || self.parent.binds(name)
    }

    fn bind(&self, name: String, term: Term) -> Rc<dyn TypeEnv> {
        SimpleTypeEnv::with_parent_and_binding(
            Rc::new(self.clone()),
            name,
            term,
        )
    }

    fn bind_all(&self, bindings: &[(String, Term)]) -> Rc<dyn TypeEnv> {
        SimpleTypeEnv::with_parent_and_bindings(Rc::new(self.clone()), bindings)
    }

    fn builder(&self) -> TypeEnvBuilder {
        TypeEnvBuilder {
            env: Rc::new(self.clone()),
        }
    }
}

/// Holds a type environment while it is mutated.
///
/// In the future, an implementation may consolidate environments.
pub struct TypeEnvBuilder {
    env: Rc<dyn TypeEnv>,
}

impl TypeEnvBuilder {
    pub fn push(&mut self, name: String, term: Term) {
        self.env = self.env.bind(name, term);
    }

    pub fn build(self) -> Rc<dyn TypeEnv> {
        self.env
    }
}

/// Identifier. A pattern that just consists of a name. It maps to
/// a `PatKind::Identifier` or `PatKind::As`.
///
/// The following declaration binds patterns `w`, `x`, `y`, and `z`:
///
/// ```sml
/// val (w, x) as y = (1, 2)
/// and z = 3
/// ```
#[derive(Clone, PartialEq, Debug)]
pub struct Id {
    pub name: String,
    pub ordinal: usize,
}

impl Id {
    pub fn new(name: &str, ordinal: usize) -> Self {
        Self {
            name: name.to_string(),
            ordinal,
        }
    }
}

/// Binding of a name to a type and a value.
///
/// Used in [crate::shell::kernel::Environment].
#[derive(Clone, PartialEq, Debug)]
pub struct Binding {
    pub id: Id,
    // pub term: Term,
    pub overload_id: Option<String>,
    pub value: Option<Val>,
}

impl Binding {
    pub(crate) fn of_name(name: &str) -> Self {
        Self::of_name_value(name, &None)
    }

    pub(crate) fn of_name_value(name: &str, value: &Option<Val>) -> Self {
        Binding {
            id: Id::new(name, 0),
            value: value.clone(),
            overload_id: None,
        }
    }
}

impl Display for Binding {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if let Some(ref v) = self.value {
            write!(f, "{}: {}", self.id.name, v)
        } else {
            write!(f, "{}: none", self.id.name)
        }
    }
}
