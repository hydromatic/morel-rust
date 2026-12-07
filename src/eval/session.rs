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

use crate::compile::core::Decl;
use crate::compile::core::{Expr as CoreExpr, Pat as CorePat};
use crate::compile::inliner::Env;
use crate::compile::library;
use crate::compile::library::{
    BuiltInFunction, built_in_datatype_constructors,
};
use crate::compile::type_env::{
    BindType, FunTypeEnv, SimpleTypeEnv, TypeEnv, TypeEnvBuilder,
};
use crate::compile::type_resolver::{
    BindingKind, CheckPredicates, Resolved, TypeResolver,
};
use crate::compile::types::{Checks, Type, displace, shadow_name};
use crate::eval::big_int::BigInt;
use crate::eval::code::Code;
use crate::eval::color_scheme;
use crate::eval::file::{self, File, TypedValue};
use crate::eval::val::Val;
use crate::shell::error::Error;
use crate::shell::prop::{Configurable, Output, Prop, PropVal};
use crate::syntax::ast::Statement;
use crate::unify::unifier::Term;
use regex::Regex;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::Arc;

/// Shell implementation for use within scripts.
pub struct Session {
    pub config: Config,
    /// The plan of the previous command.
    pub code: Option<Arc<Code>>,
    /// Core declaration of the previous command, before inlining. Used by
    /// `Sys.planEx` to show the plan at the start of the optimizer.
    pub pre_inline_decl: Option<Decl>,
    /// Core declaration of the previous command, after inlining. Used by
    /// `Sys.planEx` to show the plan after all optimization passes.
    pub post_inline_decl: Option<Decl>,
    /// The accumulated type environment (bindings from previous statements).
    pub type_env: Rc<dyn TypeEnv>,
    /// The built-in structures that the environment excludes: those whose
    /// name matches the `excludeStructures` property as it was when the
    /// environment was last cleared (as in morel-java, setting the
    /// property takes effect at the next `Sys.clearEnv`).
    pub excluded_structures: Option<Rc<Regex>>,
    /// Accumulated type bindings from all statements. When a name is
    /// redefined, HashMap::insert naturally overwrites the old binding.
    /// The bool indicates whether this is a constructor (true) or a
    /// regular value (false).
    pub type_bindings: HashMap<String, (Type, bool)>,
    /// Accumulated type aliases from `type` and `datatype` declarations
    /// across all statements. Each new `TypeResolver` is seeded with
    /// this map so that aliases defined in one statement are visible in
    /// later ones.
    pub type_aliases: HashMap<String, Type>,
    /// The conditions of every checked type declared so far, keyed by
    /// name. Each new `TypeResolver` is seeded with this map, so that a
    /// type declared in one statement is still checked in later ones.
    pub type_checks: HashMap<String, Checks>,
    /// The compiled conditions of checked types; see
    /// [`crate::compile::type_resolver::TypeMap::check_predicates`].
    /// Shared with each statement's type map, so that a condition
    /// compiled where its type was declared is found where a check is
    /// inserted.
    pub check_predicates: Rc<RefCell<CheckPredicates>>,
    /// Number of parameters of each type alias; see
    /// [`TypeResolver::alias_arities`].
    pub alias_arities: HashMap<String, usize>,
    /// Accumulated constructor sets from `datatype` declarations.
    /// Each new `TypeMap` is seeded with this map so that the match
    /// coverage checker knows the constructor set of previously
    /// declared datatypes.
    pub datatype_constructors: HashMap<String, Vec<String>>,
    /// Accumulated parameter counts (arities) of user-declared
    /// datatypes. Seeded into each new `TypeResolver` so that
    /// `(t1, …, tn) name` is arity-checked even when the datatype
    /// was declared in a prior statement. Built-in arities are not
    /// kept here — they live as strum properties on
    /// `library::BuiltInDatatype` / `library::BuiltInEqtype`.
    pub user_datatype_arities: HashMap<String, usize>,
    /// Constructor argument types accumulated across statements.
    /// Used by the pretty printer to format record arguments.
    pub constructor_arg_types: HashMap<String, Type>,
    /// Accumulated overload instance types. Maps overloaded name
    /// to a list of instance types (one per `val inst` declaration).
    pub overloads: HashMap<String, Vec<Type>>,
    /// Core function bodies of single-arm `fn p => body` value
    /// bindings from earlier statements. Lets predicate inversion
    /// inline a function declared in a previous shell statement.
    pub fn_bindings: HashMap<String, (CorePat, CoreExpr)>,
    /// Pre-expander variant of [`Self::fn_bindings`]. Recursive
    /// predicate inversion reads bodies from this map so the
    /// original step predicates are still visible as conjuncts of
    /// the inner `where`.
    pub rec_fn_bindings: HashMap<String, (CorePat, CoreExpr)>,
    /// Cached inliner `Env` populated with all built-in functions
    /// and structures. Built lazily on first access and reused
    /// across statements; each statement clones it and layers
    /// session bindings on top.
    base_env: OnceCell<Env>,
    /// Per-session root [`File`] for the `Sys.file` built-in. Lazily
    /// initialised on first access from the `directory` property so
    /// every reference to `file` within a session shares the same
    /// `Rc<File>` and any progressive expansion accumulates there.
    /// Reset when the `directory` property is set (so a script can
    /// repoint the file root mid-session).
    file_root: RefCell<Option<Rc<File>>>,
    /// How many times `Test.tick` has been called since `Test.zeroTicks`;
    /// for tests of how often an expression is evaluated. `None` until
    /// `Test.zeroTicks` is called.
    pub ticks: Cell<Option<i32>>,
}

// static SESSION_COUNTER: std::sync::atomic::AtomicUsize =
//     std::sync::atomic::AtomicUsize::new(0);

impl Default for Session {
    fn default() -> Self {
        Self::new()
    }
}

impl Session {
    /// Creates a session.
    pub fn new() -> Self {
        // Initialize type environment with built-in functions
        let config = Config::default();
        let excluded_structures = exclude_regex(
            config.exclude_structures.as_ref().map(|s| s.as_str()),
        );
        let type_env = FunTypeEnv::new(excluded_structures.clone());
        // Seed built-in overloads for functions with both list and
        // bag forms (e.g. List.only / Bag.only, both global as "only").
        let mut overloads: HashMap<String, Vec<Type>> = HashMap::new();
        for f in &[BuiltInFunction::ListOnly, BuiltInFunction::BagOnly] {
            let name = f.overloaded_name().unwrap_or_else(|| f.name());
            overloads
                .entry(name.to_string())
                .or_default()
                .push((*f.get_type()).clone());
        }
        // And for the aggregates with a variant for each type of element
        // and kind of collection, such as `avg`, in their order.
        for (name, types) in library::aggregate_overloads() {
            overloads.insert(name.to_string(), types);
        }
        // Seed the datatype constructor map with the built-in datatypes
        // (`bool`, `either`, `list`, `option`, `order`, ...); user-
        // declared datatypes are added incrementally as their
        // declarations are resolved.
        let datatype_constructors = built_in_datatype_constructors();
        Session {
            config,
            code: None,
            pre_inline_decl: None,
            post_inline_decl: None,
            type_env: Rc::new(type_env) as Rc<dyn TypeEnv>,
            excluded_structures,
            type_bindings: HashMap::new(),
            type_aliases: HashMap::new(),
            type_checks: HashMap::new(),
            check_predicates: Rc::new(RefCell::new(HashMap::new())),
            alias_arities: HashMap::new(),
            datatype_constructors,
            user_datatype_arities: HashMap::new(),
            constructor_arg_types: HashMap::new(),
            overloads,
            fn_bindings: HashMap::new(),
            rec_fn_bindings: HashMap::new(),
            base_env: OnceCell::new(),
            file_root: RefCell::new(None),
            ticks: Cell::new(None),
        }
    }

    /// Returns the session's root [`File`], creating it on first
    /// access from the `directory` property (or `.` when unset).
    /// Cached so subsequent calls return the same `Rc<File>`,
    /// preserving any expansion that has happened so far.
    pub fn file(&self) -> Rc<File> {
        if let Some(rc) = self.file_root.borrow().as_ref() {
            return Rc::clone(rc);
        }
        let rc = file::session_file(self);
        *self.file_root.borrow_mut() = Some(Rc::clone(&rc));
        rc
    }

    /// Returns the color scheme in effect for syntax highlighting: the
    /// `colorScheme` property if it names a built-in scheme, otherwise the
    /// scheme deduced from the terminal's background (the `terminalBackground`
    /// property). Shared by the shell's highlighter and
    /// `Sys.deduceColorScheme`.
    pub fn color_scheme(&self) -> &'static color_scheme::ColorScheme {
        color_scheme::resolve(
            self.config.color_scheme.as_deref().map(String::as_str),
            self.config
                .terminal_background
                .as_deref()
                .map(String::as_str),
        )
    }

    /// Returns the cached inliner `Env` populated with all built-in
    /// functions and structures. Built lazily on first call and
    /// reused thereafter; callers clone it before layering
    /// session-local bindings.
    pub fn base_env(&self) -> &Env {
        self.base_env.get_or_init(|| {
            let mut map: BTreeMap<&str, (Type, Option<Val>)> = BTreeMap::new();
            library::populate_env(&mut map);
            Env::empty().multi(&map)
        })
    }

    /// Deduces a statement's type. The statement is represented by an AST node.
    /// `runtime_bindings` is the map of top-level user val bindings from prior
    /// statements (`Shell::environment.bindings`). The wrapper env uses it to
    /// project runtime [`Val::File`] values into [`TypedValue`] registrations
    /// for the resolver's progressive-widening hook.
    pub fn deduce_type_inner(
        &mut self,
        node: &Statement,
        runtime_bindings: &HashMap<String, Val>,
    ) -> Result<Resolved, Error> {
        let mut type_resolver = TypeResolver::new();
        type_resolver.match_coverage_enabled =
            self.config.match_coverage_enabled.unwrap_or(true);
        // Seed with type aliases accumulated from previous statements,
        // so that 'type myInt = int' in one statement and 'val x: myInt = 5'
        // in the next can both refer to the alias.
        type_resolver.type_aliases = self.type_aliases.clone();
        type_resolver.type_checks = self.type_checks.clone();
        type_resolver.check_predicates = Rc::clone(&self.check_predicates);
        type_resolver.user_bindings =
            self.type_bindings.keys().cloned().collect();
        type_resolver.alias_arities = self.alias_arities.clone();
        // Same for user-declared datatype arities (built-ins live
        // in `library`, queried on demand).
        type_resolver.user_datatype_arities =
            self.user_datatype_arities.clone();
        type_resolver.prior_datatype_constructors =
            self.datatype_constructors.clone();
        type_resolver.prior_constructor_arg_types =
            self.constructor_arg_types.clone();
        type_resolver.seed_overloads = self.overloads.clone();

        // Use the accumulated type environment from previous statements,
        // wrapped in a session-aware layer that resolves the `file`
        // identifier against the session's progressive root file and
        // promotes any prior `Val::File` runtime binding to a
        // `TypedValue` registration for the resolver's progressive
        // widening hook.
        let env = SessionAwareEnv {
            parent: Rc::clone(&self.type_env),
            file: self.file(),
            runtime_bindings: runtime_bindings.clone(),
        };
        let resolved = type_resolver.deduce_type(&env, node)?;
        let new_overloads = std::mem::take(&mut type_resolver.new_overloads);
        // An `over` declares a new overload, which has none of the
        // instances of an earlier overload of the same name.
        for name in &type_resolver.over_decls {
            self.overloads.remove(name);
        }

        // Capture new overload instances: convert candidate Vars
        // to Types using the resolved type_map.
        for (name, vars) in &new_overloads {
            let mut types = Vec::new();
            for v in vars {
                if let Some(t) = resolved.type_map.var_to_type(v) {
                    types.push(t);
                }
            }
            if !types.is_empty() {
                self.overloads
                    .entry(name.clone())
                    .or_default()
                    .extend(types);
            }
        }

        // Capture any new aliases introduced by this statement.
        for (name, t) in &type_resolver.type_aliases {
            self.type_aliases.insert(name.clone(), t.clone());
        }
        for (name, checks) in &type_resolver.type_checks {
            self.type_checks.insert(name.clone(), checks.clone());
        }
        for (name, arity) in &type_resolver.alias_arities {
            self.alias_arities.insert(name.clone(), *arity);
        }

        // Capture any new (or redeclared) user datatype arities.
        for (name, arity) in &type_resolver.user_datatype_arities {
            self.user_datatype_arities.insert(name.clone(), *arity);
        }

        // A declaration that takes over a name a datatype holds displaces
        // it. The datatype survives -- its constructors still belong to
        // it, and its values still have it -- but its name now belongs to
        // something else, so it is displayed '?.d', as Standard ML
        // displays it.
        let displaced: Vec<String> = self
            .datatype_constructors
            .keys()
            .filter(|name| {
                // A datatype declared in a `let` displaces nothing, as it
                // is out of scope after the statement.
                if resolved
                    .type_map
                    .local_datatype_constructors
                    .contains_key(*name)
                {
                    return false;
                }
                // Redeclared as a datatype, with different constructors.
                let redeclared = resolved
                    .type_map
                    .datatype_constructors
                    .get(*name)
                    .is_some_and(|cons| {
                        Some(cons) != self.datatype_constructors.get(*name)
                    });
                // Or the name now means an alias. A datatype registers
                // its own name as an alias for itself, which is not one.
                let aliased = match type_resolver.type_aliases.get(*name) {
                    Some(Type::Data(n, _)) => n != *name,
                    Some(_) => true,
                    None => false,
                };
                redeclared || aliased
            })
            .cloned()
            .collect();
        for name in &displaced {
            if let Some(cons) = self.datatype_constructors.get(name).cloned() {
                self.datatype_constructors.insert(shadow_name(name), cons);
            }
            for (type_, _) in self.type_bindings.values_mut() {
                *type_ = displace(type_, name);
            }
            // The name no longer names a datatype, so nothing later
            // should displace it again.
            if !resolved.type_map.datatype_constructors.contains_key(name) {
                self.datatype_constructors.remove(name);
            }
        }
        if !displaced.is_empty() {
            // A `type` declaration binds no value, so nothing else would
            // rebuild the environment the rewritten types live in.
            self.rebuild_type_env();
        }

        // Capture any new constructor sets from datatype declarations.
        for (name, cons) in &resolved.type_map.datatype_constructors {
            if !resolved
                .type_map
                .local_datatype_constructors
                .contains_key(name)
            {
                self.datatype_constructors
                    .insert(name.clone(), cons.clone());
            }
        }
        for (name, t) in &resolved.type_map.constructor_arg_types {
            self.constructor_arg_types.insert(name.clone(), t.clone());
        }

        Ok(resolved)
    }

    /// Commits the bindings from a resolved statement into the
    /// persistent type environment. Call this AFTER evaluating the
    /// statement, so that `Sys.env()` during evaluation does not
    /// see the current statement's own bindings (e.g. `it`).
    pub fn commit_bindings(&mut self, resolved: &Resolved) {
        let mut has_new_bindings = false;
        for binding in &resolved.bindings {
            if binding.kind == BindingKind::Val
                || binding.kind == BindingKind::Constructor
            {
                let is_con = binding.kind == BindingKind::Constructor;
                self.type_bindings.insert(
                    binding.name.clone(),
                    (binding.resolved_type.clone(), is_con),
                );
                has_new_bindings = true;
            }
        }

        // Rebuild the type environment if there are new bindings.
        // We keep the FunTypeEnv (built-ins) as the base and create a single
        // ResolvedTypeEnv with all accumulated bindings.
        if has_new_bindings {
            self.rebuild_type_env();
        }
    }

    /// Binds a name to a type, as a statement that declares a value of
    /// that type would. [`crate::shell::Kernel::bind_data_set`] binds
    /// the value.
    // Used by the script tests, which bind data sets; the binary does not.
    #[allow(dead_code)]
    pub fn bind_type(&mut self, name: &str, type_: Type) {
        self.type_bindings.insert(name.to_string(), (type_, false));
        self.rebuild_type_env();
    }

    /// Clears the environment: forgets the bindings of previous
    /// statements, and excludes the built-in structures that the
    /// `excludeStructures` property now names.
    pub fn clear_env(&mut self) {
        self.type_bindings.clear();
        self.fn_bindings.clear();
        self.rec_fn_bindings.clear();
        self.excluded_structures = exclude_regex(
            self.config.exclude_structures.as_ref().map(|s| s.as_str()),
        );
        self.type_env =
            Rc::new(FunTypeEnv::new(self.excluded_structures.clone()))
                as Rc<dyn TypeEnv>;
    }

    /// Rebuilds the type environment from the accumulated bindings,
    /// keeping the built-ins as the base.
    fn rebuild_type_env(&mut self) {
        let fun_type_env = FunTypeEnv::new(self.excluded_structures.clone());
        self.type_env = Rc::new(ResolvedTypeEnv {
            parent: Rc::new(fun_type_env) as Rc<dyn TypeEnv>,
            bindings: self.type_bindings.clone(),
        }) as Rc<dyn TypeEnv>;
    }
}

/// Configuration of a [Session].
pub struct Config {
    /// Values assigned by `Sys.set`, keyed by property. Every property
    /// that `Sys.set` accepts is recorded here, including the ones whose
    /// value is mirrored into a field below (or into the shell's own
    /// [crate::shell::config::Config]) for the code that reads them.
    /// `Sys.show` and `Sys.showAll` read this map, so that they report
    /// what was set rather than the property's default.
    pub props: HashMap<Prop, Option<PropVal>>,

    pub color_scheme: Option<Rc<String>>,
    pub directory: Option<Rc<PathBuf>>,
    pub exclude_structures: Option<Rc<String>>,
    pub hybrid: Option<bool>,
    pub inline_pass_count: Option<i32>,
    pub now: Option<Rc<String>>,
    pub match_coverage_enabled: Option<bool>,
    pub range_max_length: Option<Rc<BigInt>>,
    pub output: Option<Output>,
    pub script_directory: Option<Rc<PathBuf>>,
    pub string_fold: Option<i32>,
    pub terminal_background: Option<Rc<String>>,
    pub time_zone: Option<Rc<String>>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            props: HashMap::new(),
            color_scheme: None,
            directory: None,
            exclude_structures: Some(Rc::new(String::from("^Test$"))),
            hybrid: Some(false),
            inline_pass_count: Some(5),
            now: None,
            output: Some(Output::Classic),
            range_max_length: Some(Rc::new(BigInt::from_u128((1 << 24) - 1))),
            match_coverage_enabled: None,
            script_directory: None,
            string_fold: None,
            terminal_background: None,
            time_zone: None,
        }
    }
}

impl Config {
    /// Returns what `Sys.set` assigned to `prop`: `Some(None)` if it
    /// assigned NONE, and `None` if the property has not been set (or has
    /// since been unset). The two are not the same: NONE is a value that
    /// a property of option type may hold, where being unset means the
    /// property falls back to its default.
    pub fn assigned(&self, prop: Prop) -> Option<&Option<PropVal>> {
        self.props.get(&prop)
    }

    /// Returns the value of `prop` as `Sys.show` reports it: the value
    /// that `Sys.set` assigned, else the property's default value, else
    /// `None`, which `Sys.show` writes as NONE.
    pub fn shown(&self, prop: Prop) -> Option<PropVal> {
        if let Some(val) = self.assigned(prop) {
            return val.clone();
        }
        if let Some(val) = self.get_optional(prop) {
            return Some(val);
        }
        prop.maybe_default_value()
    }

    /// Returns the value of an optional (non-required) property, or `None`
    /// if it has not been set.
    pub fn get_optional(&self, prop: Prop) -> Option<PropVal> {
        match prop {
            Prop::ColorScheme => self.color_scheme.clone().map(PropVal::String),
            Prop::Now => self.now.clone().map(PropVal::String),
            Prop::StringFold => self.string_fold.map(PropVal::Int),
            Prop::TerminalBackground => {
                self.terminal_background.clone().map(PropVal::String)
            }
            Prop::TimeZone => self.time_zone.clone().map(PropVal::String),
            _ => None,
        }
    }
}

impl Configurable for Config {
    fn set(&mut self, prop: Prop, val: &PropVal) {
        match (prop, val) {
            // lint: sort until '#}' where '##\('
            (Prop::ColorScheme, PropVal::String(s)) => {
                self.color_scheme = Some(s.clone());
            }
            (Prop::Directory, PropVal::PathBuf(b)) => {
                self.directory = Some(b.clone());
            }
            (Prop::Hybrid, PropVal::Bool(b)) => {
                self.hybrid = Some(*b);
            }
            (Prop::InlinePassCount, PropVal::Int(i)) => {
                self.inline_pass_count = Some(*i);
            }
            (Prop::MatchCoverageEnabled, PropVal::Bool(b)) => {
                self.match_coverage_enabled = Some(*b);
            }
            (Prop::Now, PropVal::String(s)) => {
                self.now = Some(s.clone());
            }
            (Prop::Output, PropVal::Output(x)) => {
                self.output = Some(*x);
            }
            (Prop::RangeMaxLength, PropVal::BigInt(i)) => {
                self.range_max_length = Some(i.clone());
            }
            (Prop::ScriptDirectory, PropVal::PathBuf(b)) => {
                self.script_directory = Some(b.clone());
            }
            (Prop::TerminalBackground, PropVal::String(s)) => {
                self.terminal_background = Some(s.clone());
            }
            (Prop::TimeZone, PropVal::String(s)) => {
                self.time_zone = Some(s.clone());
            }
            _ => todo!(),
        }
    }

    fn get(&self, prop: Prop) -> PropVal {
        match prop {
            // lint: sort until '#}' where '##Prop::'
            Prop::Directory => {
                if let Some(b) = &self.directory {
                    PropVal::PathBuf(b.clone())
                } else {
                    prop.default_value()
                }
            }
            Prop::Hybrid => {
                if let Some(b) = self.hybrid {
                    PropVal::Bool(b)
                } else {
                    prop.default_value()
                }
            }
            Prop::InlinePassCount => {
                if let Some(i) = self.inline_pass_count {
                    PropVal::Int(i)
                } else {
                    prop.default_value()
                }
            }
            Prop::MatchCoverageEnabled => {
                if let Some(b) = self.match_coverage_enabled {
                    PropVal::Bool(b)
                } else {
                    prop.default_value()
                }
            }
            Prop::Output => {
                if let Some(o) = &self.output {
                    PropVal::Output(*o)
                } else {
                    prop.default_value()
                }
            }
            Prop::RangeMaxLength => {
                if let Some(i) = &self.range_max_length {
                    PropVal::BigInt(i.clone())
                } else {
                    prop.default_value()
                }
            }
            Prop::ScriptDirectory => {
                if let Some(b) = &self.script_directory {
                    PropVal::PathBuf(b.clone())
                } else {
                    prop.default_value()
                }
            }
            // For read-only properties and properties not stored in this
            // Config, return the default value.
            _ => prop.default_value(),
        }
    }
}

/// Type environment that stores resolved types from previous statements
/// and converts them to terms on-demand.
pub struct ResolvedTypeEnv {
    pub parent: Rc<dyn TypeEnv>,
    /// `(type, is_constructor)`.
    pub bindings: HashMap<String, (Type, bool)>,
}

impl TypeEnv for ResolvedTypeEnv {
    fn get(&self, name: &str, t: &mut TypeResolver) -> Option<BindType> {
        if let Some((type_, is_con)) = self.bindings.get(name) {
            let term = t.type_to_term(type_);
            let term = Term::Variable(term);
            Some(if *is_con {
                BindType::Constructor(term)
            } else {
                BindType::Val(term)
            })
        } else {
            self.parent.get(name, t)
        }
    }

    /// A name a previous statement bound is the program's, so it
    /// shadows a built-in of the same name.
    fn binds(&self, name: &str) -> bool {
        self.bindings.contains_key(name) || self.parent.binds(name)
    }

    fn bind(&self, name: String, term: Term) -> Rc<dyn TypeEnv> {
        // We can't directly store a Term, so just create a new SimpleTypeEnv.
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
        // We need to return a builder based on THIS environment, not the
        // parent. Since we can't directly create a TypeEnvBuilder (private
        // field), we create an empty SimpleTypeEnv with self as parent, then
        // get its builder.
        let self_rc: Rc<dyn TypeEnv> = Rc::new(self.clone());
        Rc::new(SimpleTypeEnv {
            parent: self_rc,
            bindings: HashMap::new(),
        })
        .builder()
    }
}

impl Clone for ResolvedTypeEnv {
    fn clone(&self) -> Self {
        ResolvedTypeEnv {
            parent: self.parent.clone(),
            bindings: self.bindings.clone(),
        }
    }
}

/// Type environment that intercepts the `file` identifier and binds
/// it to the type of the session's [`File`]. Wraps a regular parent
/// env so all other names fall through. Created fresh per
/// [`Session::deduce_type_inner`] call so the `file` type reflects
/// whatever expansion has happened during this round.
pub struct SessionAwareEnv {
    pub parent: Rc<dyn TypeEnv>,
    pub file: Rc<File>,
    /// Snapshot of [`crate::shell::kernel::Environment::bindings`] at
    /// the moment this env was built. Used to discover that a name
    /// from a previous statement is bound to a `Val::File`, which we
    /// then re-register as a [`TypedValue`] for the field-selector
    /// action's widening hook.
    pub runtime_bindings: HashMap<String, Val>,
}

impl TypeEnv for SessionAwareEnv {
    fn get(&self, name: &str, tr: &mut TypeResolver) -> Option<BindType> {
        if name == "file" {
            // Make sure the root is expanded so its type lists its
            // children (the first layer of progressive widening).
            self.file.expand();
            let v = tr.type_to_term(&self.file.type_());
            // Register the File as the TypedValue behind this var,
            // so the field-selector action can call discover_field
            // on it when a missing field is requested.
            tr.typed_values
                .borrow_mut()
                .insert(v, Rc::clone(&self.file) as Rc<dyn file::TypedValue>);
            return Some(BindType::Val(Term::Variable(v)));
        }
        // If a prior statement's val binding evaluated to a
        // `Val::File`, use the file's *current* type (which reflects
        // any expansion that's happened since the binding was
        // resolved) rather than the type that was frozen at binding
        // time. Also register the file as a [`TypedValue`] for the
        // field-selector action's progressive widening hook.
        if let Some(Val::File(f)) = self.runtime_bindings.get(name) {
            f.expand();
            let v = tr.type_to_term(&f.type_());
            tr.typed_values
                .borrow_mut()
                .insert(v, Rc::clone(f) as Rc<dyn file::TypedValue>);
            return Some(BindType::Val(Term::Variable(v)));
        }
        self.parent.get(name, tr)
    }

    /// `file` is this environment's own, as are the names a previous
    /// statement bound to one.
    fn binds(&self, name: &str) -> bool {
        name == "file"
            || self.runtime_bindings.contains_key(name)
            || self.parent.binds(name)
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
        let self_rc: Rc<dyn TypeEnv> = Rc::new(self.clone());
        Rc::new(SimpleTypeEnv {
            parent: self_rc,
            bindings: HashMap::new(),
        })
        .builder()
    }
}

impl Clone for SessionAwareEnv {
    fn clone(&self) -> Self {
        SessionAwareEnv {
            parent: self.parent.clone(),
            file: Rc::clone(&self.file),
            runtime_bindings: self.runtime_bindings.clone(),
        }
    }
}

/// Compiles the value of the `excludeStructures` property, a regular
/// expression that a structure's whole name must match, as in Java. An
/// empty or invalid expression excludes nothing.
pub fn exclude_regex(pattern: Option<&str>) -> Option<Rc<Regex>> {
    let pattern = pattern.filter(|p| !p.is_empty())?;
    Regex::new(&format!("^(?:{pattern})$")).ok().map(Rc::new)
}
