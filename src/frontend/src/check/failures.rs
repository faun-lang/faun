//! [`Failures`] decides which definitions an earlier error leaves unchecked,
//! and which errors to leave out, so that one mistake is reported once.
//!
//! An unsigned definition that fails has no type, so what uses it is skipped.
//! One that checks may still contain the mistake, and then every use of it can
//! fail, so two errors are never reported that share one. A signature tells the
//! two sides apart, so what uses a signed definition is always checked.
//!
//! This leaves out some independent errors. The reader meets those on the next
//! run, but cannot fix an error that follows from another.

use super::{
    HashMap, HashSet, ModuleSite, PassError, PassErrors, PendingMethod, Symbol, UnsignedMethod, n,
    names_used,
};
use crate::Symbols;

pub(super) struct Failures<'a> {
    definitions: &'a HashMap<Symbol, &'a n::Function>,
    methods: &'a HashMap<Symbol, Vec<UnsignedMethod>>,
    symbols: &'a Symbols,
    /// The unsigned definitions whose types are inferred.
    typed: HashSet<Symbol>,
    /// The unsigned definitions that failed or use one that did.
    broken: HashSet<Symbol>,
    /// The typed definitions that a failed one uses, directly or not.
    suspects: HashSet<Symbol>,
    /// A member derived from a signature shares the signature's site.
    signatures: HashSet<ModuleSite>,
    errors: PassErrors,
    /// These may follow from a bound on a method that has no type.
    doubtful: PassErrors,
}

impl<'a> Failures<'a> {
    pub(super) fn new(
        definitions: &'a HashMap<Symbol, &'a n::Function>,
        methods: &'a HashMap<Symbol, Vec<UnsignedMethod>>,
        symbols: &'a Symbols,
    ) -> Self {
        Self {
            definitions,
            methods,
            symbols,
            typed: HashSet::default(),
            broken: HashSet::default(),
            suspects: HashSet::default(),
            signatures: HashSet::default(),
            errors: PassErrors::default(),
            doubtful: PassErrors::default(),
        }
    }

    pub(super) fn add_typed(&mut self, component: &[Symbol]) {
        self.typed.extend(component);
    }

    pub(super) fn add_broken(&mut self, component: &[Symbol]) {
        self.broken.extend(component);
    }

    pub(super) fn add_signature(&mut self, site: ModuleSite) {
        self.signatures.insert(site);
    }

    pub(super) fn has_signature(&self, site: ModuleSite) -> bool {
        self.signatures.contains(&site)
    }

    pub(super) fn uses_broken(&self, function: &n::Function) -> bool {
        !self.broken.is_empty()
            && names_used(function, self.methods, self.symbols)
                .any(|name| self.broken.contains(&name))
    }

    /// A definition requires the methods in the bounds of those it uses, which
    /// its own text does not name.
    pub(super) fn requires_broken(&self, required: &[PendingMethod]) -> bool {
        !self.broken.is_empty()
            && self
                .methods_required(required)
                .any(|method| self.broken.contains(&method))
    }

    /// Add the error of functions checked together.
    pub(super) fn add(
        &mut self,
        error: PassError,
        functions: &[&n::Function],
        required: &[PendingMethod],
    ) {
        let reached = self.typed_reached(functions, required);
        let is_explained = !self.suspects.is_disjoint(&reached);
        self.suspects.extend(reached);
        if is_explained {
            return;
        }
        let is_doubtful = self.methods_required(required).any(|method| {
            !self.typed.contains(&method) && functions.iter().all(|it| it.name != method)
        });
        if is_doubtful {
            self.doubtful.add(error);
        } else {
            self.errors.add(error);
        }
    }

    fn typed_reached(
        &self,
        functions: &[&n::Function],
        required: &[PendingMethod],
    ) -> HashSet<Symbol> {
        let mut reached = HashSet::default();
        let mut waiting: Vec<_> = self.methods_required(required).collect();
        for function in functions {
            waiting.extend(names_used(function, self.methods, self.symbols));
        }
        while let Some(name) = waiting.pop() {
            if self.typed.contains(&name) && reached.insert(name) {
                let function = self.definitions[&name];
                waiting.extend(names_used(function, self.methods, self.symbols));
            }
        }
        reached
    }

    fn methods_required(&self, required: &[PendingMethod]) -> impl Iterator<Item = Symbol> {
        required
            .iter()
            .filter_map(|pending| self.methods.get(&pending.name))
            .flatten()
            .map(|method| method.name)
    }

    /// Reports the doubtful errors only if there are no others.
    pub(super) fn finish(self) -> Result<(), PassErrors> {
        self.errors.finish()?;
        self.doubtful.finish()
    }
}
