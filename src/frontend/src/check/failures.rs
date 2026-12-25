//! Decides which definitions to skip after an error, and which errors to leave
//! out, so that one mistake is reported once.
//!
//! A definition without a signature that fails has no type, so the definitions
//! that use it are skipped. One that passes may still contain the mistake, and
//! then every use of it can fail. If two errors could come from the same
//! definition without a signature, only the first is reported. A signature
//! shows which side is wrong, so a definition that only uses signed ones is
//! always checked.
//!
//! This leaves out some independent errors, which the next run reports.
//! Reporting an error that follows from another would be worse, because the
//! reader can't fix it.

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
    /// The sites of signatures with an error. A member derived from a signature
    /// has the same site, and its error isn't reported again.
    signatures: HashSet<ModuleSite>,
    errors: PassErrors,
    /// Errors that may follow from a bound on a method that has no type.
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

    /// Returns whether one of the methods in `required` is broken. A definition
    /// requires the methods in the bounds of the definitions it uses, and its
    /// own code doesn't name them.
    pub(super) fn requires_broken(&self, required: &[PendingMethod]) -> bool {
        !self.broken.is_empty()
            && self
                .methods_required(required)
                .any(|method| self.broken.contains(&method))
    }

    /// Adds the error of functions that were checked together, unless an
    /// earlier error may have the same cause.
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
