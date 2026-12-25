use std::cell::RefCell;

use super::suggestions::ImportableType;
use super::uses::{Meaning, Recorder};
use super::{HashMap, HashSet, Interface, LoadedModule, Symbol, Symbols, Warnings, s};
use crate::ModuleId;
use crate::diagnostic::ModuleSite;
use crate::modules::TypeBinding;

/// The names in scope in a module, and which of them its code has looked up.
pub(super) struct Scope {
    /// Reading this field directly doesn't count as a use.
    pub(super) names: Interface,
    /// The types that the module could import, and where each is.
    pub(super) importable_types: HashMap<Symbol, ImportableType>,
    used: RefCell<HashSet<Symbol>>,
    /// Present only when an editor asks what names mean.
    pub(super) recorder: Option<RefCell<Recorder>>,
}

impl Scope {
    pub(super) fn new(names: Interface, importable_types: HashMap<Symbol, ImportableType>) -> Self {
        Self {
            names,
            importable_types,
            used: RefCell::default(),
            recorder: None,
        }
    }

    pub(super) fn recording(mut self, recorder: Recorder) -> Self {
        self.recorder = Some(RefCell::new(recorder));
        self
    }

    pub(super) const fn is_recorded(&self) -> bool {
        self.recorder.is_some()
    }

    pub(super) fn record(&self, add: impl FnOnce(&mut Recorder)) {
        if let Some(recorder) = &self.recorder {
            add(&mut recorder.borrow_mut());
        }
    }

    pub(super) fn into_recorder(self) -> Option<Recorder> {
        self.recorder.map(RefCell::into_inner)
    }

    pub(super) fn use_value(&self, name: s::Name, spelling: Symbol) -> Option<Symbol> {
        self.used.borrow_mut().insert(spelling);
        let value = self.names.values.get(&spelling).copied()?;
        self.record(|recorder| recorder.name(name, Meaning::Value(value)));
        Some(value)
    }

    pub(super) fn use_type(&self, name: s::Name, spelling: Symbol) -> Option<&TypeBinding> {
        self.used.borrow_mut().insert(spelling);
        let binding = self.names.types.get(&spelling)?;
        self.record(|recorder| recorder.name(name, Meaning::Type(binding.canonical)));
        Some(binding)
    }

    /// Returns the type called `name`, for the error that it has no constructor
    /// with that name.
    ///
    /// Returns `None` for an alias. It names a structural type, and that type
    /// can have a tag with the same name, as in `Bad = [Bad(Nat)]`.
    pub(super) fn use_data(&self, name: s::Name, spelling: Symbol) -> Option<&TypeBinding> {
        self.used.borrow_mut().insert(spelling);
        let binding = self.names.types.get(&spelling)?;
        if binding.is_alias() {
            return None;
        }
        self.record(|recorder| recorder.name(name, Meaning::Type(binding.canonical)));
        Some(binding)
    }

    pub(super) fn use_constructors(&self, spelling: Symbol) -> Option<&[Symbol]> {
        self.used.borrow_mut().insert(spelling);
        self.names.constructors.get(&spelling).map(Vec::as_slice)
    }

    pub(super) fn mark_used(&self, names: impl Iterator<Item = Symbol>) {
        self.used.borrow_mut().extend(names);
    }

    /// Warns of unused imports. Exporting a name counts as a use. Importing a
    /// whole module of the same package does too, because that is how the
    /// module's expectations come to run.
    pub(super) fn warn_of_unused_imports(
        &self,
        module: &LoadedModule,
        package: &[ModuleId],
        source: &str,
        symbols: &Symbols,
        warnings: &mut Warnings,
    ) {
        let tree = &module.syntax.tree;
        let mut warn = |name: s::Name, provides| {
            let at = ModuleSite {
                module: module.id,
                span: name.0,
            };
            let name = name.text(source).to_owned();
            warnings.add_unused_import(at, name, provides);
        };
        for item in &module.syntax.items {
            let s::Item::Import(import) = item else {
                continue;
            };
            match import.imported {
                s::Imported::Names(exposures) => {
                    for exposure in &tree[exposures] {
                        let local = symbols.find(exposure.local.text(source));
                        let local = local.expect("loading interns imported names");
                        if !self.is_used(local, exposure.constructors, &module.public) {
                            let binding = self.names.types.get(&local);
                            warn(exposure.local, binding.map(|binding| binding.canonical));
                        }
                    }
                }
                s::Imported::Module => {
                    let name = *tree[import.path].last().expect("an import names a module");
                    let local = symbols.find(name.text(source));
                    let local = local.expect("loading interns imported names");
                    if !package.contains(&self.names.modules[&local])
                        && !module.public.modules.contains_key(&local)
                    {
                        warn(name, None);
                    }
                }
            }
        }
    }

    fn is_used(&self, local: Symbol, with_constructors: bool, public: &Interface) -> bool {
        let used = self.used.borrow();
        let is_constructor_used = || {
            let binding = self.names.types.get(&local);
            binding
                .is_some_and(|binding| binding.constructors.keys().any(|name| used.contains(name)))
        };
        used.contains(&local)
            || public.values.contains_key(&local)
            || public.types.contains_key(&local)
            || (with_constructors && is_constructor_used())
    }
}
