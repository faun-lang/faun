use std::cell::RefCell;

use super::{HashMap, HashSet, Interface, LoadedModule, Symbol, Symbols, Warning, Warnings, s};
use crate::ModuleId;
use crate::diagnostic::ModuleSite;
use crate::modules::TypeBinding;

/// The names a module sees, and which of them its code looked up.
pub(super) struct Scope {
    /// Read directly, these do not count as a use.
    pub(super) names: Interface,
    /// The types that the module could import, with where each is.
    pub(super) importable_types: HashMap<Symbol, String>,
    used: RefCell<HashSet<Symbol>>,
}

impl Scope {
    pub(super) fn new(names: Interface, importable_types: HashMap<Symbol, String>) -> Self {
        Self {
            names,
            importable_types,
            used: RefCell::default(),
        }
    }

    pub(super) fn use_value(&self, spelling: Symbol) -> Option<Symbol> {
        self.used.borrow_mut().insert(spelling);
        self.names.values.get(&spelling).copied()
    }

    pub(super) fn use_type(&self, spelling: Symbol) -> Option<&TypeBinding> {
        self.used.borrow_mut().insert(spelling);
        self.names.types.get(&spelling)
    }

    pub(super) fn use_constructors(&self, spelling: Symbol) -> Option<&[Symbol]> {
        self.used.borrow_mut().insert(spelling);
        self.names.constructors.get(&spelling).map(Vec::as_slice)
    }

    /// An export uses a name too. Importing a whole module of the package is
    /// how its expectations come to run.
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
            warnings.add(at, Warning::UnusedImport { name, provides });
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
