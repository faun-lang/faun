//! What only expectations may reach: the packages a header names in
//! `test_uses`.
//!
//! A package's test code is its expectations and what only they reach; the
//! rest is real code, what its root exports and its `main!` reach, and any
//! definition that nothing in the package reaches. A name a package imports
//! only from a `test_uses` package is rejected in real code, told where real
//! code first reaches the definition that names it, so a test helper can
//! never quietly become a dependency of every package depending on this one.
//!
//! [`Package`] says what a definition reaches. Reaching too much only widens
//! both test and real code; a name is rejected only where it is written.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::context::Context;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use crate::modules::{Interface, LoadedProgram};
use crate::package_names::{Methods, NameOrigin, Named, Package};
use crate::{ModuleId, Symbol};

/// What the check reads of a loaded program before resolution consumes it.
pub(crate) struct Facts {
    /// Each name only a `test_uses` package gives the entry's package.
    test: HashSet<Symbol>,
    methods: Methods,
    /// What the entry exports, and its `main!`, where it has one.
    roots: Vec<Symbol>,
}

impl Facts {
    pub(crate) fn of(loaded: &LoadedProgram) -> Self {
        let mut test = HashSet::default();
        let mut real = HashSet::default();
        for dependency in &loaded.dependencies {
            let names = match dependency.scope {
                crate::packages::DependencyScope::Build => &mut real,
                crate::packages::DependencyScope::Tests => &mut test,
            };
            names.extend(interface_names(&loaded.module(dependency.module).public));
        }
        let entry = loaded.module(loaded.entry);
        let mut roots: Vec<Symbol> = interface_names(&entry.public).collect();
        let main = format!("{}$$main!", loaded.symbols.text(entry.namespace));
        roots.extend(loaded.symbols.find(&main));
        Self {
            test: test.difference(&real).copied().collect(),
            methods: Methods::of(loaded),
            roots,
        }
    }
}

/// Every canonical name `interface` binds.
fn interface_names(interface: &Interface) -> impl Iterator<Item = Symbol> + '_ {
    let values = interface.values.values().copied();
    let types = interface.types.values().flat_map(|binding| {
        std::iter::once(binding.canonical).chain(binding.constructors.values().copied())
    });
    values.chain(types)
}

/// Reject real code of `program`'s package that names what only a
/// `test_uses` package gives it.
///
/// # Errors
/// Reports the first such definition, in the order the package is written,
/// with the chain real code reaches it by.
pub(crate) fn check(program: &h::Program, cx: &Context, facts: &Facts) -> Result<(), Diagnostic> {
    if facts.test.is_empty() {
        return Ok(());
    }
    let package = Package::of(program, cx);
    let tested = package.reach(&package.expectations, &facts.methods);
    let roots: Vec<Symbol> = package
        .order
        .iter()
        .copied()
        .filter(|name| !tested.contains_key(name) || facts.roots.contains(name))
        .collect();
    let real = package.reach(&roots, &facts.methods);
    for name in &package.order {
        if !real.contains_key(name) {
            continue;
        }
        let definition = &package.definitions[name];
        if let Some(named) = definition
            .names
            .iter()
            .find(|named| named.origin == NameOrigin::Written && facts.test.contains(&named.name))
        {
            return Err(test_dependency_error(
                cx,
                &real,
                *name,
                definition.module,
                named,
            ));
        }
    }
    Ok(())
}

/// The error of `name`, which real code reaches by `parents`, for naming
/// `used`, a test dependency's, in `module`.
fn test_dependency_error(
    cx: &Context,
    parents: &HashMap<Symbol, Option<Symbol>>,
    name: Symbol,
    module: ModuleId,
    used: &Named,
) -> Diagnostic {
    let spelled = |name: Symbol| format!("`{}`", cx.symbols.spelling(name));
    let mut chain = vec![spelled(name)];
    let mut reached = name;
    while let Some(&Some(parent)) = parents.get(&reached) {
        chain.push(spelled(parent));
        reached = parent;
    }
    let at = used.at;
    let used = spelled(used.name);
    let mut diagnostic = cx
        .diagnostic(
            module,
            at,
            format!("{} uses {used}, which is from a test dependency", chain[0]),
        )
        .note("only expectations, and definitions that only they use, can use a package in `test_uses`");
    let chain: Vec<&str> = chain.iter().rev().map(String::as_str).collect();
    if let [first, others @ ..] = &chain[..]
        && !others.is_empty()
    {
        diagnostic = diagnostic.note(format!("{first} uses {}", others.join(", which uses ")));
    }
    diagnostic.help(format!(
        "move the package of {used} from `test_uses` to `uses`"
    ))
}
