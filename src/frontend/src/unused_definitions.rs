//! Warns of the definitions that no code of their package reaches.

use rustc_hash::FxHashSet as HashSet;

use crate::ast::Span;
use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::hir as h;
use crate::host::{CALLED_BY_COMPILER, find_value};
use crate::modules::LoadedProgram;
use crate::package_names::{Methods, Package};
use crate::{ModuleId, Symbol};
use faun_diagnostics::warnings::Warning;

/// The facts about a loaded program that the warning needs. They are copied
/// before resolution consumes the program.
pub(crate) struct Entrances {
    /// The exports of every module, `main!`, and the definitions that the
    /// compiler calls in a host.
    names: Vec<Symbol>,
    methods: Methods,
}

impl Entrances {
    pub(crate) fn of(loaded: &LoadedProgram) -> Self {
        let public = loaded.package.iter().map(|&id| &loaded.module(id).public);
        let mut names: Vec<Symbol> = public
            .flat_map(|public| {
                let types = public.types.values().map(|binding| binding.canonical);
                public.values.values().copied().chain(types)
            })
            .collect();
        let namespace = loaded.module(loaded.entry).namespace;
        let main = format!("{}$$main!", loaded.symbols.text(namespace));
        names.extend(loaded.symbols.find(&main));
        if loaded.package.contains(&loaded.host) {
            let view = loaded.view();
            let called = CALLED_BY_COMPILER.iter();
            names.extend(called.filter_map(|name| find_value(&view, loaded.host, name)));
        }
        Self {
            names,
            methods: Methods::of(loaded),
        }
    }
}

struct Candidate {
    name: Symbol,
    module: ModuleId,
    span: Span,
}

/// Warns of each definition that isn't reached. A package with neither exports
/// nor `main!` gets no warnings, because it is still being written and all of
/// it is unused.
pub(crate) fn warn(program: &h::Program, entrances: &Entrances, cx: &mut Context) {
    if entrances.names.is_empty() {
        return;
    }
    let package = Package::of(program, cx);
    let candidates = candidates(program, cx);
    let names: HashSet<Symbol> = candidates.iter().map(|candidate| candidate.name).collect();
    // The checker finds a method by its receiver's type, so any method might be
    // called. Count them all as used.
    let others = package.order.iter().filter(|name| !names.contains(name));
    let roots: Vec<Symbol> = others
        .chain(&entrances.names)
        .chain(&package.expectations)
        .copied()
        .collect();
    let reached = package.reach(&roots, &entrances.methods);
    for Candidate { name, module, span } in candidates {
        if reached.contains(&name) {
            continue;
        }
        let name = cx.symbols.spelling(name).to_owned();
        let start = usize::try_from(span.start).expect("u32 fits usize");
        let span = Span::new(start, start + name.len());
        let at = ModuleSite::new(module, span);
        cx.warnings.add(at, Warning::UnusedDefinition { name });
    }
}

/// Returns the definitions outside a type's block, each at the first place it
/// is written.
///
/// A definition with a leading `_` is left out, because the name marks it as
/// unused. What only it uses isn't reported either.
fn candidates(program: &h::Program, cx: &Context) -> Vec<Candidate> {
    let mut seen = HashSet::default();
    let modules = program
        .modules
        .iter()
        .filter(|module| cx.package.contains(&module.source));
    let items = modules.flat_map(|module| module.items.iter().map(move |item| (module, item)));
    items
        .filter_map(|(module, item)| {
            let (name, span) = match item {
                h::Item::Signature(signature) => (signature.name, signature.span),
                h::Item::Clause(clause) => (clause.name, clause.span),
                h::Item::Data(_) => return None,
            };
            let is_kept =
                module.expectations.contains(&name) || cx.symbols.spelling(name).starts_with('_');
            (!is_kept && seen.insert(name)).then_some(Candidate {
                name,
                module: module.source,
                span,
            })
        })
        .collect()
}
