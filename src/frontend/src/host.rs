//! Finds the definitions of the selected host that the compiler uses. Programs
//! import the host's module as `faun.host`.
//!
//! A program runs as `start!(main!)`, where `start!` belongs to the host. The
//! type of `start!` therefore decides what a `main!` takes.

use rustc_hash::FxHashSet as HashSet;
use serde::{Deserialize, Serialize};

use crate::ast::{Arrow, ImportDecl, Imported, Item, Span};
use crate::check::{InferredScheme, Ty, View};
use crate::context::Context;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use crate::modules::{LoadedProgram, Modules};
use crate::typed;
use crate::{ModuleId, Symbol};
use faun_diagnostics::programs::{empty_file, main_signature, main_without_clause};
use faun_diagnostics::standard::{host_without_start, start_without_main};

/// The definitions in the host's module that the compiler calls. `start!` runs
/// a program, and the others implement `dbg`.
pub(crate) const CALLED_BY_COMPILER: [&str; 3] = ["start!", "dbg_shown", "dbg_hidden"];

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostIds {
    /// The definition that runs a `main!`. A program can't name it.
    pub start: Option<Symbol>,
    /// The signature of `start!`, once the host is resolved.
    start_signature: Option<h::SignatureDecl>,
    /// The version of `dbg` that writes, used in `faun run` and `faun test`. It
    /// is allowed to write although it is a pure definition.
    pub dbg_shown: Option<Symbol>,
    /// The types the host exports without their constructors.
    #[serde(serialize_with = "crate::sorted::set")]
    pub opaque: HashSet<Symbol>,
    /// The definitions whose `Result` a program can ignore. They are the
    /// versions of `dbg`, which return their argument.
    pub ignorable: Vec<Symbol>,
}

impl HostIds {
    pub(crate) fn find_in(program: &Modules<'_>, host: ModuleId) -> Self {
        let types = &program.module(host).public.types;
        let find = |name| find_value(program, host, name);
        Self {
            start: find("start!"),
            start_signature: None,
            dbg_shown: find("dbg_shown"),
            opaque: types
                .values()
                .filter(|exported| exported.constructors.is_empty())
                .map(|exported| exported.canonical)
                .collect(),
            ignorable: ["dbg_shown", "dbg_hidden"]
                .into_iter()
                .filter_map(find)
                .collect(),
        }
    }

    /// Finds the definitions of the host that `loaded` selects. `program` is
    /// `loaded` after name resolution.
    pub(crate) fn resolved_in(loaded: &LoadedProgram, program: &h::Program) -> Self {
        let mut host = Self::find_in(&loaded.view(), loaded.host);
        host.note_start(program);
        host
    }

    /// Stores the signature of `start!` from the resolved host.
    pub(crate) fn note_start(&mut self, host: &h::Program) {
        let mut items = host.modules.iter().flat_map(|module| &module.items);
        self.start_signature = items.find_map(|item| match item {
            h::Item::Signature(signature) if Some(signature.name) == self.start => {
                Some(signature.clone())
            }
            _ => None,
        });
    }

    /// A signature for `name`, with the type that `start!` requires of a
    /// `main!`.
    pub(crate) fn main_signature(
        &self,
        span: Span,
        name: Symbol,
        spelling: Symbol,
    ) -> Option<h::Item> {
        let start = self.start_signature.as_ref()?;
        let [h::Type::Function(parameters, arrow, result)] = start.parameters.as_slice() else {
            return None;
        };
        Some(h::Item::Signature(h::SignatureDecl {
            span,
            name,
            spelling,
            parameters: parameters.clone(),
            arrow: *arrow,
            result: (**result).clone(),
            source: h::SignatureSource::Implied,
            constraints: Vec::new(),
            marks: h::Marks::default(),
        }))
    }
}

/// Gives a `main!` without a signature the type that `start!` requires. The
/// type of its parameter is then known even if the program doesn't import the
/// host.
pub(crate) fn sign_main(mut program: h::Program, cx: &Context, main: Option<&Main>) -> h::Program {
    let Some(main) = main else {
        return program;
    };
    let items = program.modules.iter().flat_map(|module| &module.items);
    let mut signed = false;
    let mut written = None;
    for item in items {
        match item {
            h::Item::Signature(signature) if signature.name == main.symbol => signed = true,
            h::Item::Clause(clause) if clause.name == main.symbol => {
                written.get_or_insert(clause.span);
            }
            _ => {}
        }
    }
    let (false, Some(span), Some(spelling)) = (signed, written, cx.symbols.find("main!")) else {
        return program;
    };
    let signature = cx.host().main_signature(span, main.symbol, spelling);
    if let Some(module) = program
        .modules
        .iter_mut()
        .find(|module| module.source == main.module)
    {
        module.items.extend(signature);
    }
    program
}

/// Add the program's entry, `start!(main!)`, and return its name.
pub(crate) fn start(
    program: &mut typed::Program,
    cx: &mut Context,
    main: &Main,
) -> Result<Symbol, Diagnostic> {
    let find = |name| {
        let mut functions = program.functions.iter();
        functions.find(|function| function.name == name)
    };
    let start = cx
        .host()
        .start
        .and_then(find)
        .ok_or_else(host_without_start)?;
    let View::Function(&[main_ty], returns) = start.scheme.ty.view() else {
        return Err(start_without_main());
    };
    let written = find(main.symbol).expect("a `main!` with a clause is checked");
    let span = written.span;
    if !written.scheme.variables.is_empty() || written.scheme.ty != main_ty {
        let ty = crate::check::written(main_ty, &cx.symbols);
        return Err(main_signature(&ty).at_source(cx.source(main.module), span));
    }
    let mut expr = |ty, kind| typed::Expr {
        site: cx.sites.fresh(),
        span,
        ty,
        kind,
    };
    let called = expr(start.scheme.ty, typed::ExprKind::Function(start.name));
    let passed = expr(main_ty, typed::ExprKind::Function(main.symbol));
    let result = expr(
        returns,
        typed::ExprKind::Call(Box::new(called), vec![passed]),
    );
    // No source code can contain this name, because it has a space.
    let name = format!("{}$$start main!", cx.symbols.text(main.symbol));
    let name = cx.symbols.intern(&name);
    program.functions.push(entry(name, main.module, result));
    Ok(name)
}

fn entry(name: Symbol, module: ModuleId, result: typed::Expr) -> typed::Function {
    let (span, returns) = (result.span, result.ty);
    let clause = typed::Clause {
        span,
        signature: typed::Signature {
            parameters: Vec::new(),
            result: returns,
        },
        bounds: Vec::new(),
        patterns: Vec::new(),
        pattern_spans: Vec::new(),
        guard: None,
        body: typed::Body {
            bindings: Vec::new(),
            result,
        },
        locals: 0,
        effects: Vec::new(),
    };
    typed::Function {
        module,
        span,
        name,
        scheme: InferredScheme {
            variables: Vec::new(),
            ty: Ty::function(Vec::new(), Arrow::Effect, returns),
            bounds: Vec::new(),
        },
        signature: None,
        definition: typed::Definition::Body(vec![clause].into()),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Main {
    pub module: ModuleId,
    pub symbol: Symbol,
}

impl Main {
    /// Finds the `main!` of a program. Returns `None` for a library, which has
    /// none.
    ///
    /// # Errors
    /// Rejects a `main!` declaration without a clause, and an entry that
    /// declares nothing.
    ///
    /// # Panics
    /// Panics if the entry module has no source.
    pub fn find_in(program: &LoadedProgram) -> Result<Option<Self>, Diagnostic> {
        let module = program.module(program.entry);
        let file = program
            .sources
            .get(module.source)
            .expect("a loaded module has a source");
        if module.syntax.items.is_empty() {
            return Err(empty_file().at_source(file, Span::default()));
        }
        let Some(symbol) = program
            .symbols
            .find("main!")
            .and_then(|name| module.scope.values.get(&name).copied())
        else {
            return Ok(None);
        };
        let source = file.text();
        let is_main = |name: &crate::ast::Name| name.text(source) == "main!";
        let mut named = None;
        for item in &module.syntax.items {
            let name = match item {
                Item::Clause(clause) if is_main(&clause.name) => {
                    return Ok(Some(Self {
                        module: program.entry,
                        symbol,
                    }));
                }
                Item::Signature(signature) => Some(signature.name),
                Item::Import(ImportDecl {
                    imported: Imported::Names(exposures),
                    ..
                }) => module.syntax.tree[*exposures]
                    .iter()
                    .map(|exposure| exposure.local)
                    .find(is_main),
                _ => None,
            };
            named = named.or_else(|| name.filter(is_main));
        }
        let named = named.expect("a module declares or imports each of its names");
        Err(main_without_clause().at_source(file, named.0))
    }
}

/// Finds the definition called `name` in the scope of the host's module.
pub(crate) fn find_value(program: &Modules<'_>, host: ModuleId, name: &str) -> Option<Symbol> {
    let name = program.symbols.find(name)?;
    program.module(host).scope.values.get(&name).copied()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::modules;

    use crate::scratch::Scratch as Fixture;

    impl Fixture {
        fn load_hosted(&self, host: &str, entry: &str) -> LoadedProgram {
            let host = self.write("host.fn", host);
            let entry = self.write("main.fn", entry);
            let standard = crate::standard_path();
            modules::load_program(&entry, standard, &host).unwrap()
        }
    }

    const HOST: &str = "export {Host}\nHost : {argc: Nat}\n";

    #[test]
    fn requires_entry_clause() {
        let fixture = Fixture::new("host");
        let loaded = fixture.load_hosted(HOST, "import faun.host {Host}\nmain! : Host => []\n");
        let failure = Main::find_in(&loaded).unwrap_err();
        assert!(failure.message.contains("needs a clause"));
    }

    #[test]
    fn detects_library_without_main() {
        let fixture = Fixture::new("host");
        let loaded = fixture.load_hosted(HOST, "double : Nat -> Nat\ndouble(n) -> n + n\n");
        assert_eq!(Main::find_in(&loaded).unwrap(), None);
    }

    /// The definitions without a body are exactly the ones in a target's
    /// `system.fn`.
    #[test]
    fn targets_declare_routines_in_system() {
        let fixture = Fixture::new("host");
        let entry = fixture.write("main.fn", "main!(host) -> host.exit!(0)\n");
        let targets =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library/targets");
        let mut found = 0;
        for target in std::fs::read_dir(targets).unwrap() {
            let host = target.unwrap().path().join("host.fn");
            if !host.exists() {
                continue;
            }
            found += 1;
            let loaded = modules::load_program(&entry, crate::standard_path(), &host).unwrap();
            let paths: Vec<_> = loaded
                .modules
                .iter()
                .map(|each| each.path.clone())
                .collect();
            let mut resolved = crate::resolve(loaded).unwrap();
            let checked = crate::checked(resolved.program, &mut resolved.context).unwrap();
            for function in checked.functions {
                let path = &paths[function.module.index()];
                let name = resolved.context.symbols.text(function.name);
                let provided = matches!(function.definition, typed::Definition::External(_));
                assert_eq!(
                    provided,
                    path.ends_with("system.fn"),
                    "{}: {name}",
                    path.display()
                );
            }
        }
        assert_eq!(found, 7);
    }

    /// `main!` is checked against the type that `start!` passes, which the host
    /// can choose freely.
    #[test]
    fn start_says_what_main_takes() {
        let fixture = Fixture::new("host");
        let host = "export {Log}\nstart! : (Log => Nat) => Nat\nstart!(main!) -> main!(Log)\nLog : [Log].(\n  lines : Log -> Nat\n  lines(_) -> 3\n)\n";
        let entered = |source: &str| {
            let loaded = fixture.load_hosted(host, source);
            let main = Main::find_in(&loaded).unwrap().unwrap();
            let resolved = crate::resolve(loaded).unwrap();
            let mut cx = resolved.context;
            let program = sign_main(resolved.program, &cx, Some(&main));
            let mut checked = crate::checked(program, &mut cx).unwrap();
            start(&mut checked, &mut cx, &main).map(|_| ())
        };
        entered("main!(log) -> log.lines()\n").unwrap();
        let refused = entered("main! : Nat => Nat\nmain!(n) -> n\n").unwrap_err();
        assert!(refused.message.contains("`main! : Log => Nat`"));
    }
}
