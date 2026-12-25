//! What the compiler asks of the selected host.
//!
//! A program is the host's `start!` of its own `main!`, so what a `main!` takes
//! is a matter of the host's types. The host's module is mounted at `faun.host`.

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

/// What the compiler calls in the host's module: `start!` for a program, and
/// the others for `dbg`.
pub(crate) const CALLED_BY_COMPILER: [&str; 3] = ["start!", "dbg_shown", "dbg_hidden"];

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostIds {
    /// This runs a `main!`. A program cannot name it.
    pub start: Option<Symbol>,
    /// The signature of `start!`, once the host is resolved.
    start_signature: Option<h::SignatureDecl>,
    /// The pure definition that may write: `dbg`, in `faun run` and `faun test`.
    pub dbg_shown: Option<Symbol>,
    /// The types the host exports without their constructors.
    #[serde(serialize_with = "crate::sorted::set")]
    pub opaque: HashSet<Symbol>,
    /// What a program may call without looking at the `Result`: `dbg`, which
    /// returns its argument.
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

    /// Those of the host `program` was resolved from `loaded` with.
    pub(crate) fn resolved_in(loaded: &LoadedProgram, program: &h::Program) -> Self {
        let mut host = Self::find_in(&loaded.view(), loaded.host);
        host.note_start(program);
        host
    }

    /// Keep what the resolved host says of `start!`.
    pub(crate) fn note_start(&mut self, host: &h::Program) {
        let mut items = host.modules.iter().flat_map(|module| &module.items);
        self.start_signature = items.find_map(|item| match item {
            h::Item::Signature(signature) if Some(signature.name) == self.start => {
                Some(signature.clone())
            }
            _ => None,
        });
    }

    /// The type `start!` takes a `main!` at, as a signature of `name`.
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
        }))
    }
}

/// The default signature fixes the receiver type even without a host import.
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
    // A space in the name keeps a program from writing it.
    let name = format!("{}$$start main!", cx.symbols.text(main.symbol));
    let name = cx.symbols.intern(&name);
    program.functions.push(entry(name, main.module, result));
    Ok(name)
}

/// A definition of `name` that takes nothing and returns `result`.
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
        }
        .into(),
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
    /// A library has no `main!`, so this returns `None`.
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

/// The definition that `host`'s own module calls `name`.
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

    /// Everything a target provides is in one file of its package, which holds
    /// nothing else: a definition has no body exactly where it is in a `system.fn`.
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

    /// A program is checked against what `start!` passes, whatever that is.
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
