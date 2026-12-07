//! [`HostIds::find_in`] resolves the selected host's ABI identities.
//!
//! The target's source module is mounted at `std.host`.
//! Entry validation and lowering use these identities to distinguish
//! host authority from other definitions with the same spelling.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::ast::{ImportDecl, Imported, Item, Span};
use crate::check::Ty;
use crate::context::Context;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use crate::modules::LoadedProgram;
use crate::typed;
use crate::{ModuleId, Symbol};

/// What the compiler asks of the selected host.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostIds {
    pub host: Symbol,
    /// The pure definition that may write: `dbg`, in a build with `--debug`.
    pub dbg_shown: Option<Symbol>,
    /// The types the host exports without their constructors.
    pub opaque: HashSet<Symbol>,
    /// What a program may call without looking at the `Result`: printing,
    /// which every small program does, and `dbg`, which returns its argument.
    pub ignorable: Vec<Symbol>,
}

impl HostIds {
    /// Finds the selected host's required public interface.
    ///
    /// # Errors
    /// Rejects a host without `Host`, or one exporting its constructor.
    pub fn find_in(program: &LoadedProgram) -> Result<Self, Diagnostic> {
        let host_name = symbol(program, "Host")?;
        let selected_host = program.module(program.host);
        let binding = selected_host
            .public
            .types
            .get(&host_name)
            .ok_or_else(|| Diagnostic::new("the host module needs to export `Host`"))?;
        let exposes_constructor = program.modules.iter().any(|module| {
            module.public.types.values().any(|candidate| {
                candidate.canonical == binding.canonical && !candidate.constructors.is_empty()
            })
        });
        if exposes_constructor {
            return Err(
                Diagnostic::new("the host module cannot export the constructor of `Host`")
                    .help("remove the `.*`: `export {Host}`"),
            );
        }
        Ok(Self {
            host: binding.canonical,
            opaque: selected_host
                .public
                .types
                .values()
                .filter(|exported| exported.constructors.is_empty())
                .map(|exported| exported.canonical)
                .collect(),
            dbg_shown: find_value(program, "dbg_shown"),
            ignorable: find_ignorable(program, &binding.methods),
        })
    }

    /// The entry ABI requires `Host -> []`.
    pub(crate) fn entry_signature(&self, span: Span, name: Symbol, spelling: Symbol) -> h::Item {
        h::Item::Signature(h::SignatureDecl {
            span,
            name,
            spelling,
            parameters: vec![h::Type::Named(self.host, Vec::new())],
            result: h::Type::Variants(Vec::new(), false),
            source: h::SignatureSource::Implied,
            constraints: Vec::new(),
        })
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
    let spelling = cx.symbols.find("main!");
    let module = program
        .modules
        .iter_mut()
        .find(|module| module.source == main.module);
    if let (false, Some(span), Some(spelling), Some(module)) = (signed, written, spelling, module) {
        let signature = cx.host().entry_signature(span, main.symbol, spelling);
        module.items.push(signature);
    }
    program
}

/// The host ABI uses the canonical `Host` and `U8` types.
pub(crate) fn check_application_abi(
    program: &typed::Program,
    cx: &Context,
    main: &Main,
) -> Result<(), Diagnostic> {
    let host = cx.host();
    let span = program
        .functions
        .iter()
        .find(|function| function.name == main.symbol)
        .map_or_else(Span::default, |function| function.span);
    let diagnostic = |message: String| cx.diagnostic(main.module, span, message);
    let wrapper = program
        .data
        .get(&host.host)
        .and_then(|data| data.wrapper.as_ref());
    if !wrapper.is_some_and(|wrapper| matches!(wrapper.field, h::Type::Record(..))) {
        return Err(diagnostic(NOT_STARTUP_RECORD.to_owned()));
    }
    let expected = Ty::function(
        vec![Ty::named(host.host, Vec::new())],
        Ty::variants(Vec::new(), None),
    );
    let meets = program.functions.iter().any(|function| {
        function.name == main.symbol
            && function.scheme.variables.is_empty()
            && function.scheme.ty == expected
    });
    if meets {
        Ok(())
    } else {
        Err(diagnostic(
            "`main!` needs the signature `main! : Host -> []`".to_owned(),
        ))
    }
}

const NOT_STARTUP_RECORD: &str = "type `Host` needs to be a record of startup values";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Main {
    pub module: ModuleId,
    pub symbol: Symbol,
}

impl Main {
    /// A library has no `main!`, so this returns `None`.
    ///
    /// # Errors
    /// Rejects a `main!` declaration without a clause.
    ///
    /// # Panics
    /// Panics if the entry module has no source.
    pub fn find_in(program: &LoadedProgram) -> Result<Option<Self>, Diagnostic> {
        let module = program.module(program.entry);
        let Some(symbol) = program
            .symbols
            .find("main!")
            .and_then(|name| module.scope.values.get(&name).copied())
        else {
            return Ok(None);
        };
        let file = program
            .sources
            .get(module.source)
            .expect("a loaded module has a source");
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
        Err(Diagnostic::new("`main!` needs a clause in this module")
            .at(file, named.0)
            .help("write a clause: `main!(host) -> …`"))
    }
}

/// A host that cannot print or write a `dbg` lacks those definitions.
fn find_ignorable(program: &LoadedProgram, methods: &HashMap<Symbol, Symbol>) -> Vec<Symbol> {
    let printing = ["print!", "println!", "print_lines!"].into_iter();
    let dbg = ["dbg_shown", "dbg_hidden"].into_iter();
    printing
        .filter_map(|name| methods.get(&program.symbols.find(name)?).copied())
        .chain(dbg.filter_map(|name| find_value(program, name)))
        .collect()
}

/// The definition the host's own module calls `name`.
pub(crate) fn find_value(program: &LoadedProgram, name: &str) -> Option<Symbol> {
    let name = program.symbols.find(name)?;
    let host = program.module(program.host);
    host.scope.values.get(&name).copied()
}

fn symbol(program: &LoadedProgram, name: &str) -> Result<Symbol, Diagnostic> {
    program
        .symbols
        .find(name)
        .ok_or_else(|| Diagnostic::new(format!("the host module needs to declare `{name}`")))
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

    const ENTRY: &str =
        "import std.host {Host}\nmain! : Host -> []\nmain!(host) -> host.exit!(host.argc)\n";
    const HOST: &str = "export {Host}\nHost : {argc: Nat}\n";

    #[test]
    fn requires_entry_clause() {
        let fixture = Fixture::new("host");
        let loaded = fixture.load_hosted(HOST, "import std.host {Host}\nmain! : Host -> []\n");
        let failure = Main::find_in(&loaded).unwrap_err();
        assert!(failure.message.contains("needs a clause"));
    }

    #[test]
    fn detects_library_without_main() {
        let fixture = Fixture::new("host");
        let loaded = fixture.load_hosted(HOST, "double : Nat -> Nat\ndouble(n) -> n + n\n");
        assert_eq!(Main::find_in(&loaded).unwrap(), None);
        HostIds::find_in(&loaded).unwrap();
    }

    #[test]
    fn protects_host_authority() {
        let fixture = Fixture::new("host");
        let exported =
            HostIds::find_in(&fixture.load_hosted("export {Host.*}\nHost : {argc: Nat}\n", ENTRY))
                .unwrap_err();
        assert!(exported.message.contains("cannot export the constructor"));
    }
}
