//! The standard package never imports the host, so its checked state can
//! be shared across programs and targets.
//!
//! [`Library::check`] checks it in isolation.
//! The compiler build stores its result with [`Library::write`] so later
//! compiles can use [`Library::read`] to skip checking it again.

use crate::standard;
use rustc_hash::FxHashSet as HashSet;
use serde::{Deserialize, Serialize};
use std::path::Path;
use std::sync::OnceLock;

use crate::blessed::PreludeIds;
use crate::check;
use crate::context::Context;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use crate::modules::{LoadedProgram, Loader};
use crate::packages::Packages;
use crate::resolve::Resolution;
use crate::typed;
use crate::warnings::Warnings;
use crate::{Symbol, builders};

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Names {
    pub(crate) sites: h::Sites,
    /// The prelude is available once the standard package has been checked.
    pub(crate) prelude: Option<PreludeIds>,
    pub(crate) resolution: Resolution,
    #[serde(serialize_with = "crate::sorted::set")]
    pub(crate) pairings: HashSet<Symbol>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Types {
    pub(crate) environment: check::Environment,
    pub(crate) typed: typed::Program,
}

impl Types {
    /// Only a test of the library itself runs the library's expectations.
    fn forget(&mut self, forgotten: &HashSet<Symbol>) {
        self.typed
            .functions
            .retain(|function| !forgotten.contains(&function.name));
        self.environment.forget(forgotten);
    }
}

#[derive(Debug, Serialize, Deserialize)]
struct Library {
    loader: Loader,
    names: Names,
    types: Types,
}

pub(crate) struct LoadedWithLibrary {
    pub(crate) loaded: LoadedProgram,
    pub(crate) names: Names,
    pub(crate) types: Types,
}

static SNAPSHOT: OnceLock<&'static [u8]> = OnceLock::new();

/// Builds the snapshot from the built-in sources regardless of `FAUN_STD`.
///
/// # Errors
/// Reports errors loading or checking the standard package.
pub fn standard_snapshot() -> Result<Vec<u8>, Diagnostic> {
    let modules = Loader::standard(&standard::built_in_root())?;
    let library = Library::check(modules)?;
    Ok(library.write())
}

/// Uses [`standard_snapshot`]'s bytes unless `FAUN_STD` selects other sources.
pub fn use_standard_snapshot(snapshot: &'static [u8]) {
    let _ = SNAPSHOT.set(snapshot);
}

pub(crate) fn load_package(
    entry: &Path,
    host: &Path,
    packages: Packages,
    parse: &mut crate::modules::Parser<'_>,
) -> Result<LoadedWithLibrary, Diagnostic> {
    let library = Library::load(crate::standard_path(), entry, SNAPSHOT.get().copied())?;
    library.load_package(entry, host, packages, parse)
}

impl Library {
    fn load(root: &Path, entry: &Path, snapshot: Option<&[u8]>) -> Result<Self, Diagnostic> {
        if let Some(bytes) = snapshot
            && root == standard::built_in_root()
        {
            let library = Self::read(bytes)?;
            if !library.loader.contains(entry) {
                return Ok(library);
            }
        }
        let loader = Loader::standard(root)?;
        // A package inside the library needs its own syntax and expectations.
        if loader.contains(entry) {
            return Ok(Self {
                loader,
                names: Names::default(),
                types: Types::default(),
            });
        }
        Self::check(loader)
    }

    fn check(mut loader: Loader) -> Result<Self, Diagnostic> {
        let mut names = Names::default();
        let crate::ResolvedProgram {
            program,
            context: mut cx,
        } = Self::resolve_standard(&mut loader, &mut names)?;
        let expectations: HashSet<Symbol> = program
            .modules
            .iter()
            .flat_map(|module| module.expectations.iter().copied())
            .collect();
        let program = builders::desugar(program, &mut cx.sites, &mut names.pairings);
        let mut types = crate::analysis::check_program(program, &mut cx, Types::default())?;
        names.pairings.retain(|name| !expectations.contains(name));
        types.forget(&expectations);
        loader.forget_syntax();
        loader.sources = cx.sources;
        loader.symbols = cx.symbols;
        names.sites = cx.sites;
        names.prelude = Some(cx.prelude);
        Ok(Self {
            loader,
            names,
            types,
        })
    }

    fn resolve_standard(
        loader: &mut Loader,
        names: &mut Names,
    ) -> Result<crate::ResolvedProgram, Diagnostic> {
        let prelude = PreludeIds::find_among(&loader.view())?;
        let prelude_module = loader.prelude();
        let input = loader.parts();
        let modules = input.modules;
        let implicit = &modules[prelude_module.index()].public;
        // Only the library's own package reports its warnings.
        let program = names.resolution.resolve(
            input,
            &[],
            implicit,
            &mut names.sites,
            &mut Warnings::default(),
        )?;
        let module_sources = modules.iter().map(|module| module.source).collect();
        let package = modules.iter().map(|module| module.id).collect();
        let cx = Context {
            sources: std::mem::take(&mut loader.sources),
            symbols: std::mem::take(&mut loader.symbols),
            sites: std::mem::take(&mut names.sites),
            module_sources,
            package,
            target: Vec::new(),
            prelude,
            host: None,
            warnings: Warnings::default(),
        };
        Ok(crate::ResolvedProgram {
            program,
            context: cx,
        })
    }

    /// The snapshot stores resolved types.
    ///
    /// # Panics
    /// Serializing a checked library to memory cannot fail.
    fn write(mut self) -> Vec<u8> {
        self.types.environment.close();
        check::Ty::in_snapshot(|| postcard::to_allocvec(&self))
            .expect("a library is written to memory")
    }

    /// Reads snapshots created by [`Self::write`].
    ///
    /// # Errors
    /// Reports an unreadable snapshot.
    fn read(snapshot: &[u8]) -> Result<Self, Diagnostic> {
        check::Ty::in_snapshot(|| postcard::from_bytes(snapshot)).map_err(|error| {
            Diagnostic::new(format!(
                "the standard library's snapshot is unreadable: {error}"
            ))
        })
    }

    fn load_package(
        self,
        entry: &Path,
        host: &Path,
        packages: Packages,
        parse: &mut crate::modules::Parser<'_>,
    ) -> Result<LoadedWithLibrary, Diagnostic> {
        Ok(LoadedWithLibrary {
            loaded: self.loader.load_package(entry, host, packages, parse)?,
            names: self.names,
            types: self.types,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_checked_library() {
        let library = Library::check(Loader::standard(crate::standard_path()).unwrap()).unwrap();
        let checked = library.types.typed.clone();
        let entry = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../examples/benchmarks-game/n-body/main.fn");
        let LoadedWithLibrary {
            loaded,
            names,
            types,
        } = library
            .load_package(
                &entry,
                &crate::test_host(),
                Packages::default(),
                &mut crate::parse::parse_module,
            )
            .unwrap();
        let crate::ResolvedProgram {
            program,
            context: mut cx,
        } = crate::resolve_after(loaded, names, crate::platform::DebugMode::Disabled).unwrap();
        let types = crate::analysis::check_program(program, &mut cx, types).unwrap();
        let whole = &types.typed;
        let functions = checked.functions.len();
        assert!(whole.functions.len() > functions);
        assert_eq!(
            format!("{:?}", &whole.functions[..functions]),
            format!("{:?}", checked.functions)
        );
        for (name, data) in &checked.data {
            assert_eq!(format!("{:?}", whole.data[name]), format!("{data:?}"));
        }
        for (member, name) in &checked.members {
            assert_eq!(whole.members[member], *name);
        }
    }

    #[test]
    fn omits_library_expectations() {
        let library = Library::check(Loader::standard(crate::standard_path()).unwrap()).unwrap();
        let symbols = &library.loader.symbols;
        let expectations = (library.types.typed.functions.iter())
            .filter(|function| symbols.text(function.name).contains("$$expect "))
            .count();
        assert_eq!(expectations, 0);
        assert!(!library.types.typed.functions.is_empty());
    }

    #[test]
    fn only_the_built_in_library_reads_the_snapshot() {
        let entry = Path::new("app.fn");
        let invalid = Some([].as_slice());
        let error = Library::load(&standard::built_in_root(), entry, invalid).unwrap_err();
        assert!(error.to_string().contains("snapshot is unreadable"));

        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/std.fn");
        let library = Library::load(&root, entry, invalid).unwrap();
        assert!(library.names.prelude.is_some());
    }

    #[test]
    fn round_trips_library_snapshot() {
        let written = standard_snapshot().unwrap();
        assert_eq!(Library::read(&written).unwrap().write(), written);
    }

    #[test]
    fn snapshot_preserves_compiler_output() {
        let snapshot = standard_snapshot().unwrap();
        let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let mut entries = Vec::new();
        programs(&examples, &mut entries);
        entries.sort();
        let platform = crate::test_platform();
        let host = crate::host_path(&platform).unwrap();
        let root = standard::built_in_root();
        let compile = |entry: &Path, bytes: Option<&[u8]>| match Library::load(&root, entry, bytes)
            .and_then(|library| {
                library.load_package(
                    entry,
                    &host,
                    Packages::default(),
                    &mut crate::parse::parse_module,
                )
            })
            .and_then(|package| crate::analysis::resolve_loaded(package, platform.debug()))
            .and_then(crate::check_resolved)
            .and_then(|checked| crate::lower_checked(checked, &platform))
            .map(|checked| checked.output)
        {
            Ok(crate::Package::Application(barb)) => Ok(Some(barb)),
            Ok(crate::Package::Library) => Ok(None),
            Err(error) => Err(error.to_string()),
        };
        let mut built = 0;
        for entry in &entries {
            let from_text = compile(entry, None);
            built += usize::from(matches!(from_text, Ok(Some(_))));
            assert!(
                compile(entry, Some(&snapshot)) == from_text,
                "{} compiles otherwise from the snapshot",
                entry.display()
            );
        }
        assert!(built > 40, "only {built} examples were built");
    }

    fn programs(directory: &Path, found: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                programs(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "fn")
                && std::fs::read_to_string(&path)
                    .unwrap()
                    .lines()
                    .any(|line| line.starts_with("main!("))
            {
                found.push(path);
            }
        }
    }
}
