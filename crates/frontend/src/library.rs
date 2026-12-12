//! The standard package never imports the host, so its checked state can
//! be shared across programs and targets.
//!
//! [`Library::check`] checks it in isolation.
//! The compiler build stores its result with [`Library::write`] so later
//! compiles can use [`Library::read`] to skip checking it again.

use rustc_hash::FxHashSet as HashSet;
use serde::{Deserialize, Serialize};
use std::path::Path;

use crate::blessed::PreludeIds;
use crate::check;
use crate::context::Context;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use crate::modules::{LoadedProgram, LoadedSources, Loader};
use crate::packages::Packages;
use crate::resolve::{Resolution, ResolutionInput};
use crate::typed;
use crate::warnings::Warnings;
use crate::{Symbol, builders};

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Earlier {
    pub(crate) modules: usize,
    pub(crate) sites: h::Sites,
    /// The prelude is available once the standard package has been checked.
    pub(crate) prelude: Option<PreludeIds>,
    pub(crate) resolution: Resolution,
    #[serde(serialize_with = "crate::sorted::set")]
    pub(crate) pairings: HashSet<Symbol>,
    pub(crate) environment: check::Environment,
    pub(crate) typed: typed::Program,
}

impl Earlier {
    /// Only a test of the library itself runs the library's expectations.
    fn forget(&mut self, forgotten: &HashSet<Symbol>) {
        self.typed
            .functions
            .retain(|function| !forgotten.contains(&function.name));
        self.pairings.retain(|name| !forgotten.contains(name));
        self.environment.forget(forgotten);
    }
}

#[derive(Debug, Serialize, Deserialize)]
pub(crate) struct Library {
    loader: Loader,
    earlier: Earlier,
}

pub(crate) struct LoadedWithLibrary {
    pub(crate) loaded: LoadedProgram,
    pub(crate) earlier: Earlier,
}

pub(crate) enum StandardLibrary<'a> {
    Sources,
    Snapshot(&'a [u8]),
}

impl StandardLibrary<'_> {
    pub(crate) fn load_package(
        self,
        entry: &Path,
        host: &Path,
        packages: &Packages,
    ) -> Result<LoadedWithLibrary, Diagnostic> {
        if let Self::Snapshot(bytes) = self {
            let library = Library::read(bytes)?;
            if !library.loader.contains(entry) {
                return library.load_package(entry, host, packages);
            }
        }
        // A package inside the library needs its own syntax and expectations.
        let loader = Loader::standard(crate::standard_path())?;
        if loader.contains(entry) {
            return Ok(LoadedWithLibrary {
                loaded: loader.load_package(entry, host, packages)?,
                earlier: Earlier::default(),
            });
        }
        let library = Library::check(loader)?;
        library.load_package(entry, host, packages)
    }
}

impl Library {
    pub(crate) fn check(mut loader: Loader) -> Result<Self, Diagnostic> {
        let mut earlier = Earlier::default();
        let crate::ResolvedProgram {
            program,
            context: mut cx,
        } = Self::resolve_standard(&mut loader, &mut earlier)?;
        let expectations: HashSet<Symbol> = program
            .modules
            .iter()
            .flat_map(|module| module.expectations.iter().copied())
            .collect();
        let program = builders::desugar(program, &mut cx, &mut earlier.pairings);
        crate::checked_after(program, &mut cx, &mut earlier)?;
        earlier.forget(&expectations);
        loader.forget_syntax();
        loader.sources = cx.sources;
        loader.symbols = cx.symbols;
        earlier.sites = cx.sites;
        earlier.prelude = Some(cx.prelude);
        Ok(Self { loader, earlier })
    }

    fn resolve_standard(
        loader: &mut Loader,
        earlier: &mut Earlier,
    ) -> Result<crate::ResolvedProgram, Diagnostic> {
        let prelude = PreludeIds::find_among(&loader.view())?;
        let prelude_module = loader.prelude();
        let LoadedSources {
            modules,
            sources,
            symbols,
        } = loader.parts();
        let resolved = earlier.resolution.resolve(ResolutionInput {
            modules,
            from: 0,
            package: &[],
            prelude: prelude_module,
            dbg: None,
            sources,
            symbols,
            sites: &mut earlier.sites,
            // The library's own package reports them.
            warnings: &mut Warnings::default(),
        })?;
        earlier.modules = modules.len();
        let module_sources = modules.iter().map(|module| module.source).collect();
        let package = modules.iter().map(|module| module.id).collect();
        let cx = Context {
            sources: std::mem::take(&mut loader.sources),
            symbols: std::mem::take(&mut loader.symbols),
            sites: std::mem::take(&mut earlier.sites),
            module_sources,
            package,
            target: Vec::new(),
            prelude,
            host: None,
            warnings: Warnings::default(),
        };
        Ok(crate::ResolvedProgram {
            program: h::Program { modules: resolved },
            context: cx,
        })
    }

    /// The snapshot stores resolved types.
    ///
    /// # Panics
    /// Serializing a checked library to memory cannot fail.
    pub(crate) fn write(mut self) -> Vec<u8> {
        self.earlier.environment.close();
        postcard::to_allocvec(&self).expect("a library is written to memory")
    }

    /// Reads snapshots created by [`Self::write`].
    ///
    /// # Errors
    /// Reports an unreadable snapshot.
    pub(crate) fn read(snapshot: &[u8]) -> Result<Self, Diagnostic> {
        postcard::from_bytes(snapshot).map_err(|error| {
            Diagnostic::new(format!(
                "the standard library's snapshot is unreadable: {error}"
            ))
        })
    }

    pub(crate) fn load_package(
        self,
        entry: &Path,
        host: &Path,
        packages: &Packages,
    ) -> Result<LoadedWithLibrary, Diagnostic> {
        Ok(LoadedWithLibrary {
            loaded: self.loader.load_package(entry, host, packages)?,
            earlier: self.earlier,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_checked_library() {
        let library = Library::check(Loader::standard(crate::standard_path()).unwrap()).unwrap();
        let checked = library.earlier.typed.clone();
        let entry =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/benchmarks-game/n-body/main.fn");
        let LoadedWithLibrary {
            loaded,
            mut earlier,
        } = library
            .load_package(&entry, &crate::test_host(), &Packages::default())
            .unwrap();
        let crate::ResolvedProgram {
            program,
            context: mut cx,
        } = crate::resolve_after(loaded, &mut earlier, crate::platform::DebugMode::Disabled)
            .unwrap();
        crate::checked_after(program, &mut cx, &mut earlier).unwrap();
        let whole = &earlier.typed;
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
        let expectations = (library.earlier.typed.functions.iter())
            .filter(|function| symbols.text(function.name).contains("$$expect "))
            .count();
        assert_eq!(expectations, 0);
        assert!(!library.earlier.typed.functions.is_empty());
    }

    fn snapshot() -> Vec<u8> {
        let root = crate::standard::built_in_root();
        Library::check(Loader::standard(&root).unwrap())
            .unwrap()
            .write()
    }

    #[test]
    fn round_trips_library_snapshot() {
        let written = snapshot();
        assert_eq!(Library::read(&written).unwrap().write(), written);
    }

    #[test]
    fn snapshot_preserves_compiler_output() {
        let snapshot = snapshot();
        let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
        let mut entries = Vec::new();
        programs(&examples, &mut entries);
        entries.sort();
        let platform = crate::test_platform();
        let host = crate::host_path(&platform).unwrap();
        let compile = |entry: &Path, library: StandardLibrary<'_>| match library
            .load_package(entry, &host, &Packages::default())
            .and_then(|package| crate::check_loaded(package, &platform))
            .map(|checked| checked.output)
        {
            Ok(crate::Package::Application(barb)) => Ok(Some(barb)),
            Ok(crate::Package::Library) => Ok(None),
            Err(error) => Err(error.to_string()),
        };
        let mut built = 0;
        for entry in &entries {
            let from_text = compile(entry, StandardLibrary::Sources);
            built += usize::from(matches!(from_text, Ok(Some(_))));
            assert!(
                compile(entry, StandardLibrary::Snapshot(&snapshot)) == from_text,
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
