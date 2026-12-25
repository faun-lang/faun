//! The standard package never imports the host, and the host's package never
//! imports a program, so what is checked of both serves every program for
//! one target.
//!
//! [`Library::check`] checks them in turn. The compiler build stores the
//! result for each target with [`Library::write`] so later compiles can use
//! [`Library::read`] to skip checking them again.

use crate::standard;
use rustc_hash::FxHashSet as HashSet;
use serde::{Deserialize, Serialize};
use std::path::Path;
use std::sync::OnceLock;

use crate::ResolvedProgram;
use crate::Symbol;
use crate::blessed::PreludeIds;
use crate::check;
use crate::context::Context;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use crate::host::HostIds;
use crate::modules::{LoadedProgram, Loader};
use crate::packages::Packages;
use crate::resolve::Resolution;
use crate::typed;
use crate::warnings::Warnings;
use faun_diagnostics::standard::unreadable_snapshot;

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Names {
    pub(crate) sites: h::Sites,
    /// The prelude is available once the standard package has been checked.
    pub(crate) prelude: Option<PreludeIds>,
    /// The host is available once its package has been resolved.
    pub(crate) host: Option<HostIds>,
    pub(crate) resolution: Resolution,
}

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(bound(deserialize = "'de: 'static"))]
pub(crate) struct Types {
    pub(crate) environment: check::Environment,
    pub(crate) typed: typed::Program,
}

impl Types {
    /// Forgets what only compiling a package itself needs: its expectations,
    /// and the numerals to validate.
    fn forget(&mut self, forgotten: &HashSet<Symbol>) {
        self.typed
            .functions
            .retain(|function| !forgotten.contains(&function.name));
        self.typed.narrowed.clear();
        self.typed.deciding_uses.clear();
        self.environment.forget(forgotten);
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(bound(deserialize = "'de: 'static"))]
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

/// The checked library of one target, as [`snapshots`] writes it.
#[derive(Clone, Copy, Debug)]
pub struct Snapshot {
    pub target: &'static str,
    pub library: &'static [u8],
}

static SNAPSHOTS: OnceLock<&'static [Snapshot]> = OnceLock::new();

/// Checks the built-in standard package and each target's host, regardless
/// of `FAUN_LIBRARY`. Returns each target's name and its snapshot.
///
/// # Errors
/// Reports errors loading or checking either package.
pub fn snapshots() -> Result<Vec<(&'static str, Vec<u8>)>, Diagnostic> {
    let root = standard::built_in_root();
    let modules = Loader::standard(&root, &Packages::default())?;
    // A library refers to the snapshot it was read from.
    let standard: &'static [u8] = Library::check(modules)?.write().leak();
    standard::targets()
        .map(|target| {
            let host = standard::host(&root, target);
            let library = Library::read(standard)?.check_host(&host)?;
            Ok((target, library.write()))
        })
        .collect()
}

/// Uses what [`snapshots`] wrote unless `FAUN_LIBRARY` selects other sources.
pub fn use_snapshots(snapshots: &'static [Snapshot]) {
    let _ = SNAPSHOTS.set(snapshots);
}

pub(crate) fn load_package(
    entry: &Path,
    target: &str,
    packages: Packages,
) -> Result<LoadedWithLibrary, Diagnostic> {
    let root = crate::standard_path();
    let host = crate::host_path(root, target)?;
    let mut snapshots = SNAPSHOTS.get().copied().unwrap_or_default().iter();
    let snapshot = (root == standard::built_in_root())
        .then(|| snapshots.find(|snapshot| snapshot.target == target))
        .flatten()
        .map(|found| found.library);
    let library = Library::load(root, &host, entry, snapshot, &packages)?;
    library.load_package(entry, &host, packages)
}

impl Library {
    fn load(
        root: &Path,
        host: &Path,
        entry: &Path,
        snapshot: Option<&'static [u8]>,
        packages: &Packages,
    ) -> Result<Self, Diagnostic> {
        let library = match snapshot {
            Some(bytes) => Self::read(bytes)?,
            None => Self::check(Loader::standard(root, packages)?)?.check_host(host)?,
        };
        if !library.loader.contains(entry) {
            return Ok(library);
        }
        // A package inside the library needs its own syntax and expectations.
        Ok(Self {
            loader: Loader::standard(root, packages)?,
            names: Names::default(),
            types: Types::default(),
        })
    }

    fn check(loader: Loader) -> Result<Self, Diagnostic> {
        Self {
            loader,
            names: Names::default(),
            types: Types::default(),
        }
        .check_loaded()
    }

    fn check_host(mut self, host: &Path) -> Result<Self, Diagnostic> {
        self.loader.load_host(host)?;
        self.check_loaded()
    }

    /// Checks the modules loaded since the last that were, which form one
    /// package.
    fn check_loaded(self) -> Result<Self, Diagnostic> {
        let Self {
            mut loader,
            mut names,
            types,
        } = self;
        let ResolvedProgram {
            program,
            context: mut cx,
        } = Self::resolve_loaded(&mut loader, &mut names)?;
        let expectations: HashSet<Symbol> = program
            .modules
            .iter()
            .flat_map(|module| module.expectations.iter().copied())
            .collect();
        let mut types = crate::analysis::check_program(program, &mut cx, types)?;
        types.forget(&expectations);
        loader.forget_syntax();
        loader.sources = cx.sources;
        loader.symbols = cx.symbols;
        names.sites = cx.sites;
        names.prelude = Some(cx.prelude);
        names.host = cx.host;
        Ok(Self {
            loader,
            names,
            types,
        })
    }

    fn resolve_loaded(
        loader: &mut Loader,
        names: &mut Names,
    ) -> Result<ResolvedProgram, Diagnostic> {
        let prelude = match names.prelude.take() {
            Some(prelude) => prelude,
            None => PreludeIds::find_among(&loader.view())?,
        };
        let mut host = loader
            .host()
            .map(|host| HostIds::find_in(&loader.view(), host));
        let target = loader.host().map(|host| loader.modules_beside(host));
        let prelude_module = loader.prelude();
        let input = loader.parts();
        let modules = input.modules;
        let implicit = &modules[prelude_module.index()].public;
        // Only the library's own packages report their warnings.
        let program = names.resolution.resolve(
            input,
            &[],
            implicit,
            &mut names.sites,
            &mut Warnings::default(),
            None,
        )?;
        if let Some(host) = &mut host {
            host.note_start(&program);
        }
        let module_sources = modules.iter().map(|module| module.source).collect();
        let package: Vec<_> = modules.iter().map(|module| module.id).collect();
        let context = Context {
            sources: std::mem::take(&mut loader.sources),
            symbols: std::mem::take(&mut loader.symbols),
            sites: std::mem::take(&mut names.sites),
            module_sources,
            library: package.clone(),
            package,
            target: target.unwrap_or_default(),
            prelude,
            host,
            warnings: Warnings::default(),
            discarded: Vec::new(),
        };
        Ok(ResolvedProgram { program, context })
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

    /// Reads snapshots created by [`Self::write`], but for what is deferred.
    ///
    /// # Errors
    /// Reports an unreadable snapshot.
    fn read(snapshot: &'static [u8]) -> Result<Self, Diagnostic> {
        check::Ty::in_snapshot(|| postcard::from_bytes(snapshot)).map_err(unreadable_snapshot)
    }

    fn load_package(
        self,
        entry: &Path,
        host: &Path,
        packages: Packages,
    ) -> Result<LoadedWithLibrary, Diagnostic> {
        Ok(LoadedWithLibrary {
            loaded: self.loader.load_package(entry, host, packages)?,
            names: self.names,
            types: self.types,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The standard package and the host that tests use, from their text.
    fn checked_library() -> Library {
        Library::check(Loader::standard(crate::standard_path(), &Packages::default()).unwrap())
            .and_then(|library| library.check_host(&crate::test_host()))
            .unwrap()
    }

    #[test]
    fn preserves_checked_library() {
        let library = checked_library();
        let checked = library.types.typed.clone();
        let entry =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/nbody-untyped/main.fn");
        let LoadedWithLibrary {
            loaded,
            names,
            types,
        } = library
            .load_package(&entry, &crate::test_host(), Packages::default())
            .unwrap();
        let ResolvedProgram {
            program,
            context: mut cx,
        } = crate::resolve_after(loaded, names, crate::platform::DebugMode::Disabled, None)
            .unwrap();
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
        let library = checked_library();
        let symbols = &library.loader.symbols;
        let expectations = (library.types.typed.functions.iter())
            .filter(|function| symbols.text(function.name).contains("$$expect "))
            .count();
        assert_eq!(expectations, 0);
        assert!(!library.types.typed.functions.is_empty());
    }

    #[test]
    fn a_package_inside_the_library_is_checked_as_written() {
        let root = crate::standard_path();
        let host = crate::test_host();
        let packages = Packages::default();
        let load = |entry: &Path| Library::load(root, &host, entry, None, &packages).unwrap();
        assert!(load(Path::new("app.fn")).names.host.is_some());
        assert!(load(&host).names.host.is_none());
        assert!(load(root).names.prelude.is_none());
    }

    #[test]
    fn round_trips_library_snapshots() {
        for (target, written) in snapshots().unwrap() {
            let written: &'static [u8] = written.leak();
            assert_eq!(Library::read(written).unwrap().write(), written, "{target}");
        }
    }

    /// Compiling a program looks for a list too long for its target in every
    /// function but the library's.
    #[test]
    fn library_lists_fit_every_target() {
        for (target, written) in snapshots().unwrap() {
            let mut lists = 0;
            for function in &Library::read(written.leak()).unwrap().types.typed.functions {
                let typed::Definition::Body(clauses) = &function.definition else {
                    continue;
                };
                for expression in clauses.iter().flat_map(typed::Clause::exprs) {
                    expression.for_each_within(&mut |inner| {
                        if let typed::ExprKind::List(elements, _) = &inner.kind {
                            assert!(elements.len() < 1 << 10, "{target}");
                            lists += 1;
                        }
                    });
                }
            }
            assert!(lists > 0);
        }
    }

    #[test]
    fn refuses_an_unreadable_snapshot() {
        let error = Library::read(&[]).unwrap_err();
        assert!(error.to_string().contains("snapshot is unreadable"));
    }

    #[test]
    fn snapshot_preserves_compiler_output() {
        let snapshot: &'static [u8] = checked_library().write().leak();
        let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let mut entries = Vec::new();
        programs(&examples, &mut entries);
        entries.sort();
        let platform = crate::test_platform();
        let host = crate::test_host();
        let root = standard::built_in_root();
        let packages = Packages::default();
        let load = |entry: &Path, bytes: Option<&'static [u8]>| {
            Library::load(&root, &host, entry, bytes, &packages)
        };
        let compile = |entry: &Path, bytes: Option<&'static [u8]>| match load(entry, bytes)
            .and_then(|library| library.load_package(entry, &host, Packages::default()))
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
                compile(entry, Some(snapshot)) == from_text,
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
