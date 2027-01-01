//! Checks the standard package and a target's host, once for all programs.
//!
//! The standard package never imports the host, and the host never imports a
//! program. The result of checking the two is therefore the same for every
//! program on one target.
//!
//! [`Library::check`] checks the standard package, and [`Library::check_host`]
//! then checks a host. The build of the compiler stores the result for each
//! target with [`Library::write`]. Later compiles load it with
//! [`Library::read`] instead of checking both again.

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
    /// Set once the standard package has been checked.
    pub(crate) prelude: Option<PreludeIds>,
    /// Set once the host's package has been resolved.
    pub(crate) host: Option<HostIds>,
    pub(crate) resolution: Resolution,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Types {
    pub(crate) environment: check::Environment,
    pub(crate) typed: typed::Program,
}

impl Types {
    /// Removes what is only needed to compile the library itself, such as the
    /// numerals to validate. `forgotten` has the names of its expectations.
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
    let standard = Library::check(modules)?.write();
    standard::targets()
        .map(|target| {
            let host = standard::host(&root, target);
            let library = Library::read(&standard)?.check_host(&host)?;
            Ok((target, library.write()))
        })
        .collect()
}

/// Makes later compiles use these snapshots, unless `FAUN_LIBRARY` selects
/// other sources.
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
        snapshot: Option<&[u8]>,
        packages: &Packages,
    ) -> Result<Self, Diagnostic> {
        let library = match snapshot {
            Some(bytes) => Self::read(bytes)?,
            None => Self::check(Loader::standard(root, packages)?)?.check_host(host)?,
        };
        if !library.loader.contains(entry) {
            return Ok(library);
        }
        // To compile a package that is part of the library, start from its
        // source. The checked library has no syntax or expectations.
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

    /// Checks the modules loaded since the last check. They form one package.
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
        // The library's warnings are reported only when one of its own packages
        // is compiled.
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
            requests: rustc_hash::FxHashMap::default(),
        };
        Ok(ResolvedProgram { program, context })
    }

    /// Encodes the library as a snapshot. The types in it are resolved first.
    ///
    /// # Panics
    /// Never panics, because writing to memory can't fail.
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
            assert_eq!(
                Library::read(&written).unwrap().write(),
                written,
                "{target}"
            );
        }
    }

    /// A compile looks for lists that are too long for its target, but skips
    /// the library's functions. This test checks those.
    #[test]
    fn library_lists_fit_every_target() {
        for (target, written) in snapshots().unwrap() {
            let mut lists = 0;
            for function in &Library::read(&written).unwrap().types.typed.functions {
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
        let snapshot = checked_library().write();
        let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let mut entries = Vec::new();
        programs(&examples, &mut entries);
        entries.sort();
        let platform = crate::test_platform();
        let host = crate::test_host();
        let root = standard::built_in_root();
        let packages = Packages::default();
        let load = |entry: &Path, bytes: Option<&[u8]>| {
            Library::load(&root, &host, entry, bytes, &packages)
        };
        let compile = |entry: &Path, bytes: Option<&[u8]>| match load(entry, bytes)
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
