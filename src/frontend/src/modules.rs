//! [`load_program`] loads modules from the importing package's root.
//!
//! Modules remain separate so their source spans stay local.
//! The compiler exposes the target's host at the virtual path `faun.host`.
//! Only a package's root module may declare its dependencies.

#![allow(
    clippy::too_many_lines,
    clippy::useless_let_if_seq,
    reason = "functions here predate the 40-line limit and are still to split"
)]

mod graph;
mod order;
mod similar;

use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};

use super::ast::{
    AliasDecl, ConstraintAliasDecl, DataDecl, DataRepresentation, Dependency, Export, Exposure,
    HeaderDecl, HeaderValue, ImportDecl, Imported, Item, MethodItem, Module, Name, Span, Tree,
    Type, TypeId,
};
use super::diagnostic::Diagnostic;
use super::later::Later;
use super::packages::{self, DependencySpec, PackageUrl, Packages};
use super::spelling::closest;
use super::{Source, SourceId, Sources, Symbol, Symbols};
use order::{Line, reject_apart};

pub use faun_diagnostics::ModuleId;
use faun_diagnostics::modules::{
    LoadError, ModuleFileError, NameList, Namespace, NotExportedCause, OtherName, Unconstructed,
    cannot_read, not_a_file,
};
use faun_diagnostics::packages::PackageError;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeBinding {
    pub canonical: Symbol,
    #[serde(serialize_with = "crate::sorted::map")]
    pub constructors: HashMap<Symbol, Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub methods: HashMap<Symbol, Symbol>,
    pub parameters: Vec<Symbol>,
    pub kind: TypeKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeKind {
    Data,
    Alias,
    Constraints,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Interface {
    #[serde(serialize_with = "crate::sorted::map")]
    pub values: HashMap<Symbol, Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub types: HashMap<Symbol, TypeBinding>,
    /// Two types can each have a constructor `Empty`, so a name maps to every
    /// constructor it could mean.
    #[serde(serialize_with = "crate::sorted::map")]
    pub constructors: HashMap<Symbol, Vec<Symbol>>,
    /// Modules imported whole, as in `import lib.tools`. Modules and values
    /// share one namespace, so a module and a value can't have the same name.
    #[serde(serialize_with = "crate::sorted::map")]
    pub modules: HashMap<Symbol, ModuleId>,
}

impl TypeBinding {
    /// Returns whether this is an alias of a type or of constraints. Neither
    /// has constructors or methods of its own.
    #[must_use]
    pub fn is_alias(&self) -> bool {
        self.kind != TypeKind::Data
    }
}

impl Interface {
    pub(crate) fn merge(&mut self, other: &Self) -> Result<(), Clash> {
        merge_map(&mut self.values, &other.values)?;
        for (&name, &module) in &other.modules {
            let differs = self.modules.get(&name).is_some_and(|&had| had != module);
            if differs || self.values.contains_key(&name) {
                return Err(Clash {
                    namespace: Namespace::Module,
                    name,
                });
            }
            self.modules.insert(name, module);
        }
        if let Some(&name) = self
            .modules
            .keys()
            .find(|name| other.values.contains_key(name))
        {
            return Err(Clash {
                namespace: Namespace::Value,
                name,
            });
        }
        for (&word, claimants) in &other.constructors {
            for &canonical in claimants {
                claim(&mut self.constructors, word, canonical);
            }
        }
        for (&local, binding) in &other.types {
            if let Some(previous) = self.types.get(&local)
                && previous.canonical != binding.canonical
            {
                return Err(Clash {
                    namespace: Namespace::Type,
                    name: local,
                });
            }
            self.types.insert(local, binding.clone());
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Clash {
    pub namespace: Namespace,
    pub name: Symbol,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LoadedModule {
    pub id: ModuleId,
    pub path: PathBuf,
    pub source: SourceId,
    pub syntax: Module,
    pub namespace: Symbol,
    pub scope: Later<Interface>,
    pub public: Later<Interface>,
    pub import_sources: Vec<ImportSource>,
}

/// A module that another module can import from: one it already imports, `faun`
/// or `faun.host`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ImportSource {
    /// The path in an import, such as `faun.combinatorics`.
    pub path: String,
    pub module: ModuleId,
}

impl ImportSource {
    pub(crate) fn interface<'a>(&self, modules: &'a [LoadedModule]) -> &'a Interface {
        &modules[self.module.index()].public
    }
}

#[derive(Clone, Debug)]
pub struct LoadedProgram {
    pub sources: Sources,
    pub symbols: Symbols,
    pub modules: Vec<LoadedModule>,
    pub entry: ModuleId,
    /// The entry, and the modules of its package that it imports, directly or
    /// through others.
    pub package: Vec<ModuleId>,
    pub prelude: ModuleId,
    /// The target's host, which modules import as `faun.host`.
    pub host: ModuleId,
    /// The modules of the host's package. Only these may declare a definition
    /// without a body, which is a routine that the target provides.
    pub target: Vec<ModuleId>,
    /// The modules of the packages loaded before the entry's: the standard
    /// package, the host's, and any that these depend on.
    pub library: Vec<ModuleId>,
}

impl LoadedProgram {
    #[must_use]
    pub fn module(&self, id: ModuleId) -> &LoadedModule {
        &self.modules[id.index()]
    }

    /// # Panics
    /// Panics if the module or its source is missing from this program.
    #[must_use]
    pub fn source(&self, id: ModuleId) -> &Source {
        self.sources
            .get(self.module(id).source)
            .expect("a loaded module has a source")
    }

    /// Returns the dependencies in the package's header, including those that
    /// no module imports.
    ///
    /// # Errors
    /// Reports invalid package headers.
    pub fn declared_dependencies(&self) -> Result<Vec<DependencySpec>, Diagnostic> {
        packages::dependencies(&self.module(self.entry).syntax, self.source(self.entry))
    }

    pub(crate) fn view(&self) -> Modules<'_> {
        Modules {
            symbols: &self.symbols,
            modules: &self.modules,
            prelude: self.prelude,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Modules<'a> {
    pub symbols: &'a Symbols,
    #[expect(
        clippy::struct_field_names,
        reason = "the modules loaded are what it is"
    )]
    pub modules: &'a [LoadedModule],
    pub prelude: ModuleId,
}

impl Modules<'_> {
    pub(crate) fn module(&self, id: ModuleId) -> &LoadedModule {
        &self.modules[id.index()]
    }
}

/// Loads a package and everything it imports. Every module sees the names of
/// the prelude, and the target's host is at `faun.host`.
///
/// # Errors
/// Reports file, syntax, or import and declaration errors.
pub fn load_program(
    entry: &Path,
    prelude: &Path,
    host: &Path,
) -> Result<LoadedProgram, Diagnostic> {
    load_program_using(entry, prelude, host, Packages::default())
}

/// Does what [`load_program`] does, with dependencies that were already fetched
/// from their URLs.
///
/// # Errors
/// Reports [`load_program`] errors and unresolved URL dependencies.
pub fn load_program_using(
    entry: &Path,
    prelude: &Path,
    host: &Path,
    packages: Packages,
) -> Result<LoadedProgram, Diagnostic> {
    Loader::standard(prelude, &packages)?.load_package(entry, host, packages)
}

#[derive(Clone, Debug)]
struct Root {
    directory: PathBuf,
    dependencies: HashMap<String, PathBuf>,
    package: usize,
}

enum Loading<'a> {
    Standard(Root),
    Package(Root),
    Within(&'a Root),
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct StandardModule {
    module: ModuleId,
    prelude: ModuleId,
    path: PathBuf,
}

struct ImportPath {
    item_index: usize,
    span: Span,
    parts: Vec<String>,
    part_spans: Vec<Span>,
}

impl ImportPath {
    fn path_span(&self) -> Span {
        let [first, last] = [0, self.part_spans.len() - 1].map(|at| self.part_spans[at]);
        first.through(last)
    }
}

/// The part of an import path, by its index, that names no public module. The
/// module may be private to its package, or it may not exist.
struct NotPublic {
    at: usize,
    /// The module that doesn't export this part.
    outer: ModuleId,
}

/// A lowercase name an import binds: a module, or a value from one.
struct ImportedName {
    span: Span,
    module: Option<ModuleId>,
}

struct LinkedImport {
    item_index: usize,
    dependency: ModuleId,
}

/// A module an import names, and what it exports.
struct ImportedModule<'a> {
    id: ModuleId,
    face: &'a Interface,
    /// All the module's names, exported or not. This is set only if the
    /// importing module is in the same package, so that it could export them.
    own_package: Option<&'a Interface>,
}

#[derive(Clone, Copy)]
struct ImportItem<'a> {
    syntax: &'a Module,
    index: usize,
}

impl<'a> ImportItem<'a> {
    fn declaration(self) -> &'a ImportDecl {
        let Item::Import(import) = &self.syntax.items[self.index] else {
            unreachable!("recorded imports remain imports")
        };
        import
    }

    /// Returns the same name as `local` in an earlier import, if there is one.
    fn earlier(self, local: Name, source: &str) -> Option<Name> {
        self.syntax
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Import(ImportDecl {
                    imported: Imported::Names(exposures),
                    ..
                }) => Some(*exposures),
                _ => None,
            })
            .flat_map(|exposures| &self.syntax.tree[exposures])
            .map(|exposure| exposure.local)
            .take_while(|earlier| earlier.0.start < local.0.start)
            .find(|earlier| earlier.text(source) == local.text(source))
    }
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Loader {
    pub(crate) sources: Sources,
    pub(crate) symbols: Symbols,
    pub(crate) modules: Vec<LoadedModule>,
    packages_of: Vec<usize>,
    #[serde(serialize_with = "crate::sorted::map")]
    loaded: HashMap<PathBuf, ModuleId>,
    /// `None` until the prelude has loaded, so that its own modules don't see
    /// its exports.
    prelude: Option<Interface>,
    /// `None` while the host loads, so that the host can't import itself.
    host: Option<ModuleId>,
    standard_root: Option<PathBuf>,
    packages: usize,
    /// Left out of the snapshot, because each entry supplies its own URL
    /// dependencies.
    #[serde(skip)]
    fetched: Packages,
    standard: Option<StandardModule>,
}

pub(crate) struct LoadedSources<'a> {
    pub(crate) modules: &'a [LoadedModule],
    /// The host is absent while the standard package is loaded alone.
    pub(crate) host: Option<ModuleId>,
    pub(crate) sources: &'a Sources,
    pub(crate) symbols: &'a mut Symbols,
}

impl Loader {
    /// Loads the standard package from its root, `faun.fn`. Every module sees
    /// what `prelude.fn` exports without importing it.
    pub(crate) fn standard(root_path: &Path, packages: &Packages) -> Result<Self, Diagnostic> {
        let mut loader = Self {
            fetched: packages.only_open(),
            ..Self::default()
        };
        let root = loader.package_at(root_path);
        let module = loader.load_module(root_path, Loading::Standard(root.clone()))?;
        let prelude_path = root_path.with_file_name("prelude.fn");
        let prelude = loader.load_module(&prelude_path, Loading::Within(&root))?;
        loader.prelude = Some((*loader.modules[prelude.index()].public).clone());
        loader.standard = Some(StandardModule {
            module,
            prelude,
            path: root_path.to_path_buf(),
        });
        Ok(loader)
    }

    pub(crate) fn view(&self) -> Modules<'_> {
        Modules {
            symbols: &self.symbols,
            modules: &self.modules,
            prelude: self.prelude(),
        }
    }

    pub(crate) fn parts(&mut self) -> LoadedSources<'_> {
        LoadedSources {
            modules: &self.modules,
            host: self.host,
            sources: &self.sources,
            symbols: &mut self.symbols,
        }
    }

    /// Drops the syntax of the modules loaded so far. Modules loaded later need
    /// only their interfaces.
    pub(crate) fn forget_syntax(&mut self) {
        for module in &mut self.modules {
            module.syntax.items = Vec::new();
            module.syntax.tree = Tree::default();
        }
    }

    pub(crate) const fn prelude(&self) -> ModuleId {
        self.standard
            .as_ref()
            .expect("the standard package loads first")
            .prelude
    }

    pub(crate) fn contains(&self, path: &Path) -> bool {
        crate::standard::built_in(path).map_or_else(
            || {
                path.canonicalize()
                    .is_ok_and(|path| self.loaded.contains_key(&path))
            },
            |_| self.loaded.contains_key(path),
        )
    }

    pub(crate) fn load_package(
        mut self,
        entry: &Path,
        host: &Path,
        packages: Packages,
    ) -> Result<LoadedProgram, Diagnostic> {
        let prelude = self.prelude();
        let host_id = match self.host {
            Some(host) => host,
            None => self.load_host(host)?,
        };
        self.fetched = packages;
        let root = self.package_at(entry);
        let entry_id = self.load_module(entry, Loading::Package(root))?;
        Ok(self.into_loaded_program(entry_id, prelude, host_id))
    }

    /// Loads the package of the target's host, which modules import as
    /// `faun.host`.
    pub(crate) fn load_host(&mut self, host: &Path) -> Result<ModuleId, Diagnostic> {
        let root = self.package_at(host);
        let id = self.load_module(host, Loading::Package(root))?;
        self.host = Some(id);
        Ok(id)
    }

    pub(crate) const fn host(&self) -> Option<ModuleId> {
        self.host
    }

    /// The modules of the package that `module` is in.
    pub(crate) fn modules_beside(&self, module: ModuleId) -> Vec<ModuleId> {
        let package = self.packages_of[module.index()];
        let modules = self.modules.iter().zip(&self.packages_of);
        modules
            .filter(|&(_, &of)| of == package)
            .map(|(module, _)| module.id)
            .collect()
    }

    fn package_at(&mut self, path: &Path) -> Root {
        self.packages += 1;
        Root {
            directory: path
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf(),
            dependencies: HashMap::default(),
            package: self.packages,
        }
    }

    fn into_loaded_program(
        self,
        entry: ModuleId,
        prelude: ModuleId,
        host: ModuleId,
    ) -> LoadedProgram {
        let package = self.modules_beside(entry);
        let target = self.modules_beside(host);
        // Packages are numbered in the order they load, and those of the
        // library load before the entry's.
        let first = self.packages_of[entry.index()];
        let modules = self.modules.iter().zip(&self.packages_of);
        let library = modules.filter(|&(_, &of)| of < first);
        let library = library.map(|(module, _)| module.id).collect();
        LoadedProgram {
            sources: self.sources,
            symbols: self.symbols,
            modules: self.modules,
            entry,
            package,
            prelude,
            host,
            target,
            library,
        }
    }

    fn root(
        &self,
        loading: Loading<'_>,
        syntax: &Module,
        path: &Path,
        text: &Source,
    ) -> Result<Root, Diagnostic> {
        match loading {
            Loading::Within(root) => {
                if let Some(header) = headers(syntax).next() {
                    return Err(LoadError::HeaderInsidePackage.at(text, header.span));
                }
                Ok(root.clone())
            }
            Loading::Package(mut root) | Loading::Standard(mut root) => {
                let Some(header) = package_header(syntax, text)? else {
                    return Ok(root);
                };
                let directory = path.parent().unwrap_or_else(|| Path::new("."));
                let mut named = HashMap::default();
                for dependency in header_fields(header, &syntax.tree, text)? {
                    let name = dependency.name.text(text.text()).to_owned();
                    let written = decoded(&syntax.tree[dependency.path], text);
                    let reject = |error: LoadError| error.at(text, dependency.span);
                    let module = if url_scheme(&written).is_some() {
                        PackageUrl::parse(&written).map_err(|error| {
                            reject(LoadError::Dependency(PackageError::Url {
                                dependency: name.clone(),
                                error,
                            }))
                        })?;
                        self.fetched
                            .root(&written)
                            .ok_or_else(|| {
                                reject(LoadError::UnfetchedDependency { name: name.clone() })
                            })?
                            .to_path_buf()
                    } else {
                        let base = crate::standard::join(directory, &written);
                        module_base(directory, &base).map_err(|error| {
                            let has_main = crate::standard::is_module(&base.join("main.fn"));
                            reject(LoadError::DependencyModule {
                                name: name.clone(),
                                error,
                                main: has_main.then(|| format!("{written}/main")),
                            })
                        })?
                    };
                    if let Some(&first) = named.get(&name) {
                        return Err(reject(LoadError::RepeatedDependency { name, first }));
                    }
                    named.insert(name.clone(), dependency.name.0);
                    root.dependencies.insert(name, module);
                }
                Ok(root)
            }
        }
    }

    /// Follows a path such as `lib.inner.tools` from the module `root`. Each
    /// part after the first is a module that the one before it exports.
    fn exported_module(&self, root: ModuleId, path: &[String]) -> Result<ModuleId, NotPublic> {
        let mut module = root;
        for (at, name) in path.iter().enumerate().skip(1) {
            module = self
                .symbols
                .find(name)
                .and_then(|name| self.modules[module.index()].public.modules.get(&name))
                .copied()
                .ok_or(NotPublic { at, outer: module })?;
        }
        Ok(module)
    }

    /// Returns whether `path` names a module of another package. For a
    /// dependency, only a path to its root counts, because its other modules
    /// may not be loaded yet.
    fn can_import_package(&self, root: &Root, path: &[String]) -> bool {
        if path[0] == "faun"
            && let Some(standard) = &self.standard
        {
            return path == ["faun", "host"] && self.host.is_some()
                || self.exported_module(standard.module, path).is_ok();
        }
        path.len() == 1 && root.dependencies.contains_key(&path[0])
    }

    fn not_public(
        &self,
        root: ModuleId,
        path: &[String],
        &NotPublic { at, outer }: &NotPublic,
    ) -> LoadError {
        let package = path[..at].join(".");
        let module = path[at].clone();
        let directory = self.modules[root.index()].path.parent();
        // Deeper in the path, a module's public name need not match its file,
        // so only the first part after the package is looked up.
        let exists = at == 1
            && directory.is_some_and(|directory| module_path(directory, &path[1..2]).is_ok());
        if exists {
            return LoadError::PrivateModule { package, module };
        }
        let exported = &self.modules[outer.index()].public.modules;
        let host = (package == "faun").then_some("host");
        let names = exported.keys().map(|&name| self.symbols.text(name));
        let similar = closest(&module, names.chain(host)).map(str::to_owned);
        LoadError::MissingModule {
            package,
            module,
            similar,
        }
    }

    /// Returns the path to show for a module. A standard module is shown under
    /// `faun/`, wherever the library is installed.
    fn shown(&self, path: &Path) -> PathBuf {
        if let Some(root) = &self.standard_root
            && let Ok(relative) = path.strip_prefix(root)
        {
            return Path::new("faun").join(relative);
        }
        path.to_path_buf()
    }

    fn namespace(&self, path: &Path, id: ModuleId) -> String {
        if let Some(root) = &self.standard_root
            && let Ok(relative) = path.strip_prefix(root)
        {
            let mut name = relative
                .with_extension("")
                .to_string_lossy()
                .replace(['/', '\\', '-'], "_");
            if name == "faun" {
                "root".clone_into(&mut name);
            }
            return format!("Mfaun_{name}");
        }
        format!("M{}", id.index())
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct LanguageVersion {
    major: u64,
    minor: u64,
}

fn language_version() -> LanguageVersion {
    let part = |text: &str| {
        text.parse()
            .expect("Cargo writes a version's parts as numbers")
    };
    LanguageVersion {
        major: part(env!("CARGO_PKG_VERSION_MAJOR")),
        minor: part(env!("CARGO_PKG_VERSION_MINOR")),
    }
}

fn headers(module: &Module) -> impl Iterator<Item = &HeaderDecl> {
    module.items.iter().filter_map(|item| match item {
        Item::Header(header) => Some(header),
        _ => None,
    })
}

/// Returns the header of a package's root module, which must come before
/// everything else in it.
pub(crate) fn package_header<'a>(
    root: &'a Module,
    file: &Source,
) -> Result<Option<&'a HeaderDecl>, Diagnostic> {
    let mut headers = headers(root);
    let Some(header) = headers.next() else {
        return Ok(None);
    };
    if !matches!(root.items.first(), Some(Item::Header(_))) {
        return Err(LoadError::HeaderNotFirst.at(file, header.span));
    }
    if let Some(second) = headers.next() {
        let first = header.span;
        return Err(LoadError::RepeatedHeader { first }.at(file, second.span));
    }
    Ok(Some(header))
}

/// Returns the dependencies in a header. The language version that the header
/// asks for must be the installed one or an older one.
pub(crate) fn header_fields<'a>(
    header: &HeaderDecl,
    tree: &'a Tree,
    file: &Source,
) -> Result<Vec<&'a Dependency>, Diagnostic> {
    let text = file.text();
    let mut seen = HashMap::default();
    let mut dependencies = Vec::new();
    for field in &tree[header.fields] {
        let name = field.name.text(text);
        let reject = |error: LoadError| error.at(file, field.span);
        if let Some(first) = seen.insert(name, field.name.0) {
            return Err(reject(LoadError::RepeatedHeaderField {
                field: name.to_owned(),
                first,
            }));
        }
        match (name, &field.value) {
            ("faun", HeaderValue::Text(written)) => {
                let written = decoded(&tree[*written], file);
                let required_version = written
                    .split_once('.')
                    .and_then(|(major, minor)| {
                        let number = |part: &str| {
                            (!part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit()))
                                .then(|| part.parse::<u64>().ok())
                                .flatten()
                        };
                        Some(LanguageVersion {
                            major: number(major)?,
                            minor: number(minor)?,
                        })
                    })
                    .ok_or_else(|| {
                        reject(LoadError::NotVersion {
                            written: written.clone(),
                        })
                    })?;
                let installed = language_version();
                if required_version > installed {
                    let LanguageVersion { major, minor } = installed;
                    return Err(reject(LoadError::NewerVersion {
                        written,
                        installed: format!("{major}.{minor}"),
                    }));
                }
            }
            ("uses", HeaderValue::Packages(packages)) => {
                for dependency in &tree[*packages] {
                    if dependency.name.text(text) == "faun" {
                        return Err(LoadError::DependencyNamedAsLibrary.at(file, dependency.name.0));
                    }
                }
                dependencies.extend(&tree[*packages]);
            }
            ("faun", HeaderValue::Packages(_)) => {
                return Err(reject(LoadError::VersionAsPackages));
            }
            ("uses", HeaderValue::Text(written)) => {
                return Err(reject(LoadError::PackagesAsText {
                    field: name.to_owned(),
                    written: decoded(&tree[*written], file),
                }));
            }
            _ => {
                return Err(LoadError::UnknownHeaderField {
                    field: name.to_owned(),
                    similar: closest(name, ["faun", "uses"]),
                }
                .at(file, field.name.0));
            }
        }
    }
    Ok(dependencies)
}

/// A string's text, its escapes decoded.
pub(crate) fn decoded(parts: &[Span], file: &Source) -> String {
    parts
        .iter()
        .map(|part| {
            crate::literal::decode_text(part.text(file.text()))
                .expect("literals were validated while parsing")
        })
        .collect()
}

fn import_paths(syntax: &Module, file: &Source) -> Vec<ImportPath> {
    syntax
        .items
        .iter()
        .enumerate()
        .filter_map(|(index, item)| match item {
            Item::Import(import) => Some(ImportPath {
                item_index: index,
                span: import.span,
                parts: syntax.tree[import.path]
                    .iter()
                    .map(|part| part.text(file.text()).to_owned())
                    .collect(),
                part_spans: syntax.tree[import.path].iter().map(|part| part.0).collect(),
            }),
            _ => None,
        })
        .collect()
}

fn read_source(path: &Path, built_in: Option<&str>) -> Result<String, Diagnostic> {
    if let Some(text) = built_in {
        return Ok(text.to_owned());
    }
    // Reading a device or a pipe may block indefinitely.
    if !path.is_file() {
        return Err(not_a_file(path));
    }
    fs::read_to_string(path).map_err(|error| cannot_read(path, error))
}

/// Returns the path to look `folder` up by. The folder of `main.fn` is an empty
/// path, which the system finds only as `.`.
fn existing_folder(folder: &Path) -> &Path {
    if folder.as_os_str().is_empty() {
        Path::new(".")
    } else {
        folder
    }
}

fn module_path(root: &Path, parts: &[String]) -> Result<PathBuf, ModuleFileError> {
    let joined = parts
        .iter()
        .fold(root.to_path_buf(), |path, part| path.join(part));
    module_base(root, &joined)
}

/// Returns whether `importer` could import `name` as another file of its own
/// package. The file is looked up beside the package's root.
pub(crate) fn is_module_of(
    package: &[ModuleId],
    modules: &[LoadedModule],
    importer: ModuleId,
    name: &str,
) -> bool {
    // A package's root is the first of its modules to load.
    let Some(root) = package.first() else {
        return false;
    };
    let directory = modules[root.index()].path.parent();
    package.contains(&importer)
        && directory
            .and_then(|directory| module_path(directory, &[name.to_owned()]).ok())
            .is_some_and(|path| path != modules[importer.index()].path)
}

/// Returns the scheme of a URL, such as `https` for `https://example.com/foo`.
/// A scheme is a letter followed by letters, digits, `+`, `-` or `.`.
pub(crate) fn url_scheme(written: &str) -> Option<&str> {
    let (scheme, _) = written.split_once("://")?;
    let mut characters = scheme.chars();
    let first = characters.next()?;
    let rest_fits = characters.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'));
    (first.is_ascii_alphabetic() && rest_fits).then_some(scheme)
}

/// Finds the file of a module from its path without an extension. For
/// `lib/json`, the file is `lib/json.fn` or `lib/json/json.fn`, and it's an
/// error if both exist.
///
/// The error shows both paths relative to `from`.
pub(crate) fn module_base(from: &Path, joined: &Path) -> Result<PathBuf, ModuleFileError> {
    let mut file = joined.file_name().unwrap_or_default().to_owned();
    file.push(".fn");
    let flat = joined.with_file_name(&file);
    let nested = joined.join(&file);
    let shown = |path: &Path| {
        let relative = path.strip_prefix(from).unwrap_or(path);
        relative.display().to_string()
    };
    match (
        crate::standard::is_module(&flat),
        crate::standard::is_module(&nested),
    ) {
        (true, false) => Ok(flat),
        (false, true) => Ok(nested),
        (true, true) => Err(ModuleFileError::Ambiguous {
            flat: shown(&flat),
            nested: shown(&nested),
        }),
        (false, false) => Err(ModuleFileError::Missing {
            flat: shown(&flat),
            nested: shown(&nested),
        }),
    }
}

fn declarations(
    module: &Module,
    file: &Source,
    namespace: Symbol,
    symbols: &mut Symbols,
) -> Result<Interface, Diagnostic> {
    let source = file.text();
    let namespace = symbols.text(namespace).to_owned();
    let mut own = Interface::default();
    for item in &module.items {
        match item {
            Item::Data(data) => {
                declare_data(&mut own, module, data, file, &namespace, symbols)?;
            }
            // A constraint alias is exported and imported like a type alias, so
            // both share the types' namespace. Neither has constructors or
            // methods.
            Item::Alias(AliasDecl {
                name,
                params: parameters,
                ..
            })
            | Item::Constraints(ConstraintAliasDecl {
                name, parameters, ..
            }) => {
                let local = symbols.intern(name.text(source));
                if own.types.contains_key(&local) {
                    return Err(repeated_type(module, *name, file));
                }
                let canonical = symbols.intern(&format!("{namespace}$${}", name.text(source)));
                own.types.insert(
                    local,
                    TypeBinding {
                        canonical,
                        constructors: HashMap::default(),
                        methods: HashMap::default(),
                        parameters: parameter_names(&module.tree[*parameters], source, symbols),
                        kind: if matches!(item, Item::Alias(_)) {
                            TypeKind::Alias
                        } else {
                            TypeKind::Constraints
                        },
                    },
                );
            }
            Item::Signature(signature) => {
                declare_value(&mut own, signature.name, source, &namespace, symbols);
            }
            Item::Clause(clause) => {
                declare_value(&mut own, clause.name, source, &namespace, symbols);
            }
            // No code can refer to an expectation by name.
            Item::Header(_) | Item::Import(_) | Item::Exports(_) | Item::Expect(_) => {}
            Item::Error(_) => unreachable!("a module that did not parse is not loaded"),
        }
    }
    let written = module.items.iter().filter_map(|item| match item {
        Item::Signature(signature) => Some(Written::Signature(signature.name)),
        Item::Clause(clause) if clause.patterns.is_empty() => Some(Written::Value(clause.name)),
        _ => None,
    });
    reject_repeated(written, file)?;
    let lines = module.items.iter().map(|item| match item {
        Item::Signature(signature) => Line::Signature(signature.name),
        Item::Clause(clause) => Line::Clause(clause.name),
        Item::Expect(expect) => Line::Expect(expect.name.0),
        _ => Line::Other,
    });
    reject_apart(lines, file)?;
    Ok(own)
}

/// A line that a module or a type's block can have only once for each name.
#[derive(Clone, Copy)]
enum Written {
    Signature(Name),
    Value(Name),
}

fn reject_repeated(
    written: impl Iterator<Item = Written>,
    file: &Source,
) -> Result<(), Diagnostic> {
    let mut signatures = HashMap::default();
    let mut values = HashMap::default();
    for written in written {
        let (name, seen) = match written {
            Written::Signature(name) => (name, &mut signatures),
            Written::Value(name) => (name, &mut values),
        };
        let spelling = name.text(file.text());
        if let Some(first) = seen.insert(spelling, name) {
            let name_text = spelling.to_owned();
            let first = first.0;
            let error = match written {
                Written::Signature(_) => LoadError::RepeatedSignature {
                    name: name_text,
                    first,
                },
                Written::Value(_) => LoadError::RepeatedValue {
                    name: name_text,
                    first,
                },
            };
            return Err(error.at(file, name.0));
        }
    }
    Ok(())
}

fn parameter_names(parameters: &[Name], source: &str, symbols: &mut Symbols) -> Vec<Symbol> {
    parameters
        .iter()
        .map(|parameter| symbols.intern(parameter.text(source)))
        .collect()
}

fn declare_data(
    own: &mut Interface,
    module: &Module,
    data: &DataDecl,
    file: &Source,
    namespace: &str,
    symbols: &mut Symbols,
) -> Result<(), Diagnostic> {
    let tree = &module.tree;
    let source = file.text();
    let local = symbols.intern(data.name.text(source));
    if own.types.contains_key(&local) {
        return Err(repeated_type(module, data.name, file));
    }
    let canonical = symbols.intern(&format!("{namespace}$${}", data.name.text(source)));
    let mut binding = TypeBinding {
        canonical,
        constructors: HashMap::default(),
        methods: HashMap::default(),
        parameters: parameter_names(&tree[data.params], source, symbols),
        kind: TypeKind::Data,
    };
    match &data.representation {
        DataRepresentation::Sum(constructors) => {
            for constructor in &tree[*constructors] {
                let spelling = symbols.intern(constructor.name.text(source));
                let canonical = symbols.intern(&format!(
                    "{namespace}$${}$${}",
                    data.name.text(source),
                    constructor.name.text(source)
                ));
                if binding.constructors.insert(spelling, canonical).is_some() {
                    let word = constructor.name.text(source);
                    let first = tree[*constructors]
                        .iter()
                        .find(|first| first.name.text(source) == word)
                        .unwrap_or(constructor);
                    return Err(LoadError::RepeatedConstructor {
                        owner: data.name.text(source).to_owned(),
                        constructor: word.to_owned(),
                        first: first.name.0,
                    }
                    .at(file, constructor.name.0));
                }
                claim(&mut own.constructors, spelling, canonical);
            }
        }
        DataRepresentation::Wrapper(representation) => {
            intern_record_fields(tree, *representation, source, symbols);
            let canonical = symbols.intern(&format!(
                "{namespace}$${}$${}",
                data.name.text(source),
                data.name.text(source)
            ));
            binding.constructors.insert(local, canonical);
            claim(&mut own.constructors, local, canonical);
        }
    }
    let written = tree[data.methods].iter().filter_map(|method| match method {
        MethodItem::Signature(signature) => Some(Written::Signature(signature.name)),
        MethodItem::Clause(clause) if clause.patterns.is_empty() => {
            Some(Written::Value(clause.name))
        }
        _ => None,
    });
    reject_repeated(written, file)?;
    let lines = tree[data.methods].iter().map(|method| match method {
        MethodItem::Signature(signature) => Line::Signature(signature.name),
        MethodItem::Clause(clause) => Line::Clause(clause.name),
        MethodItem::Expect(expect) => Line::Expect(expect.name.0),
        MethodItem::Error(_) => Line::Other,
    });
    reject_apart(lines, file)?;
    for method in &tree[data.methods] {
        let method_name = match method {
            MethodItem::Signature(signature) => signature.name,
            MethodItem::Clause(clause) => clause.name,
            // No code can refer to an example by name.
            MethodItem::Expect(_) => continue,
            MethodItem::Error(_) => unreachable!("a module that did not parse is not loaded"),
        };
        let spelling = symbols.intern(method_name.text(source));
        let canonical = symbols.intern(&format!(
            "{namespace}$${}.{}",
            data.name.text(source),
            method_name.text(source)
        ));
        binding.methods.insert(spelling, canonical);
    }
    // A type with a `compare` has an `equals` even if it declares none. The
    // derived one tests whether `compare` returns `Eq`.
    let compare = symbols.intern("compare");
    let equals = symbols.intern("equals");
    if binding.methods.contains_key(&compare) && !binding.methods.contains_key(&equals) {
        let canonical = symbols.intern(&format!("{namespace}$${}.equals", data.name.text(source)));
        binding.methods.insert(equals, canonical);
    }
    own.types.insert(local, binding);
    Ok(())
}

fn intern_record_fields(tree: &Tree, ty: TypeId, source: &str, symbols: &mut Symbols) {
    let each = |types: &[TypeId], symbols: &mut Symbols| {
        for &part in types {
            intern_record_fields(tree, part, source, symbols);
        }
    };
    match tree[ty] {
        Type::Named { arguments, .. } => each(&tree[arguments], symbols),
        Type::Tuple { members, .. } => each(&tree[members], symbols),
        Type::Function {
            parameters, result, ..
        } => {
            each(&tree[parameters], symbols);
            intern_record_fields(tree, result, source, symbols);
        }
        Type::Variants { constructors, .. } => {
            for constructor in &tree[constructors] {
                each(&tree[constructor.fields], symbols);
            }
        }
        Type::Record { fields, .. } => {
            for field in &tree[fields] {
                symbols.intern(field.name.text(source));
                intern_record_fields(tree, field.ty, source, symbols);
            }
        }
        Type::Hole { .. } => {}
    }
}

fn repeated_type(module: &Module, name: Name, file: &Source) -> Diagnostic {
    let text = name.text(file.text());
    let first = declared_type(module, text, file.text()).unwrap_or(name);
    LoadError::RepeatedType {
        name: text.to_owned(),
        first: first.0,
    }
    .at(file, name.0)
}

fn declared_type(module: &Module, name: &str, source: &str) -> Option<Name> {
    module
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Data(DataDecl { name, .. })
            | Item::Alias(AliasDecl { name, .. })
            | Item::Constraints(ConstraintAliasDecl { name, .. }) => Some(*name),
            _ => None,
        })
        .find(|declared| declared.text(source) == name)
}

fn declare_value(
    own: &mut Interface,
    name: Name,
    source: &str,
    namespace: &str,
    symbols: &mut Symbols,
) {
    let local = symbols.intern(name.text(source));
    let canonical = symbols.intern(&format!("{namespace}$${}", name.text(source)));
    own.values.insert(local, canonical);
}

fn exports(
    module: &Module,
    file: &Source,
    scope: &Interface,
    prelude: Option<&Interface>,
    symbols: &mut Symbols,
) -> Result<Interface, Diagnostic> {
    let source = file.text();
    let mut declarations: Vec<&Export> = Vec::new();
    for item in &module.items {
        if let Item::Exports(exports) = item {
            let listed = &module.tree[exports.exports];
            reject_repeated_in(NameList::Export, listed.iter().map(|each| each.name), file)?;
            declarations.extend(listed);
        }
    }
    if declarations.is_empty() {
        return Ok(Interface::default());
    }
    let mut public = Interface::default();
    for export in declarations {
        let local = symbols.intern(export.name.text(source));
        if export.constructors
            && let Some(named) = unconstructed(scope, local)
        {
            return Err(LoadError::NoConstructors {
                named,
                name: export.name.text(source).to_owned(),
                module: None,
            }
            .at(file, export.name.0));
        }
        if let Some(&canonical) = scope.values.get(&local) {
            public.values.insert(local, canonical);
        }
        if let Some(binding) = scope.types.get(&local) {
            if export.constructors && binding.constructors.is_empty() {
                return Err(LoadError::SealedConstructors {
                    name: export.name.text(source).to_owned(),
                    module: None,
                }
                .at(file, export.name.0));
            }
            let mut visible = binding.clone();
            if !export.constructors {
                visible.constructors.clear();
            }
            public.types.insert(local, visible.clone());
            if export.constructors {
                for (&name, &canonical) in &visible.constructors {
                    claim(&mut public.constructors, name, canonical);
                }
            }
        }
        if let Some(&module) = scope.modules.get(&local) {
            public.modules.insert(local, module);
        }
        if !scope.values.contains_key(&local)
            && !scope.types.contains_key(&local)
            && !scope.modules.contains_key(&local)
        {
            let name = export.name.text(source);
            return Err(LoadError::UnknownExport {
                name: name.to_owned(),
                owner: constructor_owner(module, name, source),
                similar: similar::exported_name(name, scope, prelude, symbols),
            }
            .at(file, export.name.0));
        }
    }
    Ok(public)
}

/// Returns the kind of thing that `name` means in `scope` if it can't have
/// constructors: an alias, a value or a module.
fn unconstructed(scope: &Interface, name: Symbol) -> Option<Unconstructed> {
    if scope.types.get(&name).is_some_and(TypeBinding::is_alias) {
        Some(Unconstructed::Alias)
    } else if scope.values.contains_key(&name) {
        Some(Unconstructed::Value)
    } else if scope.modules.contains_key(&name) {
        Some(Unconstructed::Module)
    } else {
        None
    }
}

fn reject_repeated_in(
    list: NameList,
    names: impl Iterator<Item = Name>,
    file: &Source,
) -> Result<(), Diagnostic> {
    let mut seen = HashMap::default();
    for name in names {
        let text = name.text(file.text());
        if let Some(first) = seen.insert(text, name.0) {
            let name_text = text.to_owned();
            return Err(LoadError::RepeatedInList {
                list,
                name: name_text,
                first,
            }
            .at(file, name.0));
        }
    }
    Ok(())
}

/// The type of `module` that declares `constructor`.
fn constructor_owner(module: &Module, constructor: &str, source: &str) -> Option<String> {
    module.items.iter().find_map(|item| match item {
        Item::Data(DataDecl {
            name,
            representation: DataRepresentation::Sum(constructors),
            ..
        }) => module.tree[*constructors]
            .iter()
            .any(|declared| declared.name.text(source) == constructor)
            .then(|| name.text(source).to_owned()),
        _ => None,
    })
}

pub(crate) fn name_clash(
    clash: Clash,
    symbols: &Symbols,
    file: &Source,
    syntax: &Module,
) -> Diagnostic {
    let name = symbols.text(clash.name);
    let namespace = clash.namespace;
    let source = file.text();
    let declared = syntax.items.iter().find_map(|item| {
        let declared = match (namespace, item) {
            (Namespace::Type, Item::Data(data)) => data.name,
            (
                Namespace::Type,
                Item::Alias(AliasDecl { name, .. })
                | Item::Constraints(ConstraintAliasDecl { name, .. }),
            ) => *name,
            (Namespace::Value | Namespace::Module, Item::Signature(signature)) => signature.name,
            (Namespace::Value | Namespace::Module, Item::Clause(clause)) => clause.name,
            _ => return None,
        };
        (declared.text(source) == name).then_some(declared.0)
    });
    let imported_module = syntax.items.iter().find_map(|item| match item {
        Item::Import(ImportDecl {
            imported: Imported::Module,
            path,
            ..
        }) => {
            let path = &syntax.tree[*path];
            let last = path.last()?;
            (last.text(source) == name).then(|| (last.0, dotted(path, source)))
        }
        _ => None,
    });
    if let Some((module, path)) = imported_module {
        let name = name.to_owned();
        let Some(declared) = declared else {
            return LoadError::ModuleInPrelude { name, path }.at(file, module);
        };
        return LoadError::NameOfModule {
            name,
            other: OtherName::Declaration,
            import: module,
        }
        .at(file, declared);
    }
    let imported = syntax.items.iter().find_map(|item| match item {
        Item::Import(ImportDecl {
            imported: Imported::Names(exposures),
            path,
            ..
        }) => {
            let exposure = syntax.tree[*exposures]
                .iter()
                .find(|exposure| exposure.local.text(source) == name)?;
            let module = syntax.tree[*path]
                .last()
                .map_or("other", |part| part.text(source));
            Some((exposure.local.0, module, exposure.constructors))
        }
        _ => None,
    });
    let name = name.to_owned();
    let Some(declared) = declared else {
        let (imported, ..) = imported.expect("a module declares or imports each of its names");
        return LoadError::ImportedInPrelude { namespace, name }.at(file, imported);
    };
    let Some((imported, module, constructors)) = imported else {
        return LoadError::DeclaredInPrelude { namespace, name }.at(file, declared);
    };
    // The new name must keep the `!` and the case of the first letter, so a
    // type gets a capitalised prefix and a value a lowercase one.
    let local = if namespace == Namespace::Type {
        format!("{}{name}", capitalised_words(module))
    } else {
        format!("{module}_{name}")
    };
    let constructors = if constructors { ".*" } else { "" };
    let renamed = format!("{name}{constructors}: {local}");
    LoadError::ImportedAndDeclared {
        namespace,
        name,
        import: imported,
        renamed,
    }
    .at(file, declared)
}

fn import_cycle(modules: &[PathBuf]) -> Diagnostic {
    let modules = modules
        .iter()
        .chain(modules.first())
        .map(|path| {
            path.file_stem()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    LoadError::ImportCycle { modules }.unplaced()
}

/// Reports two imports that bind one name, where at least one binds a module.
fn module_name_clash(
    imports: &[LinkedImport],
    syntax: &Module,
    file: &Source,
) -> Option<Diagnostic> {
    let source = file.text();
    let mut bound: HashMap<&str, ImportedName> = HashMap::default();
    for import in imports {
        let Item::Import(declaration) = &syntax.items[import.item_index] else {
            unreachable!("recorded imports remain imports")
        };
        let (names, module) = match declaration.imported {
            Imported::Module => {
                let last = syntax.tree[declaration.path].last().copied();
                (last.into_iter().collect(), Some(import.dependency))
            }
            Imported::Names(exposures) => {
                let locals = syntax.tree[exposures].iter().map(|exposure| exposure.local);
                (locals.collect::<Vec<_>>(), None)
            }
        };
        for name in names {
            let text = name.text(source);
            let later = ImportedName {
                span: name.0,
                module,
            };
            let Some(earlier) = bound.get(text) else {
                bound.insert(text, later);
                continue;
            };
            if earlier.module == later.module {
                continue;
            }
            // An import can rename a value but not a module, so mark the value
            // if one of the two is a value.
            let (module, other) = if later.module.is_some() && earlier.module.is_none() {
                (&later, earlier)
            } else {
                (earlier, &later)
            };
            let error = LoadError::NameOfModule {
                name: text.to_owned(),
                other: if other.module.is_some() {
                    OtherName::Module
                } else {
                    OtherName::ImportedName
                },
                import: module.span,
            };
            return Some(error.at(file, other.span));
        }
    }
    None
}

fn dotted(path: &[Name], source: &str) -> String {
    let parts: Vec<_> = path.iter().map(|part| part.text(source)).collect();
    parts.join(".")
}

fn expose_import(
    scope: &mut Interface,
    ImportedModule {
        id: module,
        face,
        own_package,
    }: ImportedModule<'_>,
    item: ImportItem<'_>,
    file: &Source,
    symbols: &mut Symbols,
) -> Result<(), Diagnostic> {
    let source = file.text();
    let import = item.declaration();
    let tree = &item.syntax.tree;
    let module_path = || dotted(&tree[import.path], source);
    let exposures = match import.imported {
        Imported::Names(exposures) => exposures,
        Imported::Module => {
            let last = *tree[import.path].last().expect("an import names a module");
            let name = symbols.intern(last.text(source));
            if scope.values.contains_key(&name) {
                return Err(LoadError::ModuleInPrelude {
                    name: last.text(source).to_owned(),
                    path: module_path(),
                }
                .at(file, last.0));
            }
            scope.modules.insert(name, module);
            return Ok(());
        }
    };
    let exported = tree[exposures].iter().map(|exposure| exposure.exported);
    reject_repeated_in(NameList::Import, exported, file)?;
    for exposure in &tree[exposures] {
        renamed_alike(exposure, file)?;
        let exported = symbols.intern(exposure.exported.text(source));
        if exposure.constructors {
            constructed(face, exposure, exported, &module_path(), file)?;
        }
        let local = symbols.intern(exposure.local.text(source));
        let imported_twice = |namespace| {
            let local = exposure.local;
            let name = local.text(source).to_owned();
            match item.earlier(local, source) {
                Some(earlier) => LoadError::ImportedTwice {
                    namespace,
                    name,
                    first: earlier.0,
                }
                .at(file, local.0),
                None => LoadError::ImportedInPrelude { namespace, name }.at(file, local.0),
            }
        };
        let mut found = false;
        if let Some(&canonical) = face.values.get(&exported) {
            if scope
                .values
                .insert(local, canonical)
                .is_some_and(|previous| previous != canonical)
            {
                return Err(imported_twice(Namespace::Value));
            }
            found = true;
        }
        if let Some(binding) = face.types.get(&exported) {
            // The type keeps the constructors that its module exports, so
            // `Type.Ctor` works. Only `Type.*` also brings `Ctor` into scope by
            // itself.
            let imported = binding.clone();
            if let Some(previous) = scope.types.get(&local)
                && previous.canonical != imported.canonical
            {
                return Err(imported_twice(Namespace::Type));
            }
            if exposure.constructors && imported.constructors.is_empty() {
                return Err(LoadError::SealedConstructors {
                    name: exposure.exported.text(source).to_owned(),
                    module: Some(module_path()),
                }
                .at(file, exposure.exported.0));
            }
            if exposure.constructors {
                for (&name, &canonical) in &imported.constructors {
                    claim(&mut scope.constructors, name, canonical);
                }
            }
            scope.types.insert(local, imported);
            found = true;
        }
        // If a module exports `Shape.*`, its constructor `Circle` can be
        // imported by itself, without `Shape` or the other constructors.
        if !exposure.constructors
            && let Some(claimants) = face.constructors.get(&exported)
        {
            for &canonical in claimants {
                claim(&mut scope.constructors, local, canonical);
            }
            found = true;
        }
        if !found {
            let module = module_path();
            let has = |names: &Interface| {
                names.values.contains_key(&exported) || names.types.contains_key(&exported)
            };
            // `own_package` also contains the prelude's names, which every
            // module has in scope. They aren't private to that module.
            let cause = if own_package.is_some_and(has) && !has(scope) {
                NotExportedCause::Private
            } else if face.modules.contains_key(&exported) {
                NotExportedCause::Module
            } else {
                let similar = similar::imported_name(exposure, face, source, symbols);
                NotExportedCause::Unknown { similar }
            };
            return Err(LoadError::NotExported {
                module,
                name: exposure.exported.text(source).to_owned(),
                cause,
            }
            .at(file, exposure.exported.0));
        }
    }
    Ok(())
}

/// Rejects `x.*` in an import if the module exports `x` as an alias, a value or
/// a constructor.
fn constructed(
    face: &Interface,
    exposure: &Exposure,
    exported: Symbol,
    module: &str,
    file: &Source,
) -> Result<(), Diagnostic> {
    let name = exposure.exported.text(file.text()).to_owned();
    let module = module.to_owned();
    let error = match unconstructed(face, exported) {
        // The caller reports a module that is named in the braces.
        Some(Unconstructed::Module) => return Ok(()),
        Some(named) => LoadError::NoConstructors {
            named,
            name,
            module: Some(module),
        },
        None if face.types.contains_key(&exported)
            || !face.constructors.contains_key(&exported) =>
        {
            return Ok(());
        }
        None => LoadError::ConstructorAsType { name, module },
    };
    Err(error.at(file, exposure.exported.0))
}

/// Rejects a rename that changes the kind of the name. A capitalised name is a
/// type or a constructor, and a name that ends in `!` is an effect.
fn renamed_alike(exposure: &Exposure, file: &Source) -> Result<(), Diagnostic> {
    let source = file.text();
    let Exposure {
        exported, local, ..
    } = *exposure;
    if exported.is_capitalised(source) == local.is_capitalised(source)
        && exported.is_effect(source) == local.is_effect(source)
    {
        return Ok(());
    }
    let suggested = spelled_like(exported, local, source);
    let exported = exported.text(source);
    let constructors = if exposure.constructors { ".*" } else { "" };
    // The corrected name may be the old one. For `Shape: shape`, it is `Shape`.
    let is_rename_needless = suggested == exported;
    let fixed = if is_rename_needless {
        format!("{exported}{constructors}")
    } else {
        format!("{exported}{constructors}: {suggested}")
    };
    Err(LoadError::RenamedToOtherKind {
        exported: exported.to_owned(),
        local: local.text(source).to_owned(),
        fixed,
        is_rename_needless,
    }
    .at(file, exposure.local.0))
}

/// `local` with the first letter's case and the `!` of `exported`.
fn spelled_like(exported: Name, local: Name, source: &str) -> String {
    let mut characters = local.text(source).trim_end_matches('!').chars();
    let first = characters.next().unwrap_or_default();
    let first = if exported.is_capitalised(source) {
        first.to_ascii_uppercase()
    } else {
        first.to_ascii_lowercase()
    };
    let mark = if exported.is_effect(source) { "!" } else { "" };
    format!("{first}{}{mark}", characters.as_str())
}

/// Joins words in snake case into one capitalised name: `flat_shapes` becomes
/// `FlatShapes`.
fn capitalised_words(words: &str) -> String {
    let mut joined = String::with_capacity(words.len());
    for word in words.split('_') {
        let mut characters = word.chars();
        let Some(first) = characters.next() else {
            continue;
        };
        joined.push(first.to_ascii_uppercase());
        joined.push_str(characters.as_str());
    }
    joined
}

fn merge_map(
    into: &mut HashMap<Symbol, Symbol>,
    from: &HashMap<Symbol, Symbol>,
) -> Result<(), Clash> {
    for (&local, &canonical) in from {
        if let Some(previous) = into.get(&local)
            && *previous != canonical
        {
            return Err(Clash {
                namespace: Namespace::Value,
                name: local,
            });
        }
        into.insert(local, canonical);
    }
    Ok(())
}

/// Adds `canonical` to the constructors that `word` can mean.
fn claim(map: &mut HashMap<Symbol, Vec<Symbol>>, word: Symbol, canonical: Symbol) {
    let claimants = map.entry(word).or_default();
    if !claimants.contains(&canonical) {
        claimants.push(canonical);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::scratch::Scratch as Fixture;

    impl Fixture {
        /// A standard library that exports nothing. It has its own folder,
        /// because every module in the folder of the standard library gets a
        /// standard namespace.
        fn empty_prelude(&self) -> PathBuf {
            self.write("prelude/prelude.fn", "export {}\n");
            self.write("prelude/faun.fn", "package {}\nexport {}\n")
        }

        fn host(&self) -> PathBuf {
            self.write("host/host.fn", "export {Host}\nHost : {argc: Nat}\n")
        }
    }

    struct LocalFiles;

    impl packages::Fetch for LocalFiles {
        fn fetch(&mut self, _: &PackageUrl) -> Result<PathBuf, Diagnostic> {
            unreachable!("the fixture uses only local files")
        }
    }

    #[test]
    fn reuses_the_entry_and_dependency_read_during_resolution() {
        let fixture = Fixture::new("resolved-roots");
        fixture.write("lib/main.fn", "export {answer}\nanswer = 42\n");
        let entry = fixture.write(
            "main.fn",
            "package {uses: {lib: \"lib/main\"}}\nimport lib {answer}\n",
        );
        let packages = packages::resolve(&entry, &mut LocalFiles).unwrap();
        fixture.write("main.fn", "@");
        fixture.write("lib/main.fn", "@");
        let loaded =
            load_program_using(&entry, &fixture.empty_prelude(), &fixture.host(), packages)
                .unwrap();
        let answering = loaded.modules.iter().filter(|module| {
            assert_eq!(module.syntax.source, module.source);
            let source = loaded.sources.get(module.source).unwrap();
            source.text().contains("answer")
        });
        assert_eq!(answering.count(), 2);
    }

    #[test]
    fn links_a_shared_module_once() {
        let fixture = Fixture::new("diamond");
        let shared = fixture.write("shared.fn", "export {number}\nnumber = 42\n");
        fixture.write(
            "left.fn",
            "import shared {number}\nexport {left}\nleft = number\n",
        );
        fixture.write(
            "right.fn",
            "import shared {number}\nexport {right}\nright = number\n",
        );
        let entry = fixture.write("main.fn", "import left {left}\nimport right {right}\n");
        let program = load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap();
        assert_eq!(program.package.len(), 4);
        let targets: Vec<_> = program
            .package
            .iter()
            .flat_map(|&id| &program.module(id).import_sources)
            .filter(|import| import.path == "shared")
            .map(|import| import.module)
            .collect();
        assert_eq!(targets.len(), 2);
        assert_eq!(targets[0], targets[1]);
        assert_eq!(
            program.module(targets[0]).path,
            shared.canonicalize().unwrap()
        );
    }

    #[test]
    fn follows_a_reexport_instead_of_guessing_its_file_path() {
        let fixture = Fixture::new("reexport");
        let tools_path = fixture.write("lib/inner/tools.fn", "export {answer}\nanswer = 42\n");
        fixture.write("lib/main.fn", "import inner.tools\nexport {tools}\n");
        let entry = fixture.write(
            "main.fn",
            "package {uses: {lib: \"lib/main\"}}\nimport lib.tools {answer}\n",
        );
        let program = load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap();
        let entry = program.module(program.entry);
        let target = entry
            .import_sources
            .iter()
            .find(|import| import.path == "lib.tools")
            .unwrap();
        assert_eq!(
            program.module(target.module).path,
            tools_path.canonicalize().unwrap()
        );
    }

    #[test]
    fn finds_a_dependency_with_a_dot_in_its_path() {
        let fixture = Fixture::new("dotted");
        fixture.write("lib-1.fn", "export {other}\nother = 1\n");
        let lib = fixture.write("lib-1.2.fn", "export {answer}\nanswer = 42\n");
        let entry = fixture.write(
            "main.fn",
            "package {uses: {lib: \"lib-1.2\"}}\nimport lib {answer}\n",
        );
        let program = load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap();
        let entry = program.module(program.entry);
        let target = entry
            .import_sources
            .iter()
            .find(|import| import.path == "lib")
            .unwrap();
        assert_eq!(
            program.module(target.module).path,
            lib.canonicalize().unwrap()
        );
    }

    #[test]
    fn a_dependency_may_share_its_name_with_another_program() {
        let fixture = Fixture::new("programs");
        fixture.write("lib/zip.fn", "import parts {answer}\nexport {answer}\n");
        fixture.write("lib/parts.fn", "export {answer}\nanswer = 42\n");
        let program = "package {uses: {zip: \"lib/zip\"}}\nimport zip {answer}\n";
        // The first program's own file is also called `zip.fn`. The second
        // program is beside it.
        let zip = fixture.write("zip.fn", program);
        let unzip = fixture.write("unzip.fn", program);
        for entry in [zip, unzip] {
            load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap();
        }
    }

    #[test]
    fn a_dependency_may_be_in_a_folder_of_the_package() {
        let fixture = Fixture::new("vendored");
        fixture.write("lib/parts.fn", "export {answer}\nanswer = 42\n");
        fixture.write("lib/lib.fn", "import parts\nexport {parts}\n");
        let entry = fixture.write(
            "main.fn",
            "package {uses: {lib: \"lib\"}}\nimport lib.parts {answer}\n",
        );
        load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap();
    }

    #[test]
    fn a_dependency_above_the_package_hides_no_module() {
        let fixture = Fixture::new("hidden");
        let exporting = "export {answer}\nanswer = 42\n";
        fixture.write("zip.fn", exporting);
        fixture.write("tool/zip.fn", exporting);
        let entry = fixture.write(
            "tool/main.fn",
            "package {uses: {zip: \"../zip\"}}\nimport zip {answer}\n",
        );
        let error = load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap_err();
        assert!(error.message.contains("both a module and a dependency"));
    }

    #[test]
    fn imports_only_the_public_interface() {
        let fixture = Fixture::new("modules");
        fixture.write(
            "numbers.fn",
            "export {Nat.*}\nNat : [Zero, Succ(Nat)]\nsecret = Zero\n",
        );
        let entry = fixture.write("main.fn", "import numbers {Nat.*}\nid(x) -> Succ(x)\n");
        let loaded = load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap();
        let entry = loaded.module(loaded.entry);
        let succ = loaded.symbols.find("Succ").unwrap();
        let secret = loaded.symbols.find("secret").unwrap();
        assert!(entry.scope.constructors.contains_key(&succ));
        assert!(!entry.scope.values.contains_key(&secret));
    }

    #[test]
    fn rejects_private_imports() {
        let fixture = Fixture::new("modules");
        fixture.write("hidden.fn", "secret = 0\n");
        let entry = fixture.write("main.fn", "import hidden {secret}\nmain = secret\n");
        let error = load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap_err();
        assert!(error.message.contains("does not export `secret`"));
    }

    #[test]
    fn accepts_a_definition_with_comments_between_its_lines() {
        let fixture = Fixture::new("modules");
        let entry = fixture.write(
            "main.fn",
            "Bit : [Off, On].(\n  equals : (Bit, Bit) -> Bit\n  # Turns it over.\n  flip : Bit -> Bit\n  \
             # Both ways.\n  flip(Off) -> On\n\n  flip(On) -> Off\n  expect On\n)\n\
             id : Bit -> Bit\n# The same.\nid(On) -> On\n\nid(Off) -> Off\nexpect id(On)\n",
        );
        load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap();
    }

    #[test]
    fn locates_import_of_unreadable_module() {
        let fixture = Fixture::new("modules");
        fs::write(fixture.write("binary.fn", ""), [0xff]).unwrap();
        let entry = fixture.write("main.fn", "import binary {}\n");
        let error = load_program(&entry, &fixture.empty_prelude(), &fixture.host()).unwrap_err();
        assert!(error.message.starts_with("cannot read"));
        assert!(error.location().unwrap().path.ends_with("main.fn"));
    }

    #[test]
    fn rejects_import_cycles() {
        let fixture = Fixture::new("modules");
        let first = fixture.write("first.fn", "import second {}\n");
        fixture.write("second.fn", "import first {}\n");
        let error = load_program(&first, &fixture.empty_prelude(), &fixture.host()).unwrap_err();
        assert!(error.notes[0].contains("`first` imports `second`, which imports `first`"));
        assert!(error.location().unwrap().path.ends_with("second.fn"));
    }

    #[test]
    fn mounts_target_host() {
        let fixture = Fixture::new("modules");
        let host = fixture.write("target/host.fn", "export {Host}\nHost : {argc: Nat}\n");
        let entry = fixture.write(
            "main.fn",
            "import faun.host {Host}\nid : Host -> Host\nid(h) -> h\n",
        );
        let loaded = load_program(&entry, crate::standard_path(), &host).unwrap();
        let canonical = host.canonicalize().unwrap();
        assert_eq!(loaded.module(loaded.host).path, canonical);

        let circular = fixture.write(
            "target/circular.fn",
            "import faun.host {Host}\nexport {Host}\n",
        );
        let error = load_program(&entry, crate::standard_path(), &circular).unwrap_err();
        assert!(error.message.contains("cannot import `faun.host`"));
    }

    #[test]
    fn stabilizes_standard_namespaces() {
        let fixture = Fixture::new("modules");
        fixture.write("nat.fn", "export {Nat.*}\nNat : [Zero, Succ(Nat)]\n");
        fixture.write("prelude.fn", "import nat {Nat.*}\nexport {Nat.*}\n");
        let root = fixture.write(
            "faun.fn",
            "package {}\nimport prelude {Nat.*}\nexport {Nat.*}\n",
        );
        let entry = fixture.write("main.fn", "id(x) -> x\n");
        let loaded = load_program(&entry, &root, &fixture.host()).unwrap();
        let nat = loaded
            .modules
            .iter()
            .find(|module| module.path.ends_with("nat.fn"))
            .unwrap();
        assert_eq!(loaded.symbols.text(nat.namespace), "Mfaun_nat");
    }

    #[test]
    fn prefixes_type_with_module() {
        assert_eq!(capitalised_words("shapes"), "Shapes");
        assert_eq!(capitalised_words("flat_shapes"), "FlatShapes");
        assert_eq!(capitalised_words("v2__io_"), "V2Io");
    }
}
