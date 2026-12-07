//! [`load_program`] loads modules from the importing package's root.
//!
//! Modules remain separate so their source spans stay local.
//! The compiler exposes the target's host at the virtual path `std.host`.
//! Only a package's root module may declare its dependencies.

// Keeping the state transitions together makes loading easier to audit.
#![allow(clippy::too_many_lines, clippy::useless_let_if_seq)]

mod errors;
mod similar;

use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};

use super::ast::{
    AliasDecl, ConstraintAliasDecl, DataDecl, DataRepresentation, Dependency, Export, HeaderDecl,
    HeaderValue, ImportDecl, Imported, Item, MethodItem, Module, Name, Span, Tree, Type, TypeId,
};
use super::diagnostic::Diagnostic;
use super::packages::{DependencyScope, PackageError, PackageUrl, Packages};
use super::spelling::closest;
use super::{ParseError, Source, SourceId, Sources, Symbol, Symbols, parse_in};
use errors::{LoadError, ModuleFileError, NotExportedCause, OtherName};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ModuleId(u32);

impl ModuleId {
    #[cfg(test)]
    pub(crate) const FIRST: Self = Self(0);

    #[must_use]
    pub(crate) fn index(self) -> usize {
        usize::try_from(self.0).expect("u32 fits usize")
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeBinding {
    pub canonical: Symbol,
    #[serde(serialize_with = "crate::sorted::map")]
    pub constructors: HashMap<Symbol, Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub methods: HashMap<Symbol, Symbol>,
    pub alias: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Interface {
    #[serde(serialize_with = "crate::sorted::map")]
    pub values: HashMap<Symbol, Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub types: HashMap<Symbol, TypeBinding>,
    /// Constructors are scoped to types, so one spelling can name several.
    #[serde(serialize_with = "crate::sorted::map")]
    pub constructors: HashMap<Symbol, Vec<Symbol>>,
    /// Modules bound by a brace-less import. A module name shares the
    /// values' namespace, so neither can shadow the other.
    #[serde(serialize_with = "crate::sorted::map")]
    pub modules: HashMap<Symbol, ModuleId>,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Namespace {
    Type,
    Value,
    Module,
}

impl Namespace {
    const fn noun(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Value => "value",
            Self::Module => "module",
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LoadedModule {
    pub id: ModuleId,
    pub path: PathBuf,
    pub source: SourceId,
    pub syntax: Module,
    pub namespace: Symbol,
    pub scope: Interface,
    pub public: Interface,
    pub import_sources: Vec<ImportSource>,
}

/// A module that another can certainly import from: one it already does, or
/// `std`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ImportSource {
    /// As an import writes it: `std.combinatorics`.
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
    /// This includes the entry and its path imports within the package.
    pub package: Vec<ModuleId>,
    pub prelude: ModuleId,
    /// The target's host is mounted at `std.host`.
    pub host: ModuleId,
    /// The module its host imports as `system`, where it does.
    pub system: Option<ModuleId>,
    /// Each dependency identifies its package's root module.
    pub dependencies: Vec<LoadedDependency>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LoadedDependency {
    pub module: ModuleId,
    pub scope: DependencyScope,
}

impl LoadedProgram {
    #[must_use]
    pub fn module(&self, id: ModuleId) -> &LoadedModule {
        &self.modules[id.index()]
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

/// Each module sees the prelude, and `host` is mounted at `std.host`.
///
/// # Errors
/// Reports file, syntax, or import and declaration errors.
pub fn load_program(
    entry: &Path,
    prelude: &Path,
    host: &Path,
) -> Result<LoadedProgram, Diagnostic> {
    load_program_using(entry, prelude, host, &Packages::default())
}

/// The system module of the host at `host`, `systems/<target>.fn` beside
/// `hosts/<target>.fn`.
fn system_path(host: &Path) -> Option<PathBuf> {
    let standard = host.parent()?.parent()?;
    Some(standard.join("systems").join(host.file_name()?))
}

/// Supplies [`load_program`] with resolved URL dependencies.
///
/// # Errors
/// Reports [`load_program`] errors and unresolved URL dependencies.
pub fn load_program_using(
    entry: &Path,
    prelude: &Path,
    host: &Path,
    packages: &Packages,
) -> Result<LoadedProgram, Diagnostic> {
    Loader::standard(prelude)?.load_package(entry, host, packages)
}

#[derive(Clone, Debug)]
struct Root {
    directory: PathBuf,
    dependencies: HashMap<String, DependencyRoot>,
    package: usize,
}

#[derive(Clone, Debug)]
struct DependencyRoot {
    path: PathBuf,
    scope: DependencyScope,
}

#[derive(Debug, Serialize, Deserialize)]
struct ImportedDependency {
    package: usize,
    dependency: LoadedDependency,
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

/// The index of the path part that names a module its package keeps private
/// or does not have.
struct NotPublic {
    at: usize,
    /// The module that does not export it.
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
    /// All the names it has, where the importing package can export them.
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

    /// The name of an earlier import that binds what `local` does.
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
    pending: Vec<LoadedModule>,
    packages_of: Vec<usize>,
    #[serde(serialize_with = "crate::sorted::map")]
    loaded: HashMap<PathBuf, ModuleId>,
    visiting: Vec<PathBuf>,
    /// The prelude's own modules do not see its exports.
    prelude: Option<Interface>,
    /// The host cannot import itself.
    host: Option<ModuleId>,
    /// Where the host's modules find `system`: gone once the host is loaded,
    /// so that nothing else can import it.
    system_path: Option<PathBuf>,
    system: Option<ModuleId>,
    standard_root: Option<PathBuf>,
    packages: usize,
    /// The snapshot excludes URL dependencies because the entry supplies them.
    #[serde(skip)]
    fetched: Packages,
    /// The host's package is rooted beside the standard module.
    standard: Option<StandardModule>,
    imported: Vec<ImportedDependency>,
}

pub(crate) struct LoadedSources<'a> {
    pub(crate) modules: &'a [LoadedModule],
    pub(crate) sources: &'a Sources,
    pub(crate) symbols: &'a mut Symbols,
}

impl Loader {
    /// Load the standard package from its root, `std.fn`. What every
    /// module sees without an import is what its `prelude.fn` exports.
    pub(crate) fn standard(root_path: &Path) -> Result<Self, Diagnostic> {
        let mut loader = Self::default();
        let root = loader.package_at(root_path);
        let module = loader.load_module(root_path, Loading::Standard(root.clone()))?;
        let prelude_path = root_path.with_file_name("prelude.fn");
        let prelude = loader.load_module(&prelude_path, Loading::Within(&root))?;
        loader.prelude = Some(loader.pending[prelude.index()].public.clone());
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
            modules: &self.pending,
            prelude: self.prelude(),
        }
    }

    pub(crate) fn parts(&mut self) -> LoadedSources<'_> {
        LoadedSources {
            modules: &self.pending,
            sources: &self.sources,
            symbols: &mut self.symbols,
        }
    }

    /// Modules loaded after the library need only its interfaces.
    pub(crate) fn forget_syntax(&mut self) {
        for module in &mut self.pending {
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
        packages: &Packages,
    ) -> Result<LoadedProgram, Diagnostic> {
        self.fetched = packages.clone();
        let StandardModule {
            prelude,
            path: written,
            ..
        } = self
            .standard
            .clone()
            .expect("the standard package loads first");
        let root = self.package_at(&written);
        self.system_path = system_path(host);
        let host_id = self.load_module(host, Loading::Package(root))?;
        self.system_path = None;
        self.host = Some(host_id);
        let root = self.package_at(entry);
        let entry_id = self.load_module(entry, Loading::Package(root))?;
        Ok(self.into_loaded_program(entry_id, prelude, host_id))
    }

    /// The system module is a package of its own, so that the host's modules
    /// see only what it exports.
    fn load_system(&mut self, path: &Path) -> Result<ModuleId, Diagnostic> {
        let standard = self
            .standard
            .clone()
            .expect("the standard package loads first");
        let root = self.package_at(&standard.path);
        let system = self.load_module(path, Loading::Package(root))?;
        self.system = Some(system);
        Ok(system)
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
        let own = self.packages_of[entry.index()];
        let mut dependencies: Vec<_> = self
            .imported
            .iter()
            .filter(|import| import.package == own)
            .map(|import| import.dependency)
            .collect();
        dependencies.sort_unstable();
        dependencies.dedup();
        let package = self
            .pending
            .iter()
            .zip(&self.packages_of)
            .filter(|&(_, &package)| package == own)
            .map(|(module, _)| module.id)
            .collect();
        LoadedProgram {
            sources: self.sources,
            symbols: self.symbols,
            modules: self.pending,
            entry,
            package,
            prelude,
            host,
            system: self.system,
            dependencies,
        }
    }

    fn load_module(
        &mut self,
        written: &Path,
        loading: Loading<'_>,
    ) -> Result<ModuleId, Diagnostic> {
        // Built-in module names are already canonical.
        let built_in = crate::standard::built_in(written);
        let path = match built_in {
            Some(_) => written.to_path_buf(),
            None => written
                .canonicalize()
                .map_err(|error| unreadable(written, &error))?,
        };
        if let Some(&id) = self.loaded.get(&path) {
            return Ok(id);
        }
        if let Some(first) = self.visiting.iter().position(|visited| *visited == path) {
            return Err(import_cycle(&self.visiting[first..]));
        }
        if matches!(loading, Loading::Standard(_)) {
            self.standard_root = path.parent().map(Path::to_path_buf);
        }
        let text = match built_in {
            Some(text) => text.to_owned(),
            // Reading a device or a pipe may block indefinitely.
            None if !path.is_file() => {
                return Err(unreadable(&path, &"not a file"));
            }
            None => fs::read_to_string(&path).map_err(|error| unreadable(&path, &error))?,
        };
        let name = self.shown(&path);
        let source = self.sources.add(name, text.clone());
        let syntax = parse_in(&text, source).map_err(|error| {
            let text = self.sources.get(source).expect("the source just added");
            let to_diagnostic = |error: &ParseError| {
                Diagnostic::new(error.message.clone())
                    .at(text, Span::new(error.offset, error.end))
                    .advised((*error.advice).clone())
            };
            let mut diagnostic = to_diagnostic(&error);
            diagnostic.also = error.also.iter().map(to_diagnostic).collect();
            diagnostic
        })?;
        let file = self
            .sources
            .get(source)
            .expect("the source just added")
            .clone();
        let root = self.root(loading, &syntax, &path, source)?;
        let id =
            ModuleId(u32::try_from(self.pending.len()).expect("fewer than 2^32 loaded modules"));
        let namespace_text = self.namespace(&path, id);
        let namespace = self.symbols.intern(&namespace_text);
        let own = declarations(&syntax, &file, namespace, &mut self.symbols)?;

        // Reserve the ID now so an import cycle can name the module.
        self.pending.push(LoadedModule {
            id,
            path: path.clone(),
            source,
            syntax,
            namespace,
            scope: Interface::default(),
            public: Interface::default(),
            import_sources: Vec::new(),
        });
        self.packages_of.push(root.package);
        self.visiting.push(path.clone());

        let syntax = &self.pending[id.index()].syntax;
        let imports: Vec<_> = syntax
            .items
            .iter()
            .enumerate()
            .filter_map(|(index, item)| match item {
                Item::Import(import) => Some(ImportPath {
                    item_index: index,
                    span: import.span,
                    parts: syntax.tree[import.path]
                        .iter()
                        .map(|part| part.text(&text).to_string())
                        .collect(),
                    part_spans: syntax.tree[import.path].iter().map(|part| part.0).collect(),
                }),
                _ => None,
            })
            .collect();
        let mut linked_imports = Vec::with_capacity(imports.len());
        let standard = self.standard.as_ref().map(|standard| ImportSource {
            path: "std".to_owned(),
            module: standard.module,
        });
        let mut import_sources: Vec<_> = standard.into_iter().collect();
        for ImportPath {
            item_index,
            span,
            parts: path_parts,
            part_spans,
        } in imports
        {
            let dependency = if path_parts == ["std", "host"] {
                self.host
                    .ok_or_else(|| LoadError::HostImportsItself.at(&file, span))?
            } else if path_parts == ["system"]
                && let Some(system) = self.system_path.clone()
            {
                self.load_system(&system)
                    .map_err(|diagnostic| diagnostic.or_at(&file, span))?
            } else if let Some(package) = self
                .package_root(&root, &path_parts[0])
                .map_err(|diagnostic| diagnostic.or_at(&file, span))?
            {
                self.exported_module(package, &path_parts)
                    .map_err(|not_public| {
                        let at = part_spans[not_public.at];
                        self.not_public(package, &path_parts, &not_public)
                            .at(&file, at)
                    })?
            } else {
                let module = module_path(&root.directory, &path_parts).map_err(|error| {
                    let written = part_spans[0].through(part_spans[part_spans.len() - 1]);
                    LoadError::ImportedModule {
                        path: path_parts.join("."),
                        similar: similar::module(self, &root, &path_parts, &path),
                        error,
                    }
                    .at(&file, written)
                })?;
                self.load_module(&module, Loading::Within(&root))
                    .map_err(|diagnostic| diagnostic.or_at(&file, span))?
            };
            linked_imports.push(LinkedImport {
                item_index,
                dependency,
            });
            import_sources.push(ImportSource {
                path: path_parts.join("."),
                module: dependency,
            });
        }
        self.visiting.pop();
        if let Some(clash) =
            module_name_clash(&linked_imports, &self.pending[id.index()].syntax, &file)
        {
            return Err(clash);
        }

        let mut scope = self.prelude.clone().unwrap_or_default();
        for LinkedImport {
            item_index,
            dependency,
        } in linked_imports
        {
            let imported = &self.pending[dependency.index()];
            expose_import(
                &mut scope,
                ImportedModule {
                    id: dependency,
                    face: &imported.public,
                    own_package: (self.packages_of[dependency.index()] == root.package)
                        .then_some(&imported.scope),
                },
                ImportItem {
                    syntax: &self.pending[id.index()].syntax,
                    index: item_index,
                },
                &file,
                &mut self.symbols,
            )?;
        }
        scope.merge(&own).map_err(|clash| {
            let syntax = &self.pending[id.index()].syntax;
            name_clash(clash, &self.symbols, &file, syntax)
        })?;
        let public = exports(
            &self.pending[id.index()].syntax,
            &file,
            &scope,
            self.prelude.as_ref(),
            &mut self.symbols,
        )?;

        let module = &mut self.pending[id.index()];
        module.scope = scope;
        module.public = public;
        module.import_sources = import_sources;
        self.loaded.insert(path, id);
        Ok(id)
    }

    fn root(
        &self,
        loading: Loading<'_>,
        syntax: &Module,
        path: &Path,
        source: SourceId,
    ) -> Result<Root, Diagnostic> {
        let header = syntax.items.iter().find_map(|item| match item {
            Item::Header(header) => Some(header),
            _ => None,
        });
        let text = self.sources.get(source).expect("the source just added");
        match (loading, header) {
            (Loading::Within(root), None) => Ok(root.clone()),
            (Loading::Package(root) | Loading::Standard(root), None) => Ok(root),
            (Loading::Within(_), Some(header)) => {
                Err(LoadError::HeaderInsidePackage.at(text, header.span))
            }
            (Loading::Package(mut root) | Loading::Standard(mut root), Some(header)) => {
                let directory = path.parent().unwrap_or_else(|| Path::new("."));
                for HeaderDependency { dependency, scope } in
                    header_fields(header, &syntax.tree, text)?
                {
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
                        module_base(directory, &directory.join(&written)).map_err(|error| {
                            reject(LoadError::DependencyModule {
                                name: name.clone(),
                                error,
                            })
                        })?
                    };
                    if root
                        .dependencies
                        .insert(
                            name.clone(),
                            DependencyRoot {
                                path: module,
                                scope,
                            },
                        )
                        .is_some()
                    {
                        return Err(reject(LoadError::RepeatedDependency { name }));
                    }
                }
                Ok(root)
            }
        }
    }

    /// The root module of the package `name` names from inside `root`:
    /// `std`, or one of `root`'s dependencies. None where it names neither,
    /// so the import is a path within `root`'s own package.
    fn package_root(&mut self, root: &Root, name: &str) -> Result<Option<ModuleId>, Diagnostic> {
        if name == "std"
            && let Some(standard) = &self.standard
        {
            return Ok(Some(standard.module));
        }
        let Some(dependency) = root.dependencies.get(name) else {
            return Ok(None);
        };
        let package = self.package_at(&dependency.path);
        let module = self.load_module(&dependency.path, Loading::Package(package))?;
        self.imported.push(ImportedDependency {
            package: root.package,
            dependency: LoadedDependency {
                module,
                scope: dependency.scope,
            },
        });
        Ok(Some(module))
    }

    /// Each name past the first is a module the one before it exports.
    fn exported_module(&self, root: ModuleId, path: &[String]) -> Result<ModuleId, NotPublic> {
        let mut module = root;
        for (at, name) in path.iter().enumerate().skip(1) {
            module = self
                .symbols
                .find(name)
                .and_then(|name| self.pending[module.index()].public.modules.get(&name))
                .copied()
                .ok_or(NotPublic { at, outer: module })?;
        }
        Ok(module)
    }

    /// Whether `path` names a module of another package. Those of a package
    /// not loaded yet, past its root, are not known.
    fn can_import_package(&self, root: &Root, path: &[String]) -> bool {
        if path[0] == "std"
            && let Some(standard) = &self.standard
        {
            return path == ["std", "host"] && self.host.is_some()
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
        let directory = self.pending[root.index()].path.parent();
        // Past the root, a public path need not be a file's path.
        let exists = at == 1
            && directory.is_some_and(|directory| module_path(directory, &path[1..2]).is_ok());
        if exists {
            return LoadError::PrivateModule { package, module };
        }
        let exported = &self.pending[outer.index()].public.modules;
        let host = (package == "std").then_some("host");
        let names = exported.keys().map(|&name| self.symbols.text(name));
        let similar = closest(&module, names.chain(host)).map(str::to_owned);
        LoadError::MissingModule {
            package,
            module,
            similar,
        }
    }

    /// Standard paths use `std/` regardless of installation location.
    fn shown(&self, path: &Path) -> PathBuf {
        if let Some(root) = &self.standard_root
            && let Ok(relative) = path.strip_prefix(root)
        {
            return Path::new("std").join(relative);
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
            if name == "std" {
                name = "root".to_string();
            }
            return format!("Mstd_{name}");
        }
        format!("M{}", id.0)
    }
}

/// The accepted language version comes from the compiler version.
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

pub(crate) struct HeaderDependency<'a> {
    pub(crate) dependency: &'a Dependency,
    pub(crate) scope: DependencyScope,
}

/// A header may request the installed language version or an older one.
pub(crate) fn header_fields<'a>(
    header: &HeaderDecl,
    tree: &'a Tree,
    file: &Source,
) -> Result<Vec<HeaderDependency<'a>>, Diagnostic> {
    let text = file.text();
    let mut seen = Vec::new();
    let mut dependencies = Vec::new();
    for field in &tree[header.fields] {
        let name = field.name.text(text);
        let reject = |error: LoadError| error.at(file, field.span);
        if seen.contains(&name) {
            return Err(reject(LoadError::RepeatedHeaderField {
                field: name.to_owned(),
            }));
        }
        seen.push(name);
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
            ("uses" | "test_uses", HeaderValue::Packages(packages)) => {
                let scope = if name == "test_uses" {
                    DependencyScope::Tests
                } else {
                    DependencyScope::Build
                };
                dependencies.extend(
                    tree[*packages]
                        .iter()
                        .map(|dependency| HeaderDependency { dependency, scope }),
                );
            }
            ("faun", HeaderValue::Packages(_)) => {
                return Err(reject(LoadError::VersionAsPackages));
            }
            ("uses" | "test_uses", HeaderValue::Text(_)) => {
                return Err(reject(LoadError::PackagesAsText {
                    field: name.to_owned(),
                }));
            }
            _ => {
                return Err(LoadError::UnknownHeaderField {
                    field: name.to_owned(),
                    similar: closest(name, ["faun", "uses", "test_uses"]),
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

fn unreadable(path: &Path, reason: &dyn std::fmt::Display) -> Diagnostic {
    LoadError::Unreadable {
        path: path.to_path_buf(),
        reason: reason.to_string(),
    }
    .unplaced()
}

fn module_path(root: &Path, parts: &[String]) -> Result<PathBuf, ModuleFileError> {
    let joined = parts
        .iter()
        .fold(root.to_path_buf(), |path, part| path.join(part));
    module_base(root, &joined)
}

/// The scheme of `written` where it is a URL, as `https` of
/// `https://example.com/foo`: letters, then letters, digits, `+`, `-` or
/// `.`, before `://`.
pub(crate) fn url_scheme(written: &str) -> Option<&str> {
    let (scheme, _) = written.split_once("://")?;
    let mut characters = scheme.chars();
    let first = characters.next()?;
    let rest_fits = characters.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'));
    (first.is_ascii_alphabetic() && rest_fits).then_some(scheme)
}

/// The module at the base `joined`: `joined.fn`, or `name.fn` in the
/// directory `joined`, where `name` is its last part, and not both. Where
/// neither or both are there, they are named from `from`, the directory
/// the base was written relative to.
pub(crate) fn module_base(from: &Path, joined: &Path) -> Result<PathBuf, ModuleFileError> {
    let flat = joined.with_extension("fn");
    let nested = joined
        .join(joined.file_name().unwrap_or_default())
        .with_extension("fn");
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
    let namespace = symbols.text(namespace).to_string();
    let mut own = Interface::default();
    for item in &module.items {
        match item {
            Item::Data(data) => {
                declare_data(&mut own, module, data, file, &namespace, symbols)?;
            }
            // A constraint alias shares the types' namespace, so that it is
            // exported and imported as one is, and owns as little as an alias.
            Item::Alias(AliasDecl { name, .. })
            | Item::Constraints(ConstraintAliasDecl { name, .. }) => {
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
                        alias: true,
                    },
                );
            }
            Item::Signature(signature) => {
                declare_value(&mut own, signature.name, source, &namespace, symbols);
            }
            Item::Clause(clause) => {
                declare_value(&mut own, clause.name, source, &namespace, symbols);
            }
            // An expectation is named by nothing a program can write.
            Item::Header(_) | Item::Import(_) | Item::Exports(_) | Item::Expect(_) => {}
            Item::Error(_) => unreachable!("a module that did not parse is not loaded"),
        }
    }
    Ok(own)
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
        alias: false,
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
                    }
                    .at(file, constructor.name.0)
                    .secondary(file, first.name.0, "first declared here"));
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
    for method in &tree[data.methods] {
        let method_name = match method {
            MethodItem::Signature(signature) => signature.name,
            MethodItem::Clause(clause) => clause.name,
            // An example names nothing.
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
    // An ordered type's `equals` is its `cmp`'s `Eq`, declared or not.
    let cmp = symbols.intern("cmp");
    let equals = symbols.intern("equals");
    if binding.methods.contains_key(&cmp) && !binding.methods.contains_key(&equals) {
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
    }
    .at(file, name.0)
    .secondary(file, first.0, "first declared here")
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
    let declarations: Vec<&Export> = module
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Exports(exports) => Some(module.tree[exports.exports].iter()),
            _ => None,
        })
        .flatten()
        .collect();
    if declarations.is_empty() {
        return Ok(Interface::default());
    }
    let mut public = Interface::default();
    for export in declarations {
        let local = symbols.intern(export.name.text(source));
        if let Some(&canonical) = scope.values.get(&local) {
            public.values.insert(local, canonical);
        }
        if let Some(binding) = scope.types.get(&local) {
            if binding.alias && export.constructors {
                return Err(LoadError::ExportedAliasConstructors {
                    name: export.name.text(source).to_owned(),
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
            let last = syntax.tree[*path].last()?;
            (last.text(source) == name).then_some(last.0)
        }
        _ => None,
    });
    if let Some(module) = imported_module {
        let name = name.to_owned();
        let Some(declared) = declared else {
            return LoadError::ModuleInPrelude { name }.at(file, module);
        };
        let binding = format!("this import binds `{name}`");
        let other = OtherName::Declaration;
        return LoadError::NameOfModule { name, other }
            .at(file, declared)
            .secondary(file, module, binding);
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
    // A rename must preserve the first letter’s case.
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
        renamed,
    }
    .at(file, declared)
    .secondary(file, imported, "imported here")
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
            // Only an imported value can be renamed where it is imported.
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
            };
            return Some(error.at(file, other.span).secondary(
                file,
                module.span,
                format!("this import binds `{text}`"),
            ));
        }
    }
    None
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
    let exposures = match import.imported {
        Imported::Names(exposures) => exposures,
        Imported::Module => {
            let last = *tree[import.path].last().expect("an import names a module");
            let name = symbols.intern(last.text(source));
            if scope.values.contains_key(&name) {
                return Err(LoadError::ModuleInPrelude {
                    name: last.text(source).to_owned(),
                }
                .at(file, last.0));
            }
            scope.modules.insert(name, module);
            return Ok(());
        }
    };
    for exposure in &tree[exposures] {
        renamed_alike(exposure, file)?;
        let exported = symbols.intern(exposure.exported.text(source));
        let local = symbols.intern(exposure.local.text(source));
        let imported_twice = |namespace| {
            let local = exposure.local;
            let name = local.text(source).to_owned();
            match item.earlier(local, source) {
                Some(earlier) => LoadError::ImportedTwice { namespace, name }
                    .at(file, local.0)
                    .secondary(file, earlier.0, "first imported here"),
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
            // The type keeps the constructors its module exports, which
            // `Type.Ctor` names; only `.*` also makes their bare words visible.
            let imported = binding.clone();
            if let Some(previous) = scope.types.get(&local)
                && previous.canonical != imported.canonical
            {
                return Err(imported_twice(Namespace::Type));
            }
            if exposure.constructors {
                for (&name, &canonical) in &imported.constructors {
                    claim(&mut scope.constructors, name, canonical);
                }
            }
            scope.types.insert(local, imported);
            found = true;
        }
        // A constructor exported with its type's `.*` may be selected by
        // itself, without the type or its other constructors.
        if !exposure.constructors
            && let Some(claimants) = face.constructors.get(&exported)
        {
            for &canonical in claimants {
                claim(&mut scope.constructors, local, canonical);
            }
            found = true;
        }
        if !found {
            let module = tree[import.path]
                .iter()
                .map(|part| part.text(source))
                .collect::<Vec<_>>()
                .join(".");
            let has = |names: &Interface| {
                names.values.contains_key(&exported) || names.types.contains_key(&exported)
            };
            // The prelude's names are in every module's scope.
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

/// Reject a rename that changes whether a name is capitalised: a
/// capitalised word is a type's or a constructor's and a lowercase one a
/// value's, so a renamed name keeps the case it was exported with.
fn renamed_alike(exposure: &super::ast::Exposure, file: &Source) -> Result<(), Diagnostic> {
    let source = file.text();
    let exported = exposure.exported.text(source);
    let local = exposure.local.text(source);
    let capitalised = |name: &str| name.starts_with(|c: char| c.is_ascii_uppercase());
    if capitalised(exported) == capitalised(local) {
        return Ok(());
    }
    let mut characters = local.chars();
    let first = characters.next().unwrap_or_default();
    let rest = characters.as_str();
    let first = if capitalised(exported) {
        first.to_ascii_uppercase()
    } else {
        first.to_ascii_lowercase()
    };
    let suggested = format!("{first}{rest}");
    let constructors = if exposure.constructors { ".*" } else { "" };
    // The new name in the right case may be the old one, as `shape` for
    // `Shape` is.
    let is_rename_needless = suggested == exported;
    let fixed = if is_rename_needless {
        format!("{exported}{constructors}")
    } else {
        format!("{exported}{constructors}: {suggested}")
    };
    Err(LoadError::RenamedToOtherCase {
        exported: exported.to_owned(),
        local: local.to_owned(),
        fixed,
        is_rename_needless,
    }
    .at(file, exposure.local.0))
}

/// `words` with each word between underscores capitalised and the
/// underscores dropped: `shapes` is `Shapes`, and `flat_shapes` is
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

/// Add `canonical` to the declarations `word` may name.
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
        /// A standard library that exports nothing, beside the fixture's own
        /// package so it does not claim the fixture's namespaces.
        fn empty_prelude(&self) -> PathBuf {
            self.write("prelude/prelude.fn", "export {}\n");
            self.write("prelude/std.fn", "package {}\nexport {}\n")
        }

        /// A host exporting `Host`, beside the fixture's own package.
        fn host(&self) -> PathBuf {
            self.write("host/host.fn", "export {Host}\nHost : {argc: Nat}\n")
        }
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
            "import std.host {Host}\nid : Host -> Host\nid(h) -> h\n",
        );
        let loaded = load_program(&entry, crate::standard_path(), &host).unwrap();
        let canonical = host.canonicalize().unwrap();
        assert_eq!(loaded.module(loaded.host).path, canonical);

        let circular = fixture.write(
            "target/circular.fn",
            "import std.host {Host}\nexport {Host}\n",
        );
        let error = load_program(&entry, crate::standard_path(), &circular).unwrap_err();
        assert!(error.message.contains("cannot import `std.host`"));
    }

    /// The system module is there for the host alone, which sees only what it
    /// exports.
    #[test]
    fn mounts_system_for_host_alone() {
        let fixture = Fixture::new("modules");
        fixture.write(
            "systems/target.fn",
            "export {Handle, exit!}\nHandle : [Handle(Nat)]\nexit! : Nat -> []\n",
        );
        let host = |imported: &str| {
            let source = format!("import system {{{imported}}}\nexport {{Host}}\nHost : {{}}\n");
            fixture.write("hosts/target.fn", &source)
        };
        let entry = fixture.write("main.fn", "id(x) -> x\n");
        let load = |entry: &Path, host: &Path| load_program(entry, crate::standard_path(), host);
        let loaded = load(&entry, &host("Handle.*, exit!")).unwrap();
        assert!(loaded.system.is_some());
        let handle = loaded.symbols.find("Handle").unwrap();
        let seen = &loaded.module(loaded.host).scope.types[&handle];
        assert!(
            seen.constructors.is_empty(),
            "the host cannot make a `Handle`"
        );

        let importing = fixture.write("importing.fn", "import system {exit!}\nid(x) -> x\n");
        let error = load(&importing, &host("exit!")).unwrap_err();
        assert!(error.message.contains("unknown module `system`"));
    }

    #[test]
    fn stabilizes_standard_namespaces() {
        let fixture = Fixture::new("modules");
        fixture.write("nat.fn", "export {Nat.*}\nNat : [Zero, Succ(Nat)]\n");
        fixture.write("prelude.fn", "import nat {Nat.*}\nexport {Nat.*}\n");
        let root = fixture.write(
            "std.fn",
            "package {}\nimport prelude {Nat.*}\nexport {Nat.*}\n",
        );
        let entry = fixture.write("main.fn", "id(x) -> x\n");
        let loaded = load_program(&entry, &root, &fixture.host()).unwrap();
        let nat = loaded
            .modules
            .iter()
            .find(|module| module.path.ends_with("nat.fn"))
            .unwrap();
        assert_eq!(loaded.symbols.text(nat.namespace), "Mstd_nat");
    }

    #[test]
    fn prefixes_type_with_module() {
        assert_eq!(capitalised_words("shapes"), "Shapes");
        assert_eq!(capitalised_words("flat_shapes"), "FlatShapes");
        assert_eq!(capitalised_words("v2__io_"), "V2Io");
    }
}
