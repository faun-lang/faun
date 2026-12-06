//! [`load_program`] loads modules from the importing package's root.
//!
//! Modules remain separate so their source spans stay local.
//! The compiler exposes the target's host at the virtual path `std.host`.
//! Only a package's root module may declare its dependencies.

// Keeping the state transitions together makes loading easier to audit.
#![allow(clippy::too_many_lines, clippy::useless_let_if_seq)]

use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};

use super::ast::{
    AliasDecl, ConstraintAliasDecl, DataDecl, DataRepresentation, Dependency, Export, HeaderDecl,
    HeaderValue, Imported, Item, MethodItem, Module, Name, Span, Tree, Type, TypeId,
};
use super::diagnostic::Diagnostic;
use super::packages::{DependencyScope, PackageUrl, Packages};
use super::{ParseError, Source, SourceId, Sources, Symbol, Symbols, parse_in};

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
        merge_map(&mut self.values, &other.values, "value")?;
        for (&name, &module) in &other.modules {
            let differs = self.modules.get(&name).is_some_and(|&had| had != module);
            if differs || self.values.contains_key(&name) {
                return Err(Clash {
                    kind: "module",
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
                kind: "value",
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
                    kind: "type",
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
    /// The namespace: `type`, `value` or `module`.
    pub kind: &'static str,
    pub name: Symbol,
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
struct NotPublic(usize);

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
}

struct Declaration<'a, D> {
    item: &'a D,
    tree: &'a Tree,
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
        let host_id = self.load_module(host, Loading::Package(root))?;
        self.host = Some(host_id);
        let root = self.package_at(entry);
        let entry_id = self.load_module(entry, Loading::Package(root))?;
        Ok(self.into_loaded_program(entry_id, prelude, host_id))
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
            None => written.canonicalize().map_err(|error| {
                Diagnostic::new(format!("cannot read `{}`: {error}", written.display()))
            })?,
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
                return Err(Diagnostic::new(format!(
                    "cannot read `{}`: not a file",
                    path.display()
                )));
            }
            None => fs::read_to_string(&path).map_err(|error| {
                Diagnostic::new(format!("cannot read `{}`: {error}", path.display()))
            })?,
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
        for ImportPath {
            item_index,
            span,
            parts: path_parts,
            part_spans,
        } in imports
        {
            let dependency = if path_parts == ["std", "host"] {
                self.host.ok_or_else(|| {
                    Diagnostic::new("the host module cannot import `std.host`, which is itself")
                        .at(&file, span)
                })?
            } else if let Some(package) = self
                .package_root(&root, &path_parts[0])
                .map_err(|diagnostic| diagnostic.or_at(&file, span))?
            {
                self.exported_module(package, &path_parts)
                    .map_err(|NotPublic(at)| {
                        self.not_public(package, &path_parts[..=at], &file, part_spans[at])
                    })?
            } else {
                module_path(&root.directory, &path_parts)
                    .and_then(|module| self.load_module(&module, Loading::Within(&root)))
                    .map_err(|diagnostic| diagnostic.or_at(&file, span))?
            };
            linked_imports.push(LinkedImport {
                item_index,
                dependency,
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
            let syntax = &self.pending[id.index()].syntax;
            let Item::Import(import) = &syntax.items[item_index] else {
                unreachable!("recorded imports remain imports")
            };
            let face = self.pending[dependency.index()].public.clone();
            expose_import(
                &mut scope,
                ImportedModule {
                    id: dependency,
                    face: &face,
                },
                Declaration {
                    item: import,
                    tree: &syntax.tree,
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
            &mut self.symbols,
        )?;

        let module = &mut self.pending[id.index()];
        module.scope = scope;
        module.public = public;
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
            (Loading::Within(_), Some(header)) => Err(Diagnostic::new(
                "only a package's root module has a `package` header",
            )
            .at(text, header.span)
            .label("this module is inside its package")),
            (Loading::Package(mut root) | Loading::Standard(mut root), Some(header)) => {
                let directory = path.parent().unwrap_or_else(|| Path::new("."));
                for HeaderDependency { dependency, scope } in
                    header_fields(header, &syntax.tree, text)?
                {
                    let name = dependency.name.text(text.text()).to_owned();
                    let written = decoded(&syntax.tree[dependency.path], text)
                        .map_err(|message| Diagnostic::new(message).at(text, dependency.span))?;
                    let module = if url_scheme(&written).is_some() {
                        PackageUrl::parse(&written).map_err(|message| {
                            Diagnostic::new(format!("dependency `{name}` {message}"))
                                .at(text, dependency.span)
                        })?;
                        self.fetched
                            .root(&written)
                            .ok_or_else(|| {
                                Diagnostic::new(format!("dependency `{name}` is not fetched"))
                                    .at(text, dependency.span)
                                    .help("fetch it with `faun fetch`, or build with the `faun` command, which fetches")
                            })?
                            .to_path_buf()
                    } else {
                        module_base(directory, &directory.join(&written)).map_err(|error| {
                            Diagnostic::new(format!("dependency `{name}` {}", error.message))
                                .at(text, dependency.span)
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
                        return Err(Diagnostic::new(format!(
                            "the package depends on `{name}` more than once"
                        ))
                        .at(text, dependency.span));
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
                .ok_or(NotPublic(at))?;
        }
        Ok(module)
    }

    fn not_public(&self, root: ModuleId, path: &[String], file: &Source, span: Span) -> Diagnostic {
        let (name, outer) = path.split_last().expect("an import names a module");
        let outer = outer.join(".");
        let directory = self.pending[root.index()].path.parent();
        // Past the root, a public path need not be a file's path.
        let exists = path.len() == 2
            && directory.is_some_and(|directory| module_path(directory, &path[1..]).is_ok());
        let (message, label) = if exists {
            (
                format!("the module `{name}` is private to `{outer}`"),
                format!("this module is not exported by `{outer}`"),
            )
        } else {
            (
                format!("`{outer}` has no module `{name}`"),
                format!("this is not a module `{outer}` exports"),
            )
        };
        Diagnostic::new(message).at(file, span).label(label)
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
        if seen.contains(&name) {
            return Err(
                Diagnostic::new(format!("the header names `{name}` more than once"))
                    .at(file, field.span),
            );
        }
        seen.push(name);
        match (name, &field.value) {
            ("faun", HeaderValue::Text(written)) => {
                let written = decoded(&tree[*written], file)
                    .map_err(|message| Diagnostic::new(message).at(file, field.span))?;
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
                        Diagnostic::new(format!("`{written}` is not a language version"))
                            .at(file, field.span)
                            .help("write a version as `MAJOR.MINOR`, as `faun: \"0.1\"`")
                    })?;
                let installed = language_version();
                if required_version > installed {
                    let LanguageVersion { major, minor } = installed;
                    return Err(Diagnostic::new(format!(
                        "the package is written for Faun {written}, newer than this compiler's {major}.{minor}"
                    ))
                    .at(file, field.span)
                    .help(format!("build it with a compiler for Faun {written} or later")));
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
                return Err(
                    Diagnostic::new("`faun` is a language version, not packages")
                        .at(file, field.span)
                        .help("write it as a string, as `faun: \"0.1\"`"),
                );
            }
            ("uses" | "test_uses", HeaderValue::Text(_)) => {
                return Err(Diagnostic::new(format!(
                    "`{name}` requires a set of package dependencies"
                ))
                .at(file, field.span)
                .help(format!(
                    "name each package and its path, as `{name}: {{md5: \"../md5/src/md5\"}}`"
                )));
            }
            _ => {
                return Err(Diagnostic::new(format!("a header has no field `{name}`"))
                    .at(file, field.span)
                    .note("a header's fields are `faun`, `uses` and `test_uses`"));
            }
        }
    }
    Ok(dependencies)
}

/// A string's text, its escapes decoded.
pub(crate) fn decoded(parts: &[Span], file: &Source) -> Result<String, String> {
    parts
        .iter()
        .map(|part| {
            crate::literal::decode_text(part.text(file.text())).map(std::borrow::Cow::into_owned)
        })
        .collect()
}

fn module_path(root: &Path, parts: &[String]) -> Result<PathBuf, Diagnostic> {
    if parts.is_empty() {
        return Err(Diagnostic::new("an import names no module"));
    }
    let joined = parts
        .iter()
        .fold(root.to_path_buf(), |path, part| path.join(part));
    module_base(root, &joined)
        .map_err(|error| Diagnostic::new(format!("import `{}` {}", parts.join("."), error.message)))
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
pub(crate) fn module_base(from: &Path, joined: &Path) -> Result<PathBuf, Diagnostic> {
    let flat = joined.with_extension("fn");
    let nested = joined
        .join(joined.file_name().unwrap_or_default())
        .with_extension("fn");
    let shown = |path: &Path| {
        let relative = path.strip_prefix(from).unwrap_or(path);
        format!("`{}`", relative.display())
    };
    match (
        crate::standard::is_module(&flat),
        crate::standard::is_module(&nested),
    ) {
        (true, false) => Ok(flat),
        (false, true) => Ok(nested),
        (true, true) => Err(Diagnostic::new(format!(
            "is ambiguous between {} and {}",
            shown(&flat),
            shown(&nested)
        ))),
        (false, false) => Err(Diagnostic::new(format!(
            "finds neither {} nor {}",
            shown(&flat),
            shown(&nested)
        ))),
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
                declare_data(
                    &mut own,
                    Declaration {
                        item: data,
                        tree: &module.tree,
                    },
                    file,
                    &namespace,
                    symbols,
                )?;
            }
            // A constraint alias shares the types' namespace, so that it is
            // exported and imported as one is, and owns as little as an alias.
            Item::Alias(AliasDecl { name, .. })
            | Item::Constraints(ConstraintAliasDecl { name, .. }) => {
                let local = symbols.intern(name.text(source));
                if own.types.contains_key(&local) {
                    let message =
                        format!("type `{}` is declared more than once", name.text(source));
                    return Err(Diagnostic::new(message)
                        .at(file, name.0)
                        .label("declared again here"));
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
                declare_value(&mut own, signature.name, file, &namespace, symbols)?;
            }
            Item::Clause(clause) => {
                declare_value(&mut own, clause.name, file, &namespace, symbols)?;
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
    Declaration { item: data, tree }: Declaration<'_, DataDecl>,
    file: &Source,
    namespace: &str,
    symbols: &mut Symbols,
) -> Result<(), Diagnostic> {
    let source = file.text();
    let local = symbols.intern(data.name.text(source));
    if own.types.contains_key(&local) {
        let message = format!(
            "type `{}` is declared more than once",
            data.name.text(source)
        );
        return Err(Diagnostic::new(message)
            .at(file, data.name.0)
            .label("declared again here"));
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
                    let message = format!(
                        "type `{}` declares constructor `{}` more than once",
                        data.name.text(source),
                        constructor.name.text(source)
                    );
                    return Err(Diagnostic::new(message)
                        .at(file, constructor.name.0)
                        .label("declared again here"));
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
        if let Some(previous) = binding.methods.get(&spelling)
            && *previous != canonical
        {
            let message = format!(
                "method `{}` is declared by conflicting definitions",
                method_name.text(source)
            );
            return Err(Diagnostic::new(message).at(file, method_name.0));
        }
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

fn declare_value(
    own: &mut Interface,
    name: Name,
    file: &Source,
    namespace: &str,
    symbols: &mut Symbols,
) -> Result<(), Diagnostic> {
    let source = file.text();
    let local = symbols.intern(name.text(source));
    let canonical = symbols.intern(&format!("{namespace}$${}", name.text(source)));
    if let Some(previous) = own.values.get(&local)
        && *previous != canonical
    {
        let message = format!("value `{}` is declared more than once", name.text(source));
        return Err(Diagnostic::new(message)
            .at(file, name.0)
            .label("declared again here"));
    }
    own.values.insert(local, canonical);
    Ok(())
}

fn exports(
    module: &Module,
    file: &Source,
    scope: &Interface,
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
            insert_unique(
                &mut public.values,
                local,
                canonical,
                symbols,
                "exported value",
            )
            .map_err(|diagnostic| diagnostic.at(file, export.name.0))?;
        }
        if let Some(binding) = scope.types.get(&local) {
            if binding.alias && export.constructors {
                let name = export.name.text(source);
                let message = format!("`{name}` is an alias, which owns no constructors");
                return Err(Diagnostic::new(message)
                    .at(file, export.name.0)
                    .label("`.*` exports a type's constructors")
                    .help(format!("export `{name}` without `.*`")));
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
            let message = format!(
                "`{}` is not visible and cannot be exported",
                export.name.text(source)
            );
            return Err(Diagnostic::new(message).at(file, export.name.0));
        }
    }
    Ok(public)
}

pub(crate) fn name_clash(
    clash: Clash,
    symbols: &Symbols,
    file: &Source,
    syntax: &Module,
) -> Diagnostic {
    let name = symbols.text(clash.name);
    let kind = clash.kind;
    let source = file.text();
    // A module name shares the values' namespace.
    let namespace = if kind == "module" { "value" } else { kind };
    let declared = syntax.items.iter().find_map(|item| {
        let declared = match (namespace, item) {
            ("type", Item::Data(data)) => data.name,
            (
                "type",
                Item::Alias(AliasDecl { name, .. })
                | Item::Constraints(ConstraintAliasDecl { name, .. }),
            ) => *name,
            ("value", Item::Signature(signature)) => signature.name,
            ("value", Item::Clause(clause)) => clause.name,
            _ => return None,
        };
        (declared.text(source) == name).then_some(declared.0)
    });
    let imported_module = syntax.items.iter().find_map(|item| match item {
        Item::Import(super::ast::ImportDecl {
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
        let diagnostic = name_taken_by_module(name);
        let Some(declared) = declared else {
            return diagnostic.at(file, module);
        };
        return diagnostic
            .at(file, declared)
            .label("this declaration needs another name")
            .secondary(file, module, format!("this import binds `{name}`"));
    }
    let imported = syntax.items.iter().find_map(|item| match item {
        Item::Import(super::ast::ImportDecl {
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
    let taken = || Diagnostic::new(format!("the prelude already has a {kind} `{name}`"));
    let Some(declared) = declared else {
        let (imported, ..) = imported.expect("a module declares or imports each of its names");
        return taken()
            .at(file, imported)
            .label("imported here")
            .note(PRELUDE_SCOPE)
            .help("import it under another name");
    };
    match imported {
        Some((imported, module, constructors)) => {
            // A rename must preserve the first letter’s case.
            let renamed = if kind == "value" {
                format!("{module}_{name}")
            } else {
                format!("{}{name}", capitalised_words(module))
            };
            let constructors = if constructors { ".*" } else { "" };
            Diagnostic::new(format!("{kind} `{name}` is both imported and declared"))
                .at(file, declared)
                .label("declared here")
                .secondary(file, imported, "imported here")
                .help(format!(
                    "import it under another name, as `{{{name}{constructors}: {renamed}}}`"
                ))
        }
        None => taken()
            .at(file, declared)
            .label("declared here")
            .note(PRELUDE_SCOPE)
            .help("name it something else"),
    }
}

const PRELUDE_SCOPE: &str = "every module sees the prelude's types and values";

fn import_cycle(modules: &[PathBuf]) -> Diagnostic {
    let names: Vec<_> = modules
        .iter()
        .chain(modules.first())
        .map(|path| {
            format!(
                "`{}`",
                path.with_extension("")
                    .file_name()
                    .unwrap_or_default()
                    .display()
            )
        })
        .collect();
    let (first, following) = names.split_first().expect("a cycle has a module");
    Diagnostic::new("this import creates a cycle")
        .note(format!(
            "{first} imports {}",
            following.join(", which imports ")
        ))
        .help("move what the modules share into another module")
}

fn name_taken_by_module(name: &str) -> Diagnostic {
    Diagnostic::new(format!(
        "`{name}` is already the name of an imported module"
    ))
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
            let diagnostic = name_taken_by_module(text).at(file, other.span);
            let diagnostic = if other.module.is_some() {
                diagnostic
                    .label("this import binds the same name")
                    .help("import names from one of them, in braces")
            } else {
                diagnostic.label("this import needs another name")
            };
            return Some(diagnostic.secondary(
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
    ImportedModule { id: module, face }: ImportedModule<'_>,
    Declaration { item: import, tree }: Declaration<'_, super::ast::ImportDecl>,
    file: &Source,
    symbols: &mut Symbols,
) -> Result<(), Diagnostic> {
    let source = file.text();
    let exposures = match import.imported {
        Imported::Names(exposures) => exposures,
        Imported::Module => {
            let last = *tree[import.path].last().expect("an import names a module");
            let name = symbols.intern(last.text(source));
            if scope.values.contains_key(&name) {
                let message = format!("the prelude already has a value `{}`", last.text(source));
                return Err(Diagnostic::new(message)
                    .at(file, last.0)
                    .label("this import binds the same name"));
            }
            scope.modules.insert(name, module);
            return Ok(());
        }
    };
    for exposure in &tree[exposures] {
        renamed_alike(exposure, file)?;
        let exported = symbols.intern(exposure.exported.text(source));
        let local = symbols.intern(exposure.local.text(source));
        let mut found = false;
        if let Some(&canonical) = face.values.get(&exported) {
            insert_unique(
                &mut scope.values,
                local,
                canonical,
                symbols,
                "imported value",
            )
            .map_err(|diagnostic| diagnostic.at(file, exposure.local.0))?;
            found = true;
        }
        if let Some(binding) = face.types.get(&exported) {
            // The type keeps the constructors its module exports, which
            // `Type.Ctor` names; only `.*` also makes their bare words visible.
            let imported = binding.clone();
            if let Some(previous) = scope.types.get(&local)
                && previous.canonical != imported.canonical
            {
                let message = format!(
                    "imported type `{}` conflicts with an existing type",
                    symbols.text(local)
                );
                return Err(Diagnostic::new(message).at(file, exposure.local.0));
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
            let message = format!(
                "`{}` is not exported by `{module}`",
                exposure.exported.text(source)
            );
            return Err(Diagnostic::new(message)
                .at(file, exposure.exported.0)
                .label(format!("`{module}` does not export this")));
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
    let (expected_case, label, first) = if capitalised(exported) {
        let label = "a type or constructor is named in capitals";
        ("capitalised", label, first.to_ascii_uppercase())
    } else {
        let label = "a value or function is named in lowercase";
        ("lowercase", label, first.to_ascii_lowercase())
    };
    let suggested = format!("{first}{rest}");
    let constructors = if exposure.constructors { ".*" } else { "" };
    // Where the new name in the right case is the old one, as `shape` for
    // `Shape`, the rename asks for nothing the name does not already have.
    let help = if suggested == exported {
        format!("import it under its own name, as `{{{exported}{constructors}}}`")
    } else {
        format!("rename it as `{{{exported}{constructors}: {suggested}}}`")
    };
    let message = format!("`{exported}` is imported as `{local}`, which is not {expected_case}");
    Err(Diagnostic::new(message)
        .at(file, exposure.local.0)
        .label(label)
        .note("a capitalised word names a type or constructor, and a lowercase one a value or function")
        .help(help))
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
    kind: &'static str,
) -> Result<(), Clash> {
    for (&local, &canonical) in from {
        if let Some(previous) = into.get(&local)
            && *previous != canonical
        {
            return Err(Clash { kind, name: local });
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

fn insert_unique(
    map: &mut HashMap<Symbol, Symbol>,
    local: Symbol,
    canonical: Symbol,
    symbols: &Symbols,
    kind: &str,
) -> Result<(), Diagnostic> {
    if let Some(previous) = map.get(&local)
        && *previous != canonical
    {
        return Err(Diagnostic::new(format!(
            "{kind} `{}` conflicts with another declaration",
            symbols.text(local)
        )));
    }
    map.insert(local, canonical);
    Ok(())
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
        assert!(error.message.contains("not exported"));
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
