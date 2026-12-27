//! Finds files by following imports, collects their declarations, and then
//! links the modules in the order of their dependencies.
//!
//! A public module path can be resolved only after its package has been linked.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::lex::{Kind, lex};

use super::{
    Diagnostic, ImportItem, ImportPath, ImportSource, ImportedModule, Interface, LinkedImport,
    LoadError, LoadedModule, Loader, Loading, Module, ModuleFileError, ModuleId, Root, Source,
    cannot_read, declarations, existing_folder, exports, expose_import, import_cycle, import_paths,
    module_name_clash, module_path, name_clash, read_source, similar,
};

#[derive(Default)]
struct ModuleGraph {
    // IDs follow the order of the first visit. Linking uses a different order,
    // with dependencies before the modules that import them.
    modules: Vec<DiscoveredModule>,
    dependencies: Vec<ModuleImports>,
    visiting: Vec<PathBuf>,
}

struct DiscoveredModule {
    id: ModuleId,
    path: PathBuf,
    syntax: Module,
    package: usize,
}

struct Importer<'a> {
    root: &'a Root,
    file: &'a Source,
    path: &'a Path,
}

struct ModuleImports {
    file: Arc<Source>,
    id: ModuleId,
    edges: Vec<ImportEdge>,
}

struct ImportEdge {
    import: ImportPath,
    target: ImportTarget,
}

enum ImportTarget {
    Direct(ModuleId),
    // A package can re-export a module under a different path.
    Package(ModuleId),
}

struct LinkedImports {
    imports: Vec<LinkedImport>,
    sources: Vec<ImportSource>,
}

struct ParsedModule {
    file: Arc<Source>,
    syntax: Module,
}

/// The file of the package's own module, if `parts` names both that module and
/// a module of a dependency.
///
/// `visiting` contains the modules that are importing this one. The import
/// can't mean one of those, because that would be a cycle.
fn module_hidden_by_dependency(
    root: &Root,
    parts: &[String],
    visiting: &[PathBuf],
) -> Option<String> {
    let dependency = root.dependencies.get(&parts[0])?;
    let module = match module_path(&root.directory, parts) {
        Ok(module) => module,
        Err(ModuleFileError::Ambiguous { flat, .. }) => return Some(flat),
        Err(ModuleFileError::Missing { .. }) => return None,
    };
    let shown = module.strip_prefix(&root.directory).unwrap_or(&module);
    let shown = shown.display().to_string();
    let module = module.canonicalize().ok()?;
    let dependency = dependency.canonicalize().ok()?;
    // A dependency can be in a folder of this package. The modules in that
    // folder then belong to the dependency.
    let folder = dependency.parent()?;
    let directory = existing_folder(&root.directory).canonicalize().ok()?;
    let has_folder = folder != directory && folder.starts_with(directory);
    let is_dependency = module == dependency || has_folder && module.starts_with(folder);
    let is_own = !is_dependency && !visiting.contains(&module) && !has_header(&module);
    is_own.then_some(shown)
}

/// Returns whether a module has a package header. Such a module is the root of
/// another package, for example the next program in a folder of examples.
fn has_header(module: &Path) -> bool {
    let text = std::fs::read_to_string(module).unwrap_or_default();
    lex(&text).is_ok_and(|tokens| tokens[0].kind == Kind::KwPackage)
}

impl Loader {
    pub(super) fn load_module(
        &mut self,
        path: &Path,
        loading: Loading<'_>,
    ) -> Result<ModuleId, Diagnostic> {
        let mut graph = ModuleGraph::default();
        let entry = self.discover(path, loading, &mut graph)?;
        let imports = self.collect_declarations(graph)?;
        self.link_imports(imports)?;
        Ok(entry)
    }

    fn discover(
        &mut self,
        written: &Path,
        loading: Loading<'_>,
        graph: &mut ModuleGraph,
    ) -> Result<ModuleId, Diagnostic> {
        let built_in = crate::standard::built_in(written);
        let path = match built_in {
            Some(_) => written.to_path_buf(),
            // An open buffer may belong to a file that isn't saved yet.
            None if self.fetched.open_text(written).is_some() => written.to_path_buf(),
            None => written
                .canonicalize()
                .map_err(|error| cannot_read(written, error))?,
        };
        if let Some(&id) = self.loaded.get(&path) {
            return Ok(id);
        }
        if let Some(first) = graph.visiting.iter().position(|visited| *visited == path) {
            return Err(import_cycle(&graph.visiting[first..]));
        }
        if matches!(loading, Loading::Standard(_)) {
            self.standard_root = path.parent().map(Path::to_path_buf);
        }
        let ParsedModule { file, syntax } = self.read_module(&path, built_in)?;
        let root = self.root(loading, &syntax, &path, &file)?;
        let imports = import_paths(&syntax, &file);
        let index = self.modules.len() + graph.modules.len();
        let id = ModuleId::new(u32::try_from(index).expect("fewer than 2^32 loaded modules"));
        graph.modules.push(DiscoveredModule {
            id,
            path: path.clone(),
            syntax,
            package: root.package,
        });
        graph.visiting.push(path.clone());
        let importer = Importer {
            root: &root,
            file: &file,
            path: &path,
        };
        let edges = self.discover_imports(&importer, imports, graph)?;
        graph.visiting.pop();
        graph.dependencies.push(ModuleImports { file, id, edges });
        self.loaded.insert(path, id);
        Ok(id)
    }

    fn discover_imports(
        &mut self,
        importer: &Importer<'_>,
        imports: Vec<ImportPath>,
        graph: &mut ModuleGraph,
    ) -> Result<Vec<ImportEdge>, Diagnostic> {
        let mut edges = Vec::with_capacity(imports.len());
        for import in imports {
            let target = self
                .discover_import(importer, &import, graph)
                .map_err(|error| error.or_at(importer.file, import.span))?;
            edges.push(ImportEdge { import, target });
        }
        Ok(edges)
    }

    fn discover_import(
        &mut self,
        importer: &Importer<'_>,
        import: &ImportPath,
        graph: &mut ModuleGraph,
    ) -> Result<ImportTarget, Diagnostic> {
        let root = importer.root;
        let parts = &import.parts;
        if parts.as_slice() == ["faun", "host"] {
            return self
                .host
                .map(ImportTarget::Direct)
                .ok_or_else(|| LoadError::HostImportsItself.unplaced());
        }
        if let Some(package) = self.package_root(root, &parts[0], graph)? {
            if let Some(module) = module_hidden_by_dependency(root, parts, &graph.visiting) {
                let dependency = parts[0].clone();
                let error = LoadError::ModuleOrDependency { module, dependency };
                return Err(error.at(importer.file, import.path_span()));
            }
            return Ok(ImportTarget::Package(package));
        }
        let module = module_path(&root.directory, parts).map_err(|error| {
            LoadError::ImportedModule {
                path: parts.join("."),
                similar: similar::module(self, root, parts, importer.path),
                error,
            }
            .at(importer.file, import.path_span())
        })?;
        let id = self.discover(&module, Loading::Within(root), graph)?;
        Ok(ImportTarget::Direct(id))
    }

    fn collect_declarations(
        &mut self,
        graph: ModuleGraph,
    ) -> Result<Vec<ModuleImports>, Diagnostic> {
        for DiscoveredModule {
            id,
            path,
            syntax,
            package,
        } in graph.modules
        {
            let file = self
                .sources
                .get(syntax.source)
                .expect("a discovered module has a source");
            let namespace = self.symbols.intern(&self.namespace(&path, id));
            let scope = declarations(&syntax, file, namespace, &mut self.symbols)?;
            self.modules.push(LoadedModule {
                id,
                path,
                source: syntax.source,
                syntax,
                namespace,
                scope: scope.into(),
                public: Interface::default().into(),
                import_sources: Vec::new(),
            });
            self.packages_of.push(package);
        }
        Ok(graph.dependencies)
    }

    fn link_imports(&mut self, imports: Vec<ModuleImports>) -> Result<(), Diagnostic> {
        for ModuleImports { file, id, edges } in imports {
            let file = file.as_ref();
            let module = &self.modules[id.index()];
            let links = self.resolve_imports(file, edges)?;
            if let Some(clash) = module_name_clash(&links.imports, &module.syntax, file) {
                return Err(clash);
            }
            let scope = self.module_scope(id, file, links.imports)?;
            let module = &mut self.modules[id.index()];
            let public = exports(
                &module.syntax,
                file,
                &scope,
                self.prelude.as_ref(),
                &mut self.symbols,
            )?;
            module.scope = scope.into();
            module.public = public.into();
            module.import_sources = links.sources;
        }
        Ok(())
    }

    fn resolve_imports(
        &self,
        file: &Source,
        edges: Vec<ImportEdge>,
    ) -> Result<LinkedImports, Diagnostic> {
        let mut imports = Vec::with_capacity(edges.len());
        let mut sources = Vec::with_capacity(edges.len() + 1);
        if let Some(standard) = &self.standard {
            sources.push(ImportSource {
                path: "faun".to_owned(),
                module: standard.module,
            });
        }
        for ImportEdge { import, target } in edges {
            let dependency = match target {
                ImportTarget::Direct(id) => id,
                ImportTarget::Package(root) => {
                    self.exported_module(root, &import.parts).map_err(|error| {
                        self.not_public(root, &import.parts, &error)
                            .at(file, import.part_spans[error.at])
                    })?
                }
            };
            imports.push(LinkedImport {
                item_index: import.item_index,
                dependency,
            });
            sources.push(ImportSource {
                path: import.parts.join("."),
                module: dependency,
            });
        }
        if let Some(host) = self.host
            && sources.iter().all(|source| source.module != host)
        {
            sources.push(ImportSource {
                path: "faun.host".to_owned(),
                module: host,
            });
        }
        Ok(LinkedImports { imports, sources })
    }

    fn module_scope(
        &mut self,
        id: ModuleId,
        file: &Source,
        imports: Vec<LinkedImport>,
    ) -> Result<Interface, Diagnostic> {
        let module = &self.modules[id.index()];
        let mut scope = self.prelude.clone().unwrap_or_default();
        for LinkedImport {
            item_index,
            dependency,
        } in imports
        {
            let imported = &self.modules[dependency.index()];
            let same_package = self.packages_of[dependency.index()] == self.packages_of[id.index()];
            expose_import(
                &mut scope,
                ImportedModule {
                    id: dependency,
                    face: &imported.public,
                    own_package: same_package.then_some(&imported.scope),
                },
                ImportItem {
                    syntax: &module.syntax,
                    index: item_index,
                },
                file,
                &mut self.symbols,
            )?;
        }
        scope
            .merge(&module.scope)
            .map_err(|clash| name_clash(clash, &self.symbols, file, &module.syntax))?;
        Ok(scope)
    }

    /// The root module of the package that `name` refers to inside `root`,
    /// which is `faun` or a dependency of `root`.
    ///
    /// Any other name returns `None`, because the import is then a path within
    /// the package of `root`.
    fn package_root(
        &mut self,
        root: &Root,
        name: &str,
        graph: &mut ModuleGraph,
    ) -> Result<Option<ModuleId>, Diagnostic> {
        if name == "faun"
            && let Some(standard) = &self.standard
        {
            return Ok(Some(standard.module));
        }
        let Some(dependency) = root.dependencies.get(name) else {
            return Ok(None);
        };
        let package = self.package_at(dependency);
        let module = self.discover(dependency, Loading::Package(package), graph)?;
        Ok(Some(module))
    }

    fn read_module(
        &mut self,
        path: &Path,
        built_in: Option<&str>,
    ) -> Result<ParsedModule, Diagnostic> {
        let name = self.shown(path);
        if let Some(root) = self.fetched.take_root(path) {
            let file = self.sources.insert(name, root.file.into_text());
            let mut syntax = root.syntax.map_err(|error| error.into_diagnostic(&file))?;
            syntax.source = file.id();
            return Ok(ParsedModule { file, syntax });
        }
        let text = match self.fetched.open_text(path) {
            Some(open) => open.to_owned(),
            None => read_source(path, built_in)?,
        };
        let file = self.sources.insert(name, text);
        let syntax = crate::parse::parse_module(&file)?;
        Ok(ParsedModule { file, syntax })
    }
}
