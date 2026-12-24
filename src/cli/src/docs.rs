//! `faun docs`: a package's public surface as a static website.
//!
//! The pages follow the root module's export list. A type gets a page with
//! its methods, an exported module gets a directory, and functions stand on
//! their module's page. Each definition shows its signature as written, the
//! comment directly above it and its examples, as `faun test` associates
//! them. Its source is a link where it has an address online, and otherwise
//! folded on the page. The site needs no server and loads nothing from
//! elsewhere: search reads a script, and the fonts are written beside it.

mod definitions;
mod highlight;
mod html;
mod source_links;

use std::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::path::Path;

use faun_diagnostics::Diagnostic;
use faun_diagnostics::commands::{cannot_create, cannot_write};
use faun_diagnostics::warnings::undocumented;
use faun_frontend::ast::Item;
use faun_frontend::check::written_scheme;
use faun_frontend::modules::{LoadedModule, LoadedProgram};
use faun_frontend::{CheckedProgram, ModuleId, Symbol};

use definitions::{Definition, Origin, TypeDefinition};
pub(crate) use source_links::SourceLinks;

/// What a name in code or a comment links to, from the site's root.
pub(crate) type Links = HashMap<String, String>;

/// Each checked definition's type as a signature writes it, by its module and
/// where its first line starts.
pub(crate) type Inferred = HashMap<(ModuleId, u32), String>;

/// The types of a checked program's definitions, for those written without a
/// signature.
pub(crate) fn inferred(checked: &CheckedProgram) -> Inferred {
    let symbols = &checked.context.symbols;
    checked
        .program
        .functions
        .iter()
        .map(|function| {
            let written = written_scheme(&function.scheme, symbols);
            ((function.module, function.span.start), written)
        })
        .collect()
}

/// Writes the documentation of `program`'s package into `directory`, and
/// returns a warning for each public definition with no comment.
///
/// # Errors
/// Reports a file that cannot be written.
pub(crate) fn write(
    program: &LoadedProgram,
    inferred: &Inferred,
    directory: &Path,
    sources: Option<&SourceLinks>,
    home: Option<&str>,
) -> Result<Vec<Diagnostic>, Diagnostic> {
    let package = program
        .module(program.entry)
        .path
        .file_stem()
        .map_or_else(String::new, |stem| stem.to_string_lossy().into_owned());
    let builder = Pages {
        program,
        inferred,
        sources,
        warnings: RefCell::default(),
    };
    let mut pages = builder.module(program.entry, &package, "");
    // Only the standard library's own package contains the prelude, and only
    // there is the target's host mounted, as `faun.host`.
    let name = if program.package.contains(&program.prelude) {
        let host = builder.module(program.host, "host", "host/");
        pages[0].children.push(summary("host", &host[0]));
        pages.extend(host);
        PackageName::STANDARD_LIBRARY
    } else {
        PackageName::of_root(&package)
    };
    let site = html::Site::new(name, &pages, home);
    for page in &pages {
        write_file(&directory.join(&page.path), site.render(page))?;
    }
    write_file(&directory.join("search-index.js"), site.search_index())?;
    for (path, contents) in html::SHARED {
        write_file(&directory.join(path), contents)?;
    }
    Ok(builder.warnings.into_inner())
}

/// What the pages call the package.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PackageName<'a> {
    pub title: &'a str,
    pub in_sentence: &'a str,
}

impl<'a> PackageName<'a> {
    const STANDARD_LIBRARY: Self = Self {
        title: "Standard library",
        in_sentence: "the standard library",
    };

    const fn of_root(module: &'a str) -> Self {
        Self {
            title: module,
            in_sentence: module,
        }
    }
}

/// One HTML file: a module's or a type's.
#[derive(Debug)]
pub(crate) struct Page {
    /// From the site's root, as `List.html` or `combinatorics/index.html`.
    pub path: String,
    pub title: String,
    pub kind: PageKind,
    pub comment: String,
    /// A type's declaration, as its export shows it.
    pub declaration: Option<String>,
    pub definitions: Vec<Definition>,
    /// The types and modules a module page leads to.
    pub children: Vec<Child>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PageKind {
    Module,
    Type,
}

/// A page that a module page lists, with the first paragraph of its comment.
#[derive(Debug)]
pub(crate) struct Child {
    pub name: String,
    pub path: String,
    pub kind: PageKind,
    pub summary: String,
}

struct Pages<'a> {
    program: &'a LoadedProgram,
    inferred: &'a Inferred,
    sources: Option<&'a SourceLinks>,
    warnings: RefCell<Vec<Diagnostic>>,
}

impl Pages<'_> {
    /// The page of `id` and the pages beneath it. `directory` ends in `/`
    /// unless it is the root.
    fn module(&self, id: ModuleId, title: &str, directory: &str) -> Vec<Page> {
        let module = self.program.module(id);
        let source = self.program.source(id).text();
        let mut page = Page {
            path: format!("{directory}index.html"),
            title: title.to_owned(),
            kind: PageKind::Module,
            comment: definitions::module_comment(source),
            declaration: None,
            definitions: Vec::new(),
            children: Vec::new(),
        };
        let mut beneath = Vec::new();
        for (name, constructors) in exports(module, source) {
            if let Some(&child) = self.find(&module.public.modules, &name) {
                let pages = self.module(child, &name, &format!("{directory}{name}/"));
                page.children.push(summary(&name, &pages[0]));
                beneath.extend(pages);
            } else if let Some(binding) = self.find(&module.public.types, &name) {
                let type_page = self.type_page(binding.canonical, &name, directory, constructors);
                page.children.push(summary(&name, &type_page));
                beneath.push(type_page);
            } else if let Some(&canonical) = self.find(&module.public.values, &name) {
                page.definitions.extend(self.value(canonical, &name));
            }
        }
        let mut pages = vec![page];
        pages.extend(beneath);
        pages
    }

    fn type_page(&self, canonical: Symbol, name: &str, directory: &str, open: bool) -> Page {
        let (id, local) = self.declared(canonical);
        let source = self.program.source(id).text();
        let found = definitions::type_definition(&self.program.module(id).syntax, source, &local);
        let TypeDefinition {
            comment,
            declaration,
            sealed,
            methods,
        } = found.unwrap_or_else(|| TypeDefinition {
            comment: String::new(),
            declaration: name.to_owned(),
            sealed: name.to_owned(),
            methods: Vec::new(),
        });
        // A module mainly contains one type, so its comment describes it.
        let comment = if comment.is_empty() && id != self.program.entry {
            definitions::module_comment(source)
        } else {
            comment
        };
        Page {
            path: format!("{directory}{name}.html"),
            title: name.to_owned(),
            kind: PageKind::Type,
            comment,
            declaration: Some(if open { declaration } else { sealed }),
            definitions: methods
                .into_iter()
                .map(|method| self.placed(id, &format!("{name}."), method))
                .collect(),
            children: Vec::new(),
        }
    }

    fn value(&self, canonical: Symbol, name: &str) -> Option<Definition> {
        let (id, local) = self.declared(canonical);
        let module = &self.program.module(id).syntax;
        let found = definitions::definitions(module, self.program.source(id).text())
            .into_iter()
            .find(|definition| definition.name == local)?;
        Some(self.placed(
            id,
            "",
            Definition {
                name: name.to_owned(),
                ..found
            },
        ))
    }

    /// `definition` with its link, warned of where it has no comment.
    fn placed(&self, id: ModuleId, prefix: &str, definition: Definition) -> Definition {
        if definition.comment.is_empty() {
            let warning = undocumented(&format!("{prefix}{}", definition.name))
                .at_source(self.program.source(id), definition.name_span)
                .into_warning();
            self.warnings.borrow_mut().push(warning);
        }
        let file = &self.program.module(id).path;
        let signature =
            (definition.signature.clone()).or_else(|| self.inferred_signature(id, &definition));
        Definition {
            signature,
            origin: Origin {
                file: file
                    .file_name()
                    .map_or_else(String::new, |name| name.to_string_lossy().into_owned()),
                link: self
                    .sources
                    .and_then(|sources| sources.link(file, definition.lines)),
            },
            ..definition
        }
    }

    /// The signature the checker inferred for a definition written without
    /// one. A value's type is its result's, as its signature would write it.
    fn inferred_signature(&self, id: ModuleId, definition: &Definition) -> Option<String> {
        let ty = self.inferred.get(&(id, definition.name_span.start))?;
        let after_name = definition
            .source
            .trim_start()
            .strip_prefix(&definition.name)?;
        let ty = match ty.strip_prefix("() -> ") {
            Some(result) if after_name.trim_start().starts_with('=') => result,
            _ => ty,
        };
        Some(format!("{} : {ty}", definition.name))
    }

    /// The module that declares a global, and its name there.
    fn declared(&self, canonical: Symbol) -> (ModuleId, String) {
        let symbols = &self.program.symbols;
        let local = symbols.spelling(canonical).to_owned();
        let text = symbols.text(canonical);
        let namespace = &text[..text.len() - local.len()];
        let declaring = self
            .program
            .modules
            .iter()
            .find(|module| format!("{}$$", symbols.text(module.namespace)) == namespace)
            .expect("a global's namespace is a loaded module's");
        (declaring.id, local)
    }

    /// What an interface binds `name` to.
    fn find<'m, T, S>(&self, bound: &'m HashMap<Symbol, T, S>, name: &str) -> Option<&'m T>
    where
        S: std::hash::BuildHasher,
    {
        let symbols = &self.program.symbols;
        bound
            .iter()
            .find_map(|(key, value)| (symbols.text(*key) == name).then_some(value))
    }
}

/// The names `module` exports, in the order its export list writes them,
/// each with whether its constructors go with it.
fn exports(module: &LoadedModule, source: &str) -> Vec<(String, bool)> {
    let syntax = &module.syntax;
    syntax
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Exports(exports) => Some(&syntax.tree[exports.exports]),
            _ => None,
        })
        .flatten()
        .map(|export| (export.name.text(source).to_owned(), export.constructors))
        .collect()
}

fn summary(name: &str, page: &Page) -> Child {
    Child {
        name: name.to_owned(),
        path: page.path.clone(),
        kind: page.kind,
        summary: page.comment.split("\n\n").next().unwrap_or("").to_owned(),
    }
}

fn write_file(path: &Path, contents: impl AsRef<[u8]>) -> Result<(), Diagnostic> {
    if let Some(directory) = path.parent() {
        fs::create_dir_all(directory).map_err(|error| cannot_create(directory, &error))?;
    }
    fs::write(path, contents).map_err(|error| cannot_write(path, &error))
}
