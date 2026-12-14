//! `faun docs`: a package's public surface as a static website.
//!
//! The pages follow the root module's export list. A type gets a page with
//! its methods, an exported module gets a directory, and functions stand on
//! their module's page. Each definition shows its signature as written, the
//! comment directly above it, its examples and its source, as `faun test`
//! associates them. The site needs no server: search reads a script.

mod definitions;
mod highlight;
mod html;
mod source_links;

use std::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::path::Path;

use faun_frontend::ast::Item;
use faun_frontend::diagnostic::Diagnostic;
use faun_frontend::modules::{LoadedModule, LoadedProgram};
use faun_frontend::{ModuleId, Symbol};

use definitions::{Definition, TypeDefinition};
pub(crate) use source_links::SourceLinks;

/// What a name in code or a comment links to, from the site's root.
pub(crate) type Links = HashMap<String, String>;

/// Writes the documentation of `program`'s package into `directory`, and
/// returns a warning for each public definition with no comment.
///
/// # Errors
/// Reports a file that cannot be written.
pub(crate) fn write(
    program: &LoadedProgram,
    directory: &Path,
    sources: Option<&SourceLinks>,
) -> Result<Vec<Diagnostic>, Diagnostic> {
    let package = program
        .module(program.entry)
        .path
        .file_stem()
        .map_or_else(String::new, |stem| stem.to_string_lossy().into_owned());
    let builder = Pages {
        program,
        sources,
        warnings: RefCell::default(),
    };
    let pages = builder.module(program.entry, &package, "");
    let site = html::Site::new(&package, &pages);
    for page in &pages {
        write_file(&directory.join(&page.path), &site.render(page))?;
    }
    write_file(&directory.join("search-index.js"), &site.search_index())?;
    write_file(&directory.join("style.css"), html::STYLE)?;
    write_file(&directory.join("search.js"), html::SEARCH)?;
    Ok(builder.warnings.into_inner())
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
            let warning = Diagnostic::new(format!("`{prefix}{}` has no comment", definition.name))
                .at(self.program.source(id), definition.name_span)
                .help("write what it returns in a comment directly above it")
                .into_warning();
            self.warnings.borrow_mut().push(warning);
        }
        let file = &self.program.module(id).path;
        Definition {
            link: self
                .sources
                .and_then(|sources| sources.link(file, definition.lines)),
            ..definition
        }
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

fn write_file(path: &Path, text: &str) -> Result<(), Diagnostic> {
    if let Some(directory) = path.parent() {
        fs::create_dir_all(directory).map_err(|error| {
            Diagnostic::new(format!("cannot create `{}`: {error}", directory.display()))
        })?;
    }
    fs::write(path, text)
        .map_err(|error| Diagnostic::new(format!("cannot write `{}`: {error}", path.display())))
}
