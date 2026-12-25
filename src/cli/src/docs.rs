//! `faun docs` writes a package's public API as a static website.
//!
//! The pages follow the root module's export list. Each type has a page with
//! its methods, and each exported module has a directory. Functions are on the
//! page of their module.
//!
//! A definition is shown with its signature, the comment directly above it, and
//! its examples, which `faun test` finds by the same rule. It has a link to its
//! source if the source has an address online. Otherwise the page contains the
//! source, folded.
//!
//! The site needs no server and loads nothing from elsewhere. The search index
//! is a script, and the fonts are written with the pages.
//!
//! A package may have a root module for each of several targets. The pages are
//! made for each target and then merged by name. See [`variants`].

mod definitions;
mod highlight;
mod html;
mod parts;
mod source_links;
mod variants;

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use faun_diagnostics::Diagnostic;
use faun_diagnostics::commands::{cannot_create, cannot_write};
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::warnings::{comment_above_header, undocumented};
use faun_frontend::ast::{Item, Span};
use faun_frontend::check::written_scheme;
use faun_frontend::modules::{LoadedModule, LoadedProgram};
use faun_frontend::{CheckedProgram, ModuleId, Symbol};

use definitions::{Definition, Origin, TypeDefinition};
pub(crate) use source_links::{SourceLinks, directory_of};
use variants::{Variants, merge};

/// The address of each name that code or a comment can link to, from the site's
/// root.
pub(crate) type Links = HashMap<String, String>;

/// The type of each checked definition, as a signature would write it. The key
/// is the definition's module and the byte where its first clause starts.
pub(crate) type Inferred = HashMap<(ModuleId, u32), String>;

/// Returns the types of a checked program's definitions. The pages use them for
/// definitions without a signature.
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

/// A package as one target sees it.
pub(crate) struct Documented {
    /// The target's title.
    pub target: &'static str,
    pub program: LoadedProgram,
    pub inferred: Inferred,
}

/// Writes the documentation of a package into `directory`. Returns warnings,
/// such as one for each public definition with no comment.
///
/// # Errors
/// Reports a file that cannot be written.
pub(crate) fn write(
    package: &[Documented],
    directory: &Path,
    sources: Option<&SourceLinks>,
    home: Option<&str>,
) -> Result<Vec<Diagnostic>, Diagnostic> {
    let warnings = RefCell::default();
    let mut pages: Vec<Page> = Vec::new();
    for documented in package {
        let builder = Pages {
            documented,
            sources,
            warnings: &warnings,
        };
        merge(&mut pages, builder.all(), Page::is_same, Page::join);
    }
    let root = root_name(&package[0].program);
    let name = package_name(&package[0].program, &root);
    let site = html::Site::new(name, &pages, home);
    for page in &pages {
        write_file(&directory.join(&page.path), site.render(page))?;
    }
    write_file(&directory.join("search-index.js"), site.search_index())?;
    for (path, contents) in html::SHARED {
        write_file(&directory.join(path), contents)?;
    }
    Ok(warnings.into_inner().given)
}

/// The name of the root module's file.
fn root_name(program: &LoadedProgram) -> String {
    let path = &program.module(program.entry).path;
    path.file_stem()
        .map_or_else(String::new, |stem| stem.to_string_lossy().into_owned())
}

/// Returns whether the package is the standard library, which is the only one
/// that contains the prelude.
fn is_standard_library(program: &LoadedProgram) -> bool {
    program.package.contains(&program.prelude)
}

fn package_name<'a>(program: &LoadedProgram, root: &'a str) -> PackageName<'a> {
    if is_standard_library(program) {
        PackageName::STANDARD_LIBRARY
    } else if program.entry == program.host {
        PackageName::HOST
    } else {
        PackageName::of_root(root)
    }
}

/// The package's name, as the pages write it.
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

    /// A target's host, by the name that programs import it with.
    const HOST: Self = Self::of_root("faun.host");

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
    pub comment: Variants<String>,
    /// A type's declaration. It shows the constructors only if the module
    /// exports them.
    pub declaration: Option<Variants<String>>,
    pub definitions: Vec<Variants<Definition>>,
    /// The types and modules that a module's page links to.
    pub children: Vec<Child>,
}

impl Page {
    fn is_same(&self, other: &Self) -> bool {
        self.path == other.path
    }

    /// Adds the same page as it is on a target documented after this one's.
    fn join(&mut self, other: Self) {
        self.comment.extend(other.comment);
        if let (Some(known), Some(more)) = (&mut self.declaration, other.declaration) {
            known.extend(more);
        }
        merge(
            &mut self.definitions,
            other.definitions,
            |a, b| a.first().name == b.first().name,
            Variants::extend,
        );
        merge(
            &mut self.children,
            other.children,
            |a, b| a.path == b.path && a.heading == b.heading,
            |known, more| known.summary.extend(more.summary),
        );
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PageKind {
    Module,
    Type,
}

/// A page that a module page lists, with the first paragraph of its comment.
#[derive(Clone, Debug)]
pub(crate) struct Child {
    pub name: String,
    pub path: String,
    pub kind: PageKind,
    pub summary: Variants<String>,
    /// The comment above it in the export list.
    pub heading: Option<String>,
}

/// The warnings so far, with the place of each. A definition that several
/// targets share gets only one.
#[derive(Default)]
struct Warnings {
    given: Vec<Diagnostic>,
    places: HashSet<(PathBuf, u32)>,
}

struct Pages<'a> {
    documented: &'a Documented,
    sources: Option<&'a SourceLinks>,
    warnings: &'a RefCell<Warnings>,
}

impl Pages<'_> {
    fn all(&self) -> Vec<Page> {
        let program = self.program();
        let mut pages = self.module(program.entry, &root_name(program), "");
        // Only the standard library's site includes the target's host, as
        // `faun.host`.
        if is_standard_library(program) {
            let host = self.module(program.host, "host", "host/");
            pages[0].children.push(child("host", None, &host[0]));
            pages.extend(host);
        }
        pages
    }

    const fn program(&self) -> &LoadedProgram {
        &self.documented.program
    }

    fn here<T>(&self, value: T) -> Variants<T> {
        Variants::on(self.documented.target, value)
    }

    /// Returns the page of the module `id`, then the pages below it.
    /// `directory` ends in `/`, or is empty for the root.
    fn module(&self, id: ModuleId, title: &str, directory: &str) -> Vec<Page> {
        let module = self.program().module(id);
        let source = self.program().source(id).text();
        if let Some(header) = definitions::header_below_comment(source) {
            self.warn(id, header, comment_above_header());
        }
        let mut page = Page {
            path: format!("{directory}index.html"),
            title: title.to_owned(),
            kind: PageKind::Module,
            comment: self.here(definitions::module_comment(source)),
            declaration: None,
            definitions: Vec::new(),
            children: Vec::new(),
        };
        let mut beneath = Vec::new();
        for Export {
            name,
            constructors,
            heading,
        } in exports(module, source)
        {
            if let Some(&exported) = self.find(&module.public.modules, &name) {
                let pages = self.module(exported, &name, &format!("{directory}{name}/"));
                page.children.push(child(&name, heading, &pages[0]));
                beneath.extend(pages);
            } else if let Some(binding) = self.find(&module.public.types, &name) {
                let type_page = self.type_page(binding.canonical, &name, directory, constructors);
                page.children.push(child(&name, heading, &type_page));
                beneath.push(type_page);
            } else if let Some(&canonical) = self.find(&module.public.values, &name) {
                let value = self.value(canonical, &name);
                page.definitions.extend(value.map(|value| self.here(value)));
            }
        }
        let mut pages = vec![page];
        pages.extend(beneath);
        pages
    }

    fn type_page(&self, canonical: Symbol, name: &str, directory: &str, open: bool) -> Page {
        let (id, local) = self.declared(canonical);
        let source = self.program().source(id).text();
        let syntax = &self.program().module(id).syntax;
        let found = definitions::type_definition(syntax, source, &local);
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
        // A module mainly contains one type, so the module's comment describes
        // the type.
        let comment = if comment.is_empty() && id != self.program().entry {
            definitions::module_comment(source)
        } else {
            comment
        };
        Page {
            path: format!("{directory}{name}.html"),
            title: name.to_owned(),
            kind: PageKind::Type,
            comment: self.here(comment),
            declaration: Some(self.here(if open { declaration } else { sealed })),
            definitions: methods
                .into_iter()
                .map(|method| self.here(self.placed(id, &format!("{name}."), method)))
                .collect(),
            children: Vec::new(),
        }
    }

    fn value(&self, canonical: Symbol, name: &str) -> Option<Definition> {
        let (id, local) = self.declared(canonical);
        let module = &self.program().module(id).syntax;
        let source = self.program().source(id).text();
        let found = definitions::definition(module, source, &local)?;
        Some(self.placed(
            id,
            "",
            Definition {
                name: name.to_owned(),
                ..found
            },
        ))
    }

    fn warn(&self, id: ModuleId, span: Span, warning: Message) {
        let mut warnings = self.warnings.borrow_mut();
        let place = (self.program().module(id).path.clone(), span.start);
        if warnings.places.insert(place) {
            let warning = warning.at_source(self.program().source(id), span);
            warnings.given.push(warning.into_warning());
        }
    }

    /// Adds the signature and the link to the source. Warns if the definition
    /// has no comment.
    fn placed(&self, id: ModuleId, prefix: &str, definition: Definition) -> Definition {
        let file = &self.program().module(id).path;
        if definition.comment.is_empty() && !definition.is_derived {
            let warning = undocumented(&format!("{prefix}{}", definition.name));
            self.warn(id, definition.name_span, warning);
        }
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

    /// Returns the signature that the checker inferred for a definition without
    /// one. The checker gives a value such as `x = 1` the type `() -> Nat`, so
    /// this removes the `() -> `.
    fn inferred_signature(&self, id: ModuleId, definition: &Definition) -> Option<String> {
        let ty = self
            .documented
            .inferred
            .get(&(id, definition.name_span.start))?;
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

    /// Returns the module that declares a global, and the global's name there.
    fn declared(&self, canonical: Symbol) -> (ModuleId, String) {
        let symbols = &self.program().symbols;
        let local = symbols.spelling(canonical).to_owned();
        let text = symbols.text(canonical);
        let namespace = &text[..text.len() - local.len()];
        let declaring = self
            .program()
            .modules
            .iter()
            .find(|module| format!("{}$$", symbols.text(module.namespace)) == namespace)
            .expect("a global's namespace is a loaded module's");
        (declaring.id, local)
    }

    /// Returns the entry for `name` in `bound`, which is part of a module's
    /// interface.
    fn find<'m, T, S>(&self, bound: &'m HashMap<Symbol, T, S>, name: &str) -> Option<&'m T>
    where
        S: std::hash::BuildHasher,
    {
        let symbols = &self.program().symbols;
        bound
            .iter()
            .find_map(|(key, value)| (symbols.text(*key) == name).then_some(value))
    }
}

struct Export {
    name: String,
    constructors: bool,
    heading: Option<String>,
}

/// Returns the names that `module` exports, in source order. A comment on a
/// line of its own in the export list is the heading of the names after it.
fn exports(module: &LoadedModule, source: &str) -> Vec<Export> {
    let syntax = &module.syntax;
    let mut found = Vec::new();
    for item in &syntax.items {
        let Item::Exports(exports) = item else {
            continue;
        };
        let mut heading = None;
        let mut start = exports.span.start;
        for export in &syntax.tree[exports.exports] {
            let above = Span {
                start,
                end: export.name.0.start,
            };
            heading = definitions::heading(above.text(source)).or(heading);
            start = export.name.0.end;
            found.push(Export {
                name: export.name.text(source).to_owned(),
                constructors: export.constructors,
                heading: heading.clone(),
            });
        }
    }
    found
}

fn child(name: &str, heading: Option<String>, page: &Page) -> Child {
    Child {
        name: name.to_owned(),
        path: page.path.clone(),
        kind: page.kind,
        summary: (page.comment)
            .map(|comment| comment.split("\n\n").next().unwrap_or("").to_owned()),
        heading,
    }
}

fn write_file(path: &Path, contents: impl AsRef<[u8]>) -> Result<(), Diagnostic> {
    if let Some(directory) = path.parent() {
        fs::create_dir_all(directory).map_err(|error| cannot_create(directory, &error))?;
    }
    fs::write(path, contents).map_err(|error| cannot_write(path, &error))
}
