//! Load each sibling once, and index it after the files that it imports.
use crate::{
    Diagnostic, Emitter, Target,
    check::{ERRORS, RECORD, Ty},
    explain::{Named, Plan, Rewriter},
    front::{self, Retry},
    index::{DefId, Index, Prelude, SharedRecords, Trace, index},
    infer::{self, Signatures},
    reach::Reach,
    standard::{EXPORTS, HOST_FIELDS, Library, PRELUDE, lookup, module},
};
use faun_diagnostics::{Expectation, Failure, Source, diagnostic::Location};
use faun_syntax::SyntaxError;
use faun_syntax::ast::{self, Export, Exposure, Imported, Item, Name};
use faun_syntax::examples::{examples, whole_expectation};
use faun_syntax::lex::{self, Kind, Token};
use rustc_hash::{FxHashMap, FxHashSet};
use std::{
    borrow::Cow,
    fs,
    path::{Component, Path, PathBuf},
};

type Result<T> = std::result::Result<T, Diagnostic>;

pub(super) struct Package<'a> {
    target: &'static Library,
    paths: Vec<PathBuf>,
    files: Vec<File<'a>>,
    /// Imports form edges even when they expose no names.
    edges: Vec<(usize, usize, Name)>,
    imports: Vec<(usize, usize, Name, Exposure)>,
    /// The first file of the package that each file is in.
    packages: Vec<usize>,
    /// The first file of a package, and the name and path of each package it uses.
    uses: Vec<(usize, String, Option<PathBuf>)>,
    exports: Vec<(usize, Export)>,
    /// What each file imports from the library, and the module if the prelude
    /// doesn't have it.
    library_imports: Vec<(usize, Option<usize>, Exposure)>,
    /// Each module that a file names or imports, together with its dependencies.
    library: u64,
    /// Whether any file declares an alias such as `Mode = [Slow, Fast]`.
    sets: bool,
    resources: bool,
    pub(super) trace: Trace,
    /// The expectations to run in place of `main!`, by their number, if not all.
    pub(super) tests: Option<Tests>,
    /// The files of the program's own package, in the order of their imports.
    own: Vec<usize>,
}

/// Which expectations to run.
pub(super) enum Tests {
    All,
    Only(Vec<usize>),
}

/// False expectations and how to get the values of their parts.
pub(super) struct Explained {
    /// Each expectation, without values.
    pub(super) failures: Vec<Failure>,
    /// What the output of the package means.
    pub(super) plan: Plan,
    pub(super) package: Result<Package<'static>>,
}

struct File<'a> {
    source: Cow<'a, str>,
    tokens: Vec<Token>,
    body: usize,
    parsed: Option<Box<ast::Module>>,
    debug: Vec<ast::Span>,
}

#[cfg(test)]
fn syntax(path: &Path, source: &str) -> Result<(ast::Module, Vec<Token>)> {
    faun_syntax::parse_with_tokens(source).map_err(|errors| diagnostic(path, source, errors))
}

/// Shows the first of a file's syntax errors.
#[cold]
pub(super) fn diagnostic(path: &Path, text: &str, errors: Vec<SyntaxError>) -> Diagnostic {
    let first = errors.into_iter().next().expect("a syntax error");
    let error = first.into_inner();
    error.message.at_source(&source(path, text), error.span)
}

fn language_version(text: &str) -> std::result::Result<(), &'static str> {
    let invalid = "expected a major and minor version";
    let (major, minor) = text.split_once('.').ok_or(invalid)?;
    let number = |part: &str| {
        if part.bytes().all(|b| b.is_ascii_digit()) {
            part.parse::<u64>().map_err(|_| invalid)
        } else {
            Err(invalid)
        }
    };
    let installed = (
        number(env!("CARGO_PKG_VERSION_MAJOR"))?,
        number(env!("CARGO_PKG_VERSION_MINOR"))?,
    );
    if (number(major)?, number(minor)?) > installed {
        return Err("this package needs a newer version of Faun");
    }
    Ok(())
}

fn decoded(text: &str, spans: &[ast::Span]) -> Option<String> {
    spans
        .iter()
        .map(|p| faun_syntax::literal::decode_text(p.text(text)).ok())
        .collect()
}

/// Whether two paths lead to one file, as `a/../b.fn` and `b.fn` do.
fn same_file(a: &Path, b: &Path) -> bool {
    let leaves = |p: &Path| p.components().any(|c| c == Component::ParentDir);
    a == b
        || a.file_name() == b.file_name()
            && (leaves(a) || leaves(b))
            && matches!((a.canonicalize(), b.canonicalize()), (Ok(a), Ok(b)) if a == b)
}

/// A module named `a.b` lives in a/b.fn or a/b/b.fn, relative to
/// the package root even when a file in a subdirectory imports it.
fn module_file(mut base: PathBuf) -> Result<Option<PathBuf>> {
    let mut nested = base.join(base.file_name().ok_or("missing module name")?);
    base.add_extension("fn");
    nested.add_extension("fn");
    match (base.is_file(), nested.is_file()) {
        (true, false) => Ok(Some(base)),
        (false, true) => Ok(Some(nested)),
        (false, false) => Ok(None),
        (true, true) => Err(format!("ambiguous module {}", base.display()).into()),
    }
}

pub(super) fn source(path: &Path, text: &str) -> Source {
    Source::detached(path, text.to_owned())
}

/// Load a program and the files that it imports, to check it for a target.
pub(super) fn load<'a>(
    target: &str,
    root: impl Into<PathBuf>,
    text: impl Into<Cow<'a, str>>,
) -> Result<Package<'a>> {
    let read =
        |path: &Path| fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    load_from(target, root.into(), text.into(), read)
}

/// What a name in `scope` means, or a member of the type `ty`.
fn named(scopes: &[Index<'_>], scope: &Index<'_>, ty: Option<&str>, name: &str) -> Option<Named> {
    let function = |def: &DefId| scopes.iter().any(|f| f.is_function(*def));
    if let Some(ty) = ty {
        let mut types = scopes
            .iter()
            .flat_map(|f| &f.methods)
            .filter(|m| m.name == ty);
        let constant = types.any(|m| m.names.get(name).is_some_and(|def| !function(def)));
        let built_in = lookup(ty, name).is_some_and(|entry| entry.arity == 0);
        return (!constant && !built_in).then_some(Named::Function);
    }
    if scope.names.get(name).is_some_and(function) {
        return Some(Named::Function);
    }
    scope.only_constructor(name).then_some(Named::Constructor)
}

/// Load a program whose other files come from `read`.
fn load_from<'a>(
    target: &str,
    root: PathBuf,
    text: Cow<'a, str>,
    read: impl Fn(&Path) -> std::result::Result<String, String>,
) -> Result<Package<'a>> {
    let mut package = Package {
        target: Library::of(target),
        paths: vec![],
        files: vec![],
        edges: vec![],
        imports: vec![],
        packages: vec![],
        uses: vec![],
        exports: vec![],
        library_imports: vec![],
        library: 0,
        sets: false,
        resources: false,
        trace: Trace::Nothing,
        tests: None,
        own: vec![],
    };
    package.paths.push(root);
    package.packages.push(0);
    package.add(text)?;
    while package.files.len() < package.paths.len() {
        let path = &package.paths[package.files.len()];
        let text = read(path)?;
        package.add(Cow::Owned(text))?;
    }
    let own = package.packages.iter().enumerate().filter(|p| *p.1 == 0);
    package.own = own.map(|p| p.0).collect();
    if !package.edges.is_empty() {
        package.sort()?;
    }
    Ok(package)
}

impl<'a> Package<'a> {
    pub(super) fn compile(&mut self, target: &dyn Target) -> Result<Box<dyn Emitter>> {
        // The main file is the last one.
        let size = self.files.last().map_or(0, |f| f.source.len());
        self.check(|| target.begin(size))
    }

    pub(super) fn debug_warnings(&self) -> impl Iterator<Item = Diagnostic> {
        use faun_diagnostics::{diagnostic::Message, warnings::Warning};
        self.paths.iter().zip(&self.files).flat_map(|(path, file)| {
            file.debug.iter().map(move |&span| {
                Message::from(Warning::LeftInDbg)
                    .at_source(&source(path, &file.source), span)
                    .into_warning()
            })
        })
    }

    /// The file of each expectation and the place of its `expect`, in the order in which
    /// they run.
    fn expectations(&self) -> impl Iterator<Item = (usize, u32)> {
        self.own.iter().flat_map(|&id| {
            let tokens = self.files[id].tokens.iter();
            let found = tokens.filter(|t| t.kind == Kind::KwExpect);
            found.map(move |t| (id, t.start))
        })
    }

    pub(super) fn has_expectations(&self) -> bool {
        self.expectations().next().is_some()
    }

    fn choose(&self, scopes: &mut [Index<'_>], tests: &Tests) {
        let all = self.expectations().enumerate();
        let chosen = all.filter(|(i, _)| match tests {
            Tests::All => true,
            Tests::Only(numbers) => numbers.contains(i),
        });
        let defs = chosen.filter_map(|(_, (id, start))| {
            let scope = &scopes[id];
            let token = scope.tokens.partition_point(|t| t.start < start);
            DefId::new(scope.base + scope.callback(token)?)
        });
        let defs = defs.collect();
        if let Some(entry) = scopes.last_mut() {
            entry.tests = Some(defs);
        }
    }

    /// Where an expectation starts, if there are that many.
    pub(super) fn expectation(&self, number: usize) -> Option<Location> {
        let (id, start) = self.expectations().nth(number)?;
        let source = source(&self.paths[id], &self.files[id].source);
        let clause = self
            .parsed(id)
            .1
            .into_iter()
            .find(|c| c.span.start == start)?;
        Some(Location::of(&source, clause.span))
    }

    /// The syntax of a file, and its expectations.
    fn parsed(&self, id: usize) -> (ast::Module, Vec<ast::Clause>) {
        let module = faun_syntax::parse(&self.files[id].source).unwrap_or_default();
        let mut clauses = vec![];
        for item in &module.items {
            match item {
                Item::Expect(c) => clauses.push(*c),
                Item::Data(d) => {
                    let methods = module.tree[d.methods].iter();
                    clauses.extend(methods.filter_map(|m| match m {
                        ast::MethodItem::Expect(c) => Some(*c),
                        _ => None,
                    }));
                }
                _ => {}
            }
        }
        (module, clauses)
    }

    /// Change these expectations, which are false, so that they show their parts.
    pub(super) fn explain(&self, numbers: &[usize]) -> Result<Explained> {
        let (mut failures, mut plan) = (vec![], Plan::default());
        let mut changed = FxHashMap::default();
        let scopes = self.index(None)?;
        let first = scopes.len() - self.files.len();
        let all: Vec<_> = self.expectations().collect();
        for of_file in numbers.chunk_by(|&a, &b| all[a].0 == all[b].0) {
            let id = all[of_file[0]].0;
            let (source, scope) = (&*self.files[id].source, &scopes[first + id]);
            let (module, clauses) = self.parsed(id);
            let examples = examples(&module.items, &module.tree, source);
            let file = self::source(&self.paths[id], source);
            let names = |ty: Option<&str>, name: &str| named(&scopes, scope, ty, name);
            let mut rewriter = Rewriter::new(source, &module.tree, names, &mut plan);
            for &number in of_file {
                let start = all[number].1;
                let Some(clause) = clauses.iter().find(|c| c.span.start == start) else {
                    continue;
                };
                rewriter.expectation(failures.len(), clause.results);
                let example = examples.iter().find(|e| e.expect == clause.span);
                failures.push(Failure::of(Expectation {
                    location: Location::of(&file, clause.span),
                    source: whole_expectation(source, clause.span).to_owned(),
                    start,
                    example_of: example.map(|e| e.text(source)),
                }));
            }
            changed.insert(self.paths[id].clone(), rewriter.finish());
        }
        let package = self.load_changed(&changed).map(|package| Package {
            trace: Trace::Parts,
            tests: Some(Tests::Only(numbers.to_vec())),
            ..package
        });
        Ok(Explained {
            failures,
            plan,
            package,
        })
    }

    /// Load the package again with other text for some of its files.
    fn load_changed(&self, changed: &FxHashMap<PathBuf, String>) -> Result<Package<'static>> {
        let text = |path: &Path| {
            let own = self.paths.iter().position(|p| p == path);
            let own = own.map(|id| self.files[id].source.to_string());
            let changed = changed.get(path).cloned();
            changed.or(own).ok_or_else(|| path.display().to_string())
        };
        let root = self.paths.last().ok_or("no files")?;
        load_from(self.target.name, root.clone(), text(root)?.into(), text)
    }

    /// Refuse a program that needs a part of the library for another target.
    fn supported(&self) -> Result<()> {
        let modules = self.target.modules.iter().enumerate();
        let mut used = modules.filter(|&(i, _)| self.library >> i & 1 != 0);
        used.find(|(_, m)| m.missing).map_or(Ok(()), |(_, m)| {
            let (part, target) = (m.name, self.target.name);
            Err(format!(
                "this program needs the library's `{part}`, which {target} doesn't have yet"
            )
            .into())
        })
    }

    /// Check the program and emit its functions.
    pub(super) fn check<E: Emitter>(&mut self, begin: impl Fn() -> E) -> Result<E> {
        let mut errors = None;
        let result = self.build(&begin, &mut errors);
        if result.is_err() {
            // Few programs show the fields of an error that they never read. Look for
            // these after an error instead of in every program.
            let library = self.fields();
            if self.sets || self.library != library {
                errors.get_or_insert_default();
                self.library = library;
                return self.build(&begin, &mut errors);
            }
        }
        result
    }

    /// The library with the modules of the fields of `Host` that a file names. Few
    /// programs have any, so only an error leads here.
    #[cold]
    fn fields(&self) -> u64 {
        let mut library = self.library;
        for file in &self.files {
            for pair in file.tokens.windows(2) {
                if pair[0].kind == Kind::Dot
                    && matches!(pair[1].kind, Kind::Ident | Kind::EffectIdent)
                {
                    let name = pair[1].text(&file.source);
                    let field = HOST_FIELDS.iter().find(|f| f.0 == name);
                    library |= field.map_or(0, |f| self.target.modules[f.1].needs);
                }
            }
        }
        library
    }

    /// An inferred Result can include the tags of a set that no written
    /// Result names. Give the two the same layout when indexing again.
    #[cold]
    fn error_names(files: &[Index<'_>]) -> FxHashSet<String> {
        files
            .iter()
            .flat_map(|file| file.error_sets.iter().flatten())
            .map(|t| crate::index::written_name(t.0).to_owned())
            .collect()
    }

    fn build<E: Emitter>(
        &self,
        begin: &impl Fn() -> E,
        errors: &mut Option<FxHashSet<String>>,
    ) -> Result<E> {
        let mut signatures = Signatures::default();
        self.supported()?;
        // As in the front end, leave the memory to the end of the process.
        let mut files = std::mem::ManuallyDrop::new(self.index(errors.as_ref())?);
        let first = files.len() - self.files.len();
        let own = &mut files[first..];
        if self.resources || own.iter().any(|f| f.lacks_signature() || f.needs_caller()) {
            let mode = if self.resources {
                infer::Mode::Files
            } else {
                infer::Mode::Needed
            };
            signatures = self.infer(own, |files| infer::signatures(files, mode))?;
            sign(&mut files, first, &signatures);
        }
        let mut emitter = begin();
        let (result, retry) = check(&files, &mut emitter);
        if result.is_err() && self.sets && errors.is_none() {
            *errors = Some(Self::error_names(&files[first..]));
        }
        let missing = result.is_err() && self.fields() != self.library;
        if missing || !self.mixed(&files[first..], &retry)? && !retry.errors {
            self.check_unused(&files[first..], &result?, &signatures)?;
            return Ok(emitter);
        }
        // Two calls share a number whose type only one of them decides.
        let own = &mut files[first..];
        own[0].error_values |= retry.errors;
        let all = self.infer(own, |files| infer::signatures(files, infer::Mode::All))?;
        sign(&mut files, first, &all);
        let mut emitter = begin();
        let (retried, retry) = check(&files, &mut emitter);
        if retried.is_ok() && self.mixed(&files[first..], &retry)? {
            return Err("two calls of a function need numbers of different types".into());
        }
        // The first error is about the program as it was written.
        if retried.is_err() {
            result?;
        }
        self.check_unused(&files[first..], &retried?, &all)?;
        Ok(emitter)
    }

    /// Whether some number has the wrong type: calls share it, or its record isn't the
    /// declared one that the front end took from the names of the fields.
    fn mixed(&self, files: &[Index<'_>], retry: &Retry) -> Result<bool> {
        if retry.mixed || retry.guesses.is_empty() {
            return Ok(retry.mixed);
        }
        self.infer(files, |files| Ok(infer::differs(files, &retry.guesses)))
    }

    /// Check the definitions that have no signature and that nothing uses. `heads`
    /// tells which ones the code generator read.
    fn check_unused(
        &self,
        files: &[Index<'_>],
        heads: &[u32],
        inferred: &Signatures,
    ) -> Result<()> {
        let unseen = |file: &Index<'_>, i: usize| {
            file.functions()[i].signature == 0 && heads[file.base + i] == 0
        };
        let mut pending = false;
        for file in files {
            for i in 0..file.functions().len() {
                if unseen(file, i) {
                    match inferred.checked.get(&(file.base + i)) {
                        Some(Some(e)) => return Err(self.inference_error(e.clone())),
                        Some(None) => (),
                        None => pending = true,
                    }
                }
            }
        }
        if pending {
            self.infer(files, |files| {
                infer::check(files, |file, i| {
                    unseen(file, i) && !inferred.checked.contains_key(&(file.base + i))
                })
            })?;
        }
        Ok(())
    }

    /// Give the files to a function of the inference pass.
    fn infer<T: Default>(
        &self,
        files: &[Index<'_>],
        run: impl for<'f> Fn(&'f [infer::File<'f>]) -> std::result::Result<T, infer::Error>,
    ) -> Result<T> {
        let sources = files.iter().enumerate().map(|(id, index)| {
            let imports = self.imports.iter().filter(|i| i.0 == id);
            let library = self.library_imports.iter().filter(|i| i.0 == id);
            let library = library.map(|i| (i.1.map_or("", |m| self.target.modules[m].name), i.2));
            infer::File::new(
                index,
                imports.map(|i| (i.1, i.3)).collect(),
                library.collect(),
            )
        });
        let sources: Option<Vec<_>> = sources.collect();
        let sources = sources.as_deref();
        let found = sources.map_or_else(|| Ok(T::default()), run);
        found.map_err(|error| self.inference_error(error))
    }

    fn inference_error(&self, (file, at, message): infer::Error) -> Diagnostic {
        // A syntax error can cause others.
        for (file, path) in self.files.iter().zip(&self.paths) {
            if let Err(errors) = faun_syntax::parse(&file.source) {
                return diagnostic(path, &file.source, errors);
            }
        }
        let source = source(&self.paths[file], &self.files[file].source);
        Diagnostic::new(message).at(&source, at)
    }

    /// Put each file after those that it imports, which leaves the main file last.
    fn sort(&mut self) -> Result<()> {
        let mut order = Vec::new();
        self.visit(0, &mut vec![false; self.files.len()], &mut order)?;
        let mut place = vec![0; order.len()];
        for (at, &id) in order.iter().enumerate() {
            place[id] = at;
        }
        for id in &mut self.own {
            *id = place[*id];
        }
        let files = self.files.drain(..).zip(self.paths.drain(..));
        let mut files: Vec<_> = place.iter().zip(files).collect();
        files.sort_unstable_by_key(|f| f.0);
        (self.files, self.paths) = files.into_iter().map(|f| f.1).unzip();
        for import in &mut self.imports {
            (import.0, import.1) = (place[import.0], place[import.1]);
        }
        for export in &mut self.exports {
            export.0 = place[export.0];
        }
        for import in &mut self.library_imports {
            import.0 = place[import.0];
        }
        Ok(())
    }

    fn visit(&self, id: usize, started: &mut [bool], order: &mut Vec<usize>) -> Result<()> {
        started[id] = true;
        for &(_, from, name) in self.edges.iter().filter(|i| i.0 == id) {
            if !started[from] {
                self.visit(from, started, order)?;
            } else if !order.contains(&from) {
                let file = source(&self.paths[id], &self.files[id].source);
                return Err(Diagnostic::new("these imports form a cycle").at(&file, name.0));
            }
        }
        order.push(id);
        Ok(())
    }

    fn add(&mut self, source: Cow<'a, str>) -> Result<()> {
        let id = self.files.len();
        let mut tokens = lex::lex(&source).map_err(|e| e.to_string())?;
        let mut body = 0;
        let mut parsed = None;
        let mut debug = Vec::new();
        if let Some(last) = self.scan(&source, &tokens, &mut debug) {
            if let Some((header, end)) = faun_syntax::module_header(&source, &tokens)
                && end > last
            {
                self.link_names(id, &source, &header)?;
                body = end;
            } else {
                // Directives interleaved with definitions need the full grammar.
                let (module, original) = faun_syntax::parse_tokens(&source, tokens)
                    .map_err(|errors| diagnostic(&self.paths[id], &source, errors))?;
                self.link_names(id, &source, &module)?;
                tokens = original;
                parsed = Some(Box::new(module));
            }
        }
        self.files.push(File {
            source,
            tokens,
            body,
            parsed,
            debug,
        });
        Ok(())
    }

    /// Note the library's types. Return the last package, import or export directive.
    fn scan(
        &mut self,
        source: &str,
        tokens: &[Token],
        debug: &mut Vec<ast::Span>,
    ) -> Option<usize> {
        let mut last = None;
        for (i, t) in tokens.iter().enumerate() {
            match t.kind {
                Kind::KwImport | Kind::KwExport | Kind::KwPackage => last = Some(i),
                Kind::TypeIdent => {
                    self.resources |= t.text(source) == "Files" || infer::resource(t.text(source));
                    self.library |= module(t.text(source));
                    self.sets |=
                        tokens[i + 1].kind == Kind::Eq && tokens[i + 2].kind == Kind::LBracket;
                }
                Kind::Ident
                    if i > 0 && tokens[i - 1].kind == Kind::Dot && t.text(source) == "compare" =>
                {
                    self.library |= module("Order");
                }
                // A call such as `.map(f)` is no field of `Host`.
                Kind::Ident
                    if i > 0
                        && tokens[i - 1].kind == Kind::Dot
                        && tokens[i + 1].kind != Kind::CallParen =>
                {
                    self.add_field(t.text(source));
                }
                Kind::Ident
                    if i > 0
                        && tokens[i - 1].kind != Kind::Dot
                        && tokens[i + 1].kind == Kind::CallParen
                        && t.text(source) == "dbg" =>
                {
                    debug.push(t.span());
                }
                Kind::EffectIdent => self.add_field(t.text(source)),
                _ => {}
            }
        }
        last
    }

    /// Note the library's module for a field of `Host`, such as `files`. Few programs
    /// need more for `stdin`, `stdout` and `stderr` than the checker knows.
    fn add_field(&mut self, name: &str) {
        self.resources |= name == "files";
        let field = HOST_FIELDS.iter().find(|f| f.0 == name);
        let field = field.filter(|f| !["stdin", "stdout", "stderr"].contains(&f.0));
        let module = field.map(|f| &self.target.modules[f.1]);
        self.library |= module.filter(|m| !m.missing).map_or(0, |m| m.needs);
    }

    fn header(
        &mut self,
        id: usize,
        text: &str,
        tree: &ast::Tree,
        header: ast::HeaderDecl,
    ) -> Result<()> {
        use ast::HeaderValue::{Packages, Text};
        let error =
            |span, message| Diagnostic::new(message).at(&source(&self.paths[id], text), span);
        let fields = &tree[header.fields];
        for (i, field) in fields.iter().enumerate() {
            let name = field.name.text(text);
            if fields[..i].iter().any(|f| f.name.text(text) == name) {
                return Err(error(field.span, "duplicate package field"));
            }
            let deps = match (name, field.value) {
                ("faun", Text(spans)) => {
                    let version = decoded(text, &tree[spans]).unwrap_or_default();
                    language_version(&version).map_err(|m| error(field.span, m))?;
                    continue;
                }
                ("uses", Packages(deps)) => deps,
                ("uses", Text(_)) => return Err(error(field.span, "each dependency needs a name")),
                _ => return Err(error(field.span, "invalid package field")),
            };
            for dep in &tree[deps] {
                let name = dep.name.text(text);
                if name == "faun" || self.uses.iter().any(|u| u.0 == id && u.1 == name) {
                    return Err(error(dep.span, "dependency name already in use"));
                }
                let path = decoded(text, &tree[dep.path])
                    .ok_or_else(|| error(dep.span, "invalid dependency path"))?;
                crate::index::dependency(&path).map_err(|message| error(dep.span, message))?;
                let path = if path.contains("://") {
                    None
                } else {
                    Some(
                        module_file(self.paths[id].with_file_name(path))?
                            .ok_or_else(|| error(dep.span, "missing dependency"))?,
                    )
                };
                self.uses.push((id, name.to_owned(), path));
            }
        }
        Ok(())
    }

    fn link_names(&mut self, id: usize, text: &str, ast: &ast::Module) -> Result<()> {
        let mut header = false;
        let mut imported = FxHashSet::default();
        let mut exported = FxHashSet::default();
        for item in &ast.items {
            let error =
                |span, message| Diagnostic::new(message).at(&source(&self.paths[id], text), span);
            match item {
                Item::Header(h) => {
                    if header || self.packages[id] != id {
                        return Err(error(
                            h.span,
                            "only one header at the package root is allowed".to_owned(),
                        ));
                    }
                    self.header(id, text, &ast.tree, *h)?;
                    header = true;
                }
                Item::Exports(list) => {
                    for &e in &ast.tree[list.exports] {
                        let name = e.name.text(text);
                        if !exported.insert(name) {
                            return Err(error(e.name.0, format!("duplicate export {name}")));
                        }
                        self.exports.push((id, e));
                    }
                }
                Item::Import(import) => self.import(id, text, &ast.tree, *import, &mut imported)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn import<'s>(
        &mut self,
        id: usize,
        text: &'s str,
        tree: &ast::Tree,
        import: ast::ImportDecl,
        imported: &mut FxHashSet<&'s str>,
    ) -> Result<()> {
        let path = &tree[import.path];
        let library = path[0].text(text) == "faun";
        let names = match import.imported {
            Imported::Names(names) if !library || !tree[names].is_empty() => &tree[names],
            _ => return Err("expected an explicit list of imported names".into()),
        };
        for e in names {
            let [name, local] = [e.exported, e.local].map(|n| n.text(text));
            if local == "dbg"
                || local.ends_with('!') != name.ends_with('!')
                || (!library || name != local) && PRELUDE.contains(&local)
                || !imported.insert(local)
            {
                return Err(Diagnostic::new(format!("invalid import {local}"))
                    .at(&source(&self.paths[id], text), e.local.0));
            }
        }
        if library {
            return self.link_library(id, text, &path[1..], names);
        }
        let name = path[0];
        let from = self.sibling(id, path, text)?;
        self.edges.push((id, from, name));
        self.imports
            .extend(names.iter().map(|&e| (id, from, name, e)));
        Ok(())
    }

    fn sibling(&mut self, id: usize, parts: &[Name], text: &str) -> Result<usize> {
        let package = self.packages[id];
        let name = parts[0].text(text);
        let other = self.uses.iter().find(|u| u.0 == package && u.1 == name);
        let mut base = self.paths[package].with_file_name(name);
        base.extend(parts[1..].iter().map(|n| n.text(text)));
        let local = module_file(base)?;
        let path = if let Some((_, _, dep)) = other {
            let dep = dep.as_ref().ok_or("missing dependency")?;
            if parts.len() != 1 {
                return Err("expected a package import".into());
            }
            if let Some(p) = local
                && p != self.paths[id]
                && !same_file(&p, dep)
            {
                return Err(format!("ambiguous module {name}").into());
            }
            dep.clone()
        } else {
            local.ok_or_else(|| format!("missing module {name}"))?
        };
        let package = other.is_none().then_some(package);
        let paths = &mut self.paths;
        Ok(paths
            .iter()
            .position(|p| same_file(p, &path))
            .unwrap_or_else(|| {
                let from = paths.len();
                paths.push(path);
                self.packages.push(package.unwrap_or(from));
                from
            }))
    }

    fn link_library(
        &mut self,
        id: usize,
        source: &str,
        path: &[Name],
        names: &[Exposure],
    ) -> Result<()> {
        let path = match path {
            [] => "",
            [name] => name.text(source),
            _ => return Err("unknown library module".into()),
        };
        for &item in names {
            let name = item.exported.text(source);
            let exported = EXPORTS.iter().find(|e| (e.0, e.1) == (path, name));
            let Some(&(_, _, module)) = exported else {
                let message = format!("can't import {name} from the library");
                let file = self::source(&self.paths[id], source);
                return Err(Diagnostic::new(message).at(&file, item.exported.0));
            };
            if let Some(module) = module {
                self.library |= self.target.modules[module].needs;
            }
            self.library_imports.push((id, module, item));
        }
        Ok(())
    }

    /// The library types and constructors that a file can use.
    fn prelude<'s, 'p>(
        &'s self,
        id: usize,
        scopes: &[Index<'s>],
        shared: &'p Prelude<'s>,
    ) -> Result<Cow<'p, Prelude<'s>>> {
        let mut prelude = Cow::Borrowed(shared);
        for &(_, module, item) in self.library_imports.iter().filter(|i| i.0 == id) {
            let source: &str = &self.files[id].source;
            let [name, local] = [item.exported, item.local].map(|n| n.text(source));
            if !name.starts_with(char::is_uppercase) {
                continue;
            }
            let sets = module.map_or(&[][..], |m| self.target.modules[m].sets);
            let open = item.constructors || sets.contains(&name);
            prelude
                .to_mut()
                .import(self.packed(scopes, module), name, local, open);
            if name != local && !prelude.has(local) {
                return Err(format!("can't rename {name}").into());
            }
        }
        for &(_, from, module, item) in self.imports.iter().filter(|i| i.0 == id) {
            let source: &str = &self.files[id].source;
            if !item.exported.text(source).starts_with(char::is_uppercase) {
                continue;
            }
            self.import_type(prelude.to_mut(), source, from, item, scopes)
                .ok_or_else(|| {
                    let [module, name] = [module, item.exported].map(|n| n.text(source));
                    let theirs: &str = &self.files[from].source;
                    let mut exports = self.exports.iter().filter(|e| e.0 == from);
                    let exported = exports.any(|e| e.1.name.text(theirs) == name);
                    let problem = if !exported {
                        "does not export"
                    } else if item.constructors {
                        "does not export the constructors of"
                    } else {
                        "has an unsupported type"
                    };
                    Diagnostic::new(format!("{module} {problem} {name}"))
                        .at(&self::source(&self.paths[id], source), item.exported.0)
                })?;
        }
        Ok(prelude)
    }

    /// Import a type, a constructor or both. `None` if the file exports neither.
    fn import_type<'s>(
        &'s self,
        prelude: &mut Prelude<'s>,
        source: &'s str,
        from: usize,
        item: Exposure,
        scopes: &[Index<'s>],
    ) -> Option<()> {
        let [name, local] = [item.exported, item.local].map(|n| n.text(source));
        let first = scopes.iter().take_while(|s| s.library).count();
        let scope = &scopes[first + from];
        let mut found = None;
        for &(_, export) in self.exports.iter().filter(|e| e.0 == from) {
            let public = export.name.text(scope.source);
            let own = public == name;
            if own {
                found = prelude.share(scope, name, local);
                let sealed = scope.scalar(name).filter(|_| !export.constructors);
                prelude.sealed.extend(sealed);
            }
            let Some(ty) = scope.scalar(public).filter(|_| export.constructors) else {
                (!own || !item.constructors).then_some(())?;
                continue;
            };
            let all = scopes.iter().flat_map(|s| &s.constructors);
            for c in all.filter(|c| c.ty == ty) {
                if c.name == name && (!item.constructors || own) {
                    prelude.constructors.push((local, ty, c.name));
                    found = Some(());
                } else if own && item.constructors {
                    prelude.constructors.push((c.name, ty, c.name));
                }
            }
        }
        found
    }

    /// The index of a library module, or of the built-in types.
    fn packed<'s, 'f>(&self, scopes: &'f [Index<'s>], module: Option<usize>) -> &'f Index<'s> {
        // Count the modules that precede this one. The built-in types come first.
        let before = |m: usize| (self.library & ((1 << m) - 1)).count_ones();
        &scopes[module.map_or(0, |m| 1 + crate::wide(before(m)))]
    }

    /// The library definitions that the files can reach.
    fn reach(&self) -> Reach {
        let mut reach = Reach::new(self.target, self.library);
        for file in &self.files {
            reach.names(&file.source, &file.tokens);
        }
        for &(id, module, item) in &self.library_imports {
            reach.import(module, item.exported.text(&self.files[id].source));
        }
        reach
    }

    /// Index the library modules, after the built-in types. Return what later
    /// files can use, and the first definition and type of the next file.
    fn library(&self) -> Result<(Vec<Index<'_>>, Prelude<'_>, (usize, Ty))> {
        let count = crate::wide(self.library.count_ones());
        let mut scopes = Vec::with_capacity(1 + count + self.files.len());
        scopes.push(Index::builtin());
        let mut next = (scopes[0].defs.len(), RECORD);
        let mut prelude = Prelude::after(&scopes[0]);
        let reach = (self.library != 0).then(|| self.reach());
        let mut remaining = self.library;
        while remaining != 0 {
            let module = &self.target.modules[crate::wide(remaining.trailing_zeros())];
            remaining &= remaining - 1;
            let mut used = Cow::Borrowed(&prelude);
            for &(from, name, local, open) in module.imports {
                if name.starts_with(char::is_uppercase) {
                    let open = open || self.target.modules[from].sets.contains(&name);
                    let from = self.packed(&scopes, Some(from));
                    used.to_mut().import(from, name, local, open);
                }
            }
            let mut scope = Index::module(module, reach.as_ref(), next, &used)?;
            let sets = module.sets.iter().filter_map(|name| scope.scalar(name));
            scope.sets = sets.collect();
            drop(used);
            scope.share_errors(&mut prelude.tags);
            for &(from, name, local, _) in module.imports {
                let imported = self.packed(&scopes, Some(from));
                if let Some(&def) = imported.names.get(name) {
                    scope.names.insert(local, def);
                }
            }
            if module.global {
                scope.publish(module, &mut prelude);
            }
            if module.host {
                prelude.records.extend(scope.shared_records());
            }
            next = scope.end();
            scopes.push(scope);
        }
        Ok((scopes, prelude, next))
    }

    /// Index the library and the files.
    pub(super) fn index(&self, inferred: Option<&FxHashSet<String>>) -> Result<Vec<Index<'_>>> {
        let shares = self.files.len() > 1;
        let (mut scopes, mut prelude, mut next) = self.library()?;
        let first = scopes.len();
        if self.sets {
            for file in &self.files {
                prelude.note_sets(&file.source, &file.tokens, inferred);
            }
        }
        for (id, (file, path)) in self.files.iter().zip(&self.paths).enumerate() {
            let used = self.prelude(id, &scopes, &prelude)?;
            let tokens = &file.tokens[file.body..];
            let parsed = file.parsed.as_deref();
            let mut scope = index(path, &file.source, tokens, parsed, next, &used)?;
            drop(used);
            scope.trace = self.trace;
            for at in &file.debug {
                scope.debug_call(at.start);
            }
            scope.share_errors(&mut prelude.tags);
            next = scope.end();
            if shares {
                prelude.records.extend(scope.shared_records());
            }
            scopes.push(scope);
        }

        prelude.tags.add_written(&scopes);
        scopes[0].declare_errors(prelude.tags);
        self.link_functions(&mut scopes, first)?;
        self.link(&mut scopes[first..])?;
        if let Some(tests) = &self.tests {
            self.choose(&mut scopes[first..], tests);
        }
        Ok(scopes)
    }

    fn link_functions(&self, scopes: &mut [Index<'_>], first: usize) -> Result<()> {
        for &(id, module, item) in &self.library_imports {
            let scope = &scopes[first + id];
            let [name, local] = [item.exported, item.local].map(|n| n.text(scope.source));
            let function = self.packed(scopes, module).names.get(name).copied();
            let taken = scope.declares(local) || scope.names.contains_key(local);
            if taken {
                return Err(scope.at(item.local.0, format!("invalid import {local}")));
            }
            if let Some(def) = function {
                scopes[first + id].names.insert(local, def);
            }
        }
        Ok(())
    }

    fn link(&self, scopes: &mut [Index<'_>]) -> Result<()> {
        let mut public = FxHashMap::default();
        // A file can export what it imports from one before it.
        for at in 0..scopes.len() {
            for &(id, from, origin, item) in self.imports.iter().filter(|i| i.0 == at) {
                let scope = &mut scopes[id];
                let local = item.local.text(scope.source);
                let name = item.exported.text(scope.source);
                if name.starts_with(char::is_uppercase) {
                    if scope.declares_type(local)
                        && !scope.prelude.types.iter().all(|t| t.0 != local)
                    {
                        return Err(scope.at(item.local.0, format!("invalid import {local}")));
                    }
                    continue;
                }
                let def = *public.get(&(from, name)).ok_or_else(|| {
                    let module = origin.text(scope.source);
                    scope.at(item.exported.0, format!("{module} does not export {name}"))
                })?;
                if item.constructors || scope.names.insert(local, def).is_some() {
                    return Err(scope.at(item.local.0, format!("invalid import {local}")));
                }
            }
            for &(id, export) in self.exports.iter().filter(|e| e.0 == at) {
                let scope = &scopes[id];
                let name = export.name.text(scope.source);
                let unknown = || scope.at(export.name.0, format!("unknown export {name}"));
                if name.starts_with(char::is_uppercase) {
                    scope.export_type(export)?;
                    continue;
                }
                let def = scope.names.get(name).copied().ok_or_else(unknown)?;
                if export.constructors || public.insert((id, name), def).is_some() {
                    return Err(scope.at(export.name.0, format!("invalid export {name}")));
                }
            }
        }
        Ok(())
    }
}

/// Add the signatures that inference found.
fn sign<'a>(files: &mut [Index<'a>], first: usize, signatures: &'a Signatures) {
    let (library, files) = files.split_at_mut(first);
    for file in &mut *files {
        file.error_bits.take();
    }
    for &(id, at, ty) in &signatures.numbers {
        files[id].numbers.insert(at, ty);
    }
    for &(id, def) in &signatures.varied {
        files[id].varied.insert(def);
    }
    for &(id, from, ref name, ref local) in &signatures.types {
        // A file follows those that it can have types from.
        let (before, rest) = files.split_at_mut(id);
        rest[0].adopt(&before[from], name, local);
    }
    if !signatures.all.is_empty() || !signatures.empties.is_empty() {
        sign_definitions(library, files, signatures);
    }
}

fn sign_definitions<'a>(
    library: &mut [Index<'a>],
    files: &mut [Index<'a>],
    signatures: &'a Signatures,
) {
    // The same fields are the same type in every file, and in the library.
    let mut records = files[0].prelude.records.clone();
    if files.len() > 1 {
        records.extend(files.iter().flat_map(Index::shared_records));
    }
    let mut tags = std::mem::take(&mut library[0].prelude.tags);
    let all = library.iter().chain(&*files);
    all.for_each(|file| file.share_sets(&mut tags));
    for (id, def, scheme) in &signatures.all {
        with_records(files, *id, &mut records, |file, limit| {
            file.prelude.tags = std::mem::take(&mut tags);
            file.sign_inferred(*def, scheme, limit);
            tags = std::mem::take(&mut file.prelude.tags);
            file.share_errors(&mut tags);
        });
    }
    for (id, at, shape) in &signatures.empties {
        with_records(files, *id, &mut records, |file, limit| {
            file.prelude.tags = std::mem::take(&mut tags);
            file.sign_empty(*at, shape, limit);
            tags = std::mem::take(&mut file.prelude.tags);
            file.share_errors(&mut tags);
        });
    }
    tags.add_written(library.iter().chain(&*files));
    library[0].declare_errors(tags);
}

/// Add types to a file that knows the records of the others. Also pass on where the
/// records of the next file start.
fn with_records<'a>(
    files: &mut [Index<'a>],
    id: usize,
    records: &mut SharedRecords<'a>,
    sign: impl FnOnce(&mut Index<'a>, Ty),
) {
    let shares = files.len() > 1;
    let limit = files.get(id + 1).map_or(ERRORS, |f| f.record_base);
    let file = &mut files[id];
    std::mem::swap(&mut file.prelude.records, records);
    sign(file, limit);
    std::mem::swap(&mut file.prelude.records, records);
    if shares {
        records.extend(file.shared_records());
    }
}

/// The file that declares `main!`. It follows all the others.
pub(super) const fn entry<'f, 'a>(files: &'f [Index<'a>]) -> &'f Index<'a> {
    files.last().expect("a main file")
}

/// Emit every function that the program reaches, and check the syntax of the rest.
/// Also return why to do so again.
fn check(files: &[Index<'_>], emitter: &mut dyn Emitter) -> (Result<Vec<u32>>, Retry) {
    let (result, retry) = front::check(files, emitter);
    (validate(files, result), retry)
}

// Check any syntax the checker did not reach, including after a type error.
fn validate(files: &[Index<'_>], result: Result<Vec<u32>>) -> Result<Vec<u32>> {
    for file in files.iter().filter(|f| f.unchecked != 0) {
        let count = file.unchecked;
        if let Ok(heads) = &result {
            let heads = &heads[file.base..file.base + count];
            let Some(first) = heads.iter().position(|&h| h == 0) else {
                continue;
            };
            // Skip everything between unvisited bodies, including signatures.
            let missing = (first..count).filter(|&i| heads[i] == 0).map(|i| {
                let d = file.defs[i];
                d.start()..d.end()
            });
            let mut start = 0;
            let end = file.tokens.len() - 1;
            let skip = missing.chain(std::iter::once(end..end)).filter_map(|body| {
                let range = start..body.start;
                start = body.end;
                (!range.is_empty()).then_some(range)
            });
            let mut checked = Ok(());
            let calls = file.source.contains('.');
            if faun_syntax::try_batches(file.source, &file.tokens, skip, |m| {
                if calls && checked.is_ok() {
                    checked = m.items.iter().try_for_each(|item| match item {
                        Item::Clause(c) => file.check_clause(&m.tree, c),
                        _ => Ok(()),
                    });
                }
            }) {
                checked?;
                continue;
            }
        }
        faun_syntax::parse_batches(file.source, &file.tokens, |_| {})
            .map_err(|errors| file.syntax(errors))?;
    }
    result
}

#[test]
fn add_record_shapes_and_library_types_in_one_run() {
    let source = "main!(h) -> (
        a = {x: 1, y: 2}
        b = {y: True, x: a.x}
        c = {point: b}
        h.exit!(if c.point.y then a.y else b.x)
    )";
    let trig = include_str!("../tests/programs/numbers/trigonometry.fn");
    for text in [source, trig] {
        let package = load("x86_64-linux", "test.fn", text).unwrap();
        let files = package.index(None).unwrap();
        check(&files, &mut crate::verify::Program::default())
            .0
            .unwrap();
    }
}

#[test]
fn keep_error_fields_when_a_pattern_reads_them() {
    let source = "Problem = [Late(Nat), Early]
        read : Nat -> Result(Nat, Problem)
        read(n) -> if n == 0 then Error(Late(n)) else Ok(n)
        main!(h) -> h.exit!(U8.wrap(read(1).ok_or(0)))";
    let reading = source.replace(
        "read(1).ok_or(0)",
        "if read(1) is Error(Late(n)) then n else 0",
    );
    for (text, fields) in [(source, false), (reading.as_str(), true)] {
        let package = load("x86_64-linux", "test.fn", text).unwrap();
        let files = package.index(None).unwrap();
        assert_eq!(entry(&files).union, fields);
        check(&files, &mut crate::verify::Program::default())
            .0
            .unwrap();
    }
}

#[test]
fn validate_unused_syntax_before_emitting() {
    let source = "Row = {value: Nat} first([]) -> 0 first([x, *]) -> x main!(h) -> h.exit!(1)";
    assert_eq!(build(source).unwrap().functions.len(), 1);
    assert!(build(&source.replace("[x, *]", "[x,")).is_err());
    assert!(build(&format!("{source} import missing")).is_err());
}

#[test]
fn list_pattern_fallback_keeps_the_lexers_tokens() {
    let source = "first([]) -> 0 first([x, *]) -> x main!(h) -> h.exit!(1)";
    let package = load("x86_64-linux", "test.fn", source).unwrap();
    assert!(package.files[0].parsed.is_none());
    let original = package.files[0].tokens.as_ptr();
    let files = package.index(None).unwrap();
    assert_eq!(entry(&files).tokens.as_ptr(), original);
    assert_eq!(entry(&files).defs.len(), 2);
}

#[test]
fn validate_skipped_clauses_and_prioritize_syntax_errors() {
    let duplicate = "f(x) if True then x else 0 f(y) -> y main!(h) -> h.exit!(1)";
    assert!(build(duplicate).unwrap_err().message.contains("duplicate"));
    let invalid = "f(x) -> (x + ) main!(h) -> h.exit!(U8.wrap(missing(1)))";
    let expected = syntax(Path::new("test.fn"), invalid).err().unwrap();
    assert_eq!(build(invalid).unwrap_err(), expected);
}

#[cfg(test)]
fn build(source: &str) -> Result<crate::verify::Program> {
    crate::verify::build("test.fn", source)
}

#[test]
fn validate_reached_bodies() {
    let pattern = "Tree : [Empty, Node(Tree, Tree)] f(True) -> 1 f(False) -> 0 main!(h) -> h.exit!(U8.wrap(f(True)))";
    build(pattern).unwrap();
    let chain = format!("List.range(1){}.size()", ".reverse()".repeat(1000));
    for body in [
        "List.range(x).map(|x| x + 1).sum()",
        "List.range(x).fold(0, |a, a| a)",
        "List.range(x).map(|y| (x = x + 1 x + y)).sum()",
        "x << 1 + 2",
        "x ^ 2 & 1",
        "if True return 1 2",
        "if 1e10001 < 0.1 then 1 else 0",
        "x # \u{202e}",
        &chain,
    ] {
        let source = format!("f(x) -> {body}\nmain!(h) -> h.exit!(U8.wrap(f(1)))");
        assert!(build(&source).is_err());
    }
}

#[test]
fn mixed_files_defer_bodies_independently_of_their_signatures() {
    let source = "export {a}
                  Row = {value: Nat}
                  Rows = List(Row)
                  size : Nat size = 3
                  read : Row -> Nat
                  read(row) -> row.value
                  a(x) -> x + 1
                  b(x) -> (y = a(x) y * 2)
                  c : (Int, Int) -> Int
                  c(x, y) -> x + y
                  keep([], _) -> []
                  keep([x, *xs], f) if f(x) then [x, *keep(xs, f)] else keep(xs, f)
                  unused(x) -> 7 - x
                  main!(h) -> h.exit!(U8.wrap(c(b(1), 2)))";
    let package = load("x86_64-linux", "test.fn", source).unwrap();
    let files = package.index(None).unwrap();
    let file = &entry(&files);
    let deferred = file.unchecked;
    assert_eq!(deferred, 7);
    let signature = |name: &str| {
        file.signature(file.defs[file.names[name].index() - file.base])
            .unwrap()
    };
    assert_eq!(signature("read").args.len(), 1);
    assert_eq!(signature("c").args.len(), 2);
    assert!(file.names["b"].index() - file.base < deferred);
    build(source).unwrap();
    for bad in [
        source.replace("value: Nat", "value:"),
        source.replace("size = 3", "size = 3 +"),
        source.replace("row.value", "row."),
        source.replace("7 - x", "(x + )"),
        source.replace("7 - x", "missing(x)"),
        source.replace("keep(xs, f)", "keep(xs, +)"),
        source.replace("y * 2", "y *"),
        source.replace("(Int, Int)", "(Int, Int, Int)"),
        source.replace("b(x)", "b(x) -> x b(x)"),
    ] {
        assert!(build(&bad).is_err());
    }
}

#[test]
fn reject_bad_literals_in_deferred_bodies() {
    for bad in [
        r#""\q""#,
        r#""a${1}\q""#,
        r"'\q'",
        "1e10001",
        "1 # \u{202e}",
    ] {
        let source = format!("unused(x) -> {bad}\nmain!(h) -> h.exit!(1)");
        let expected = syntax(Path::new("test.fn"), &source).unwrap_err();
        assert_eq!(build(&source).unwrap_err(), expected);
    }
}

#[test]
fn interleaved_directives_still_use_the_full_grammar() {
    let source = "f(x) -> x export {f} main!(h) -> h.exit!(1)";
    let package = load("x86_64-linux", "test.fn", source).unwrap();
    assert!(package.files[0].parsed.is_some());
    build(source).unwrap();
    assert!(build("export {f f(x) -> x main!(h) -> h.exit!(1)").is_err());
}

#[test]
fn defer_lambda_arguments_and_check_ignored_bodies() {
    let source = "apply(f, x) -> f(x)
                  ignore(_, x) -> x
                  run(n) -> apply(|x| List.range(x).fold(0, |a, y| a + y), n)
                  main!(h) -> h.exit!(U8.wrap(ignore(|z| run(z), run(3))))";
    let package = load("x86_64-linux", "test.fn", source).unwrap();
    let files = package.index(None).unwrap();
    assert_eq!(entry(&files).unchecked, 4);
    assert_eq!(entry(&files).defs.len(), 7);
    build(source).unwrap();
    for good in ["z", "z(1)", "(x = z x)", "apply(|x| z, 3)"] {
        build(&source.replace("run(z)", good)).unwrap();
    }
    for bad in [
        "z + ",
        "missing(z)",
        "missing",
        "h.exit!(1)",
        "apply(|x| missing(x), z)",
    ] {
        assert!(build(&source.replace("run(z)", bad)).is_err());
    }
    assert!(build(&format!("{source} # \u{202e}")).is_err());
    let unused = "test : Nat -> Nat test(x) -> ignore(|z| z + 1, x)";
    build(&format!("{unused} {source}")).unwrap();
    let invalid = unused.replace("z + 1", "z +");
    assert!(build(&format!("{invalid} {source}")).is_err());
}

#[test]
fn reject_an_import_without_names() {
    assert!(build("import ops {} main!(h) -> h.exit!(1)").is_err());
}

#[test]
fn a_generic_receiver_has_one_result_slot_per_method() {
    use crate::index::Type;
    let source = include_str!("../tests/programs/inference/method_receivers.fn");
    let package = load("x86_64-linux", "test.fn", source).unwrap();

    let mut files = package.index(None).unwrap();
    let first = files.len() - 1;
    let schemes = package
        .infer(&files[first..], |files| {
            infer::signatures(files, infer::Mode::Needed)
        })
        .unwrap();
    sign(&mut files, first, &schemes);
    let file = entry(&files);
    let pair = file
        .functions()
        .iter()
        .find(|d| file.tokens[d.start()].text(source) == "pair")
        .unwrap();
    let sig = file.signature(*pair).unwrap();
    let [Type::Variable(receiver, false)] = sig.args else {
        panic!("expected a generic receiver")
    };
    let Type::Applied(start, 2) = sig.result else {
        panic!("expected a pair")
    };
    let (_, items) = sig.applied(start, 2);
    assert!(items[0] == items[1]);
    let bounds = file.bounds(*pair).unwrap();
    assert_eq!(bounds.members.len(), 1);
    for bound in &bounds.members {
        assert_eq!(bound.variable, usize::from(*receiver));
        assert_eq!(bound.name, "empty");
        assert!(items.contains(&bound.result.unwrap()));
    }
}
