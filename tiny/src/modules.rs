//! Load each sibling once, and index it after the files that it imports.
use crate::{
    Diagnostic, Emitter, Target,
    check::{RECORD, Ty},
    front,
    index::{Index, Prelude, SCHEMA, failures, index},
    standard::{EXPORTS, MODULES, Module, module},
};
use faun_diagnostics::Source;
use faun_syntax::SyntaxError;
use faun_syntax::ast::{self, Export, Exposure, Imported, Item, Name};
use faun_syntax::lex::{self, Kind, Token};
use rustc_hash::FxHashMap;
use std::{
    borrow::Cow,
    fs,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, Diagnostic>;

#[derive(Default)]
pub(super) struct Package<'a> {
    paths: Vec<PathBuf>,
    files: Vec<File<'a>>,
    imports: Vec<(usize, usize, Name, Exposure)>,
    exports: Vec<(usize, Export)>,
    /// What each file imports from the library, and the module if the prelude
    /// doesn't have it.
    library_imports: Vec<(usize, Option<usize>, Exposure)>,
    /// Each module that a file names or imports, together with its dependencies.
    library: u64,
    /// Whether errors in a set keep their fields.
    error_fields: bool,
    /// Whether each set that no `Result` names is a type of its own.
    sets: bool,
}

struct File<'a> {
    source: Cow<'a, str>,
    tokens: Vec<Token>,
    body: usize,
    parsed: Option<Box<ast::Module>>,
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

pub(super) fn source(path: &Path, text: &str) -> Source {
    Source::detached(path, text.to_owned())
}

pub(super) fn load(root: impl Into<PathBuf>, text: &str) -> Result<Package<'_>> {
    let mut package = Package::default();
    package.paths.push(root.into());
    package.add(Cow::Borrowed(text))?;
    while package.files.len() < package.paths.len() {
        let path = &package.paths[package.files.len()];
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        package.add(Cow::Owned(text))?;
    }
    if package.files.len() > 1 {
        package.sort()?;
    }
    Ok(package)
}

impl Module {
    pub(crate) fn index<'a>(
        &'static self,
        next: (usize, Ty),
        prelude: &Prelude<'a>,
    ) -> Result<Index<'a>> {
        let path = Path::new(self.name);
        let mut scope = index(path, self.source, self.tokens, None, next, prelude, true)?;
        // The build script has checked the syntax of every packed body.
        scope.unchecked = 0;
        Ok(scope)
    }
}

impl<'a> Package<'a> {
    pub(super) fn compile(self, target: &dyn Target) -> Result<Box<dyn Emitter>> {
        self.emit(|files| {
            let mut emitter = target.begin(entry(files).source.len());
            check(files, &mut *emitter)?;
            Ok(emitter)
        })
    }

    /// Few programs read the fields of errors in a set, so the first run leaves them out.
    pub(super) fn emit<T>(mut self, emit: impl Fn(&[Index<'_>]) -> Result<T>) -> Result<T> {
        loop {
            let files = match self.index() {
                // A file can import a type that has a set of errors in a field.
                Err(error) => {
                    if self.keep_more() {
                        continue;
                    }
                    return Err(error);
                }
                Ok(files) => files,
            };
            let fields = || files.iter().any(|f| f.error_fields.get());
            let result = (!fields()).then(|| emit(&files));
            if let Some(result) = result
                && !fields()
            {
                drop(files);
                if result.is_err() && self.error_fields && self.keep_more() {
                    continue;
                }
                return result;
            }
            self.error_fields = true;
        }
    }

    /// Keep the fields of errors, or else also give a type to each set that isn't used
    /// for errors. Return false if both are already so.
    #[cold]
    const fn keep_more(&mut self) -> bool {
        let more = !self.sets;
        self.sets = self.error_fields;
        self.error_fields = true;
        more
    }

    /// Put each file after those that it imports, which leaves the main file last.
    fn sort(&mut self) -> Result<()> {
        let mut order = Vec::new();
        self.visit(0, &mut vec![false; self.files.len()], &mut order)?;
        let mut place = vec![0; order.len()];
        for (at, &id) in order.iter().enumerate() {
            place[id] = at;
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
        for &(_, from, name, _) in self.imports.iter().filter(|i| i.0 == id) {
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
        if let Some(last) = self.scan(&source, &tokens) {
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
        });
        Ok(())
    }

    /// Note the library's types. Return the last `import` or `export`.
    fn scan(&mut self, source: &str, tokens: &[Token]) -> Option<usize> {
        let mut last = None;
        for (i, t) in tokens.iter().enumerate() {
            match t.kind {
                Kind::KwImport | Kind::KwExport => last = Some(i),
                Kind::TypeIdent => self.library |= module(t.text(source)),
                _ => {}
            }
        }
        last
    }

    fn link_names(&mut self, id: usize, source: &str, ast: &ast::Module) -> Result<()> {
        for item in &ast.items {
            match item {
                Item::Exports(list) => self
                    .exports
                    .extend(ast.tree[list.exports].iter().map(|&e| (id, e))),
                Item::Import(import) => {
                    let path = &ast.tree[import.path];
                    let Imported::Names(names) = import.imported else {
                        return Err("expected an explicit list of imported names".into());
                    };
                    let names = &ast.tree[names];
                    if path[0].text(source) == "faun" {
                        self.link_library(id, source, &path[1..], names)?;
                        continue;
                    }
                    let &[name] = path else {
                        return Err("expected a sibling import".into());
                    };
                    let path = self.paths[0].with_file_name(format!("{}.fn", name.text(source)));
                    let paths = &mut self.paths;
                    let from = paths.iter().position(|p| *p == path).unwrap_or_else(|| {
                        paths.push(path);
                        paths.len() - 1
                    });
                    self.imports
                        .extend(names.iter().map(|&e| (id, from, name, e)));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn link_library(
        &mut self,
        id: usize,
        source: &str,
        path: &[Name],
        names: &[Exposure],
    ) -> Result<()> {
        let path = path.first().map_or("", |name| name.text(source));
        for &item in names {
            let name = item.exported.text(source);
            let exported = EXPORTS.iter().find(|e| (e.0, e.1) == (path, name));
            let Some(&(_, _, module)) = exported else {
                let message = format!("can't import {name} from the library");
                let file = self::source(&self.paths[id], source);
                return Err(Diagnostic::new(message).at(&file, item.exported.0));
            };
            if let Some(module) = module {
                self.library |= MODULES[module].needs;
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
            prelude
                .to_mut()
                .import(self.packed(scopes, module), name, local, item.constructors);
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
                if c.name == name {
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

    /// Index the library modules, after the built-in types. Return what later
    /// files can use, and the first definition and type of the next file.
    fn library(&self) -> Result<(Vec<Index<'_>>, Prelude<'_>, (usize, Ty))> {
        let count = crate::wide(self.library.count_ones());
        let mut scopes = Vec::with_capacity(1 + count + self.files.len());
        scopes.push(Index::builtin());
        let mut next = (scopes[0].defs.len(), RECORD);
        let mut prelude = Prelude::default();
        prelude.error_fields = self.error_fields;
        let mut remaining = self.library;
        while remaining != 0 {
            let module = &MODULES[crate::wide(remaining.trailing_zeros())];
            remaining &= remaining - 1;
            let mut scope = module.index(next, &prelude)?;
            for &(from, name) in module.imports {
                let imported = self.packed(&scopes, Some(from));
                scope.names.insert(name, imported.names[name]);
            }
            if module.global {
                scope.publish(module, &mut prelude);
            }
            next = scope.end();
            scopes.push(scope);
        }
        Ok((scopes, prelude, next))
    }

    pub(super) fn index(&self) -> Result<Vec<Index<'_>>> {
        let shares = self.files.len() > 1;
        let (mut scopes, mut prelude, mut next) = self.library()?;
        let first = scopes.len();
        if self.sets {
            let files = self.files.iter();
            let names = files.flat_map(|f| failures(&f.source, &f.tokens));
            prelude.failures = Some(names.collect());
        }
        for (id, (file, path)) in self.files.iter().zip(&self.paths).enumerate() {
            let used = self.prelude(id, &scopes, &prelude)?;
            let tokens = &file.tokens[file.body..];
            let parsed = file.parsed.as_deref();
            let scope = index(path, &file.source, tokens, parsed, next, &used, false)?;
            next = scope.end();
            if shares {
                let plain =
                    |fields: &[(&str, Ty)]| fields.iter().all(|f| !f.0.is_empty() && f.1 < SCHEMA);
                let records = scope.layouts().filter(|l| plain(l.1));
                prelude
                    .records
                    .extend(records.map(|(t, fields)| (t, fields.to_vec())));
            }
            scopes.push(scope);
        }

        self.link_functions(&mut scopes, first)?;
        self.link(&mut scopes[first..])?;
        for scope in &mut scopes[first..] {
            for use_ in std::mem::take(&mut scope.unresolved) {
                let name = use_.text(scope.source);
                if !scope.names.contains_key(name) {
                    return Err(scope.at(use_.0, format!("unknown name {name}")));
                }
            }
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
        for &(id, export) in &self.exports {
            let scope = &scopes[id];
            let name = export.name.text(scope.source);
            if name.starts_with(char::is_uppercase) {
                let mut shared = Prelude::default();
                shared
                    .share(scope, name, name)
                    .ok_or_else(|| scope.at(export.name.0, format!("unknown export {name}")))?;
                continue;
            }
            let def = *scope
                .names
                .get(name)
                .ok_or_else(|| scope.at(export.name.0, format!("unknown export {name}")))?;
            if export.constructors || public.insert((id, name), def).is_some() {
                return Err(scope.at(export.name.0, format!("invalid export {name}")));
            }
        }
        for &(id, from, origin, item) in &self.imports {
            let scope = &mut scopes[id];
            let local = item.local.text(scope.source);
            let name = item.exported.text(scope.source);
            if name.starts_with(char::is_uppercase) {
                if scope.declares_type(local) && !scope.prelude.types.iter().all(|t| t.0 != local) {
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
        Ok(())
    }
}

/// The file that declares `main!`. It follows all the others.
pub(super) const fn entry<'f, 'a>(files: &'f [Index<'a>]) -> &'f Index<'a> {
    files.last().expect("a main file")
}

/// Emit every function that the program reaches, and check the syntax of the rest.
pub(super) fn check(files: &[Index<'_>], emitter: &mut dyn Emitter) -> Result<()> {
    validate(files, front::check(files, emitter))
}

// Check any syntax the checker did not reach, including after a type error.
fn validate(files: &[Index<'_>], result: Result<Vec<u32>>) -> Result<()> {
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
            if faun_syntax::try_batches(file.source, &file.tokens, skip, |_| {}) {
                continue;
            }
        }
        faun_syntax::parse_batches(file.source, &file.tokens, |_| {})
            .map_err(|errors| file.syntax(errors))?;
    }
    result.map(|_| ())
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
        let package = load("test.fn", text).unwrap();
        let files = package.index().unwrap();
        check(&files, &mut crate::verify::Program::default()).unwrap();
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
    let package = load("test.fn", source).unwrap();
    assert!(package.files[0].parsed.is_none());
    let original = package.files[0].tokens.as_ptr();
    let files = package.index().unwrap();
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
                  size : Nat
                  size = 3
                  read : Row -> Nat
                  read(row) -> row.value
                  a(x) -> x + 1
                  b(x) -> (y = a(x) y * 2)
                  c : (Int, Int) -> Int
                  c(x, y) -> x + y
                  keep([], _) -> []
                  keep([x, *xs], f) if f(x) then [x, *keep(xs, f)] else keep(xs, f)
                  unused(x) -> missing(x)
                  main!(h) -> h.exit!(U8.wrap(c(b(1), 2)))";
    let package = load("test.fn", source).unwrap();
    let files = package.index().unwrap();
    let file = &entry(&files);
    let deferred = file.unchecked;
    assert_eq!(deferred, 6);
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
        source.replace("missing(x)", "(x + )"),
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
    let package = load("test.fn", source).unwrap();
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
    let package = load("test.fn", source).unwrap();
    let files = package.index().unwrap();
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
}
