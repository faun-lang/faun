//! Load each sibling once. Link imports after indexing every module so
//! cycles can refer to functions whose bodies have not yet been read.
use crate::index::{Index, index};
use faun_syntax::ast::{Export, Exposure, Imported, Item, Module, Name};
use faun_syntax::lex::{self, Kind, Token};
use rustc_hash::FxHashMap;
use std::{
    borrow::Cow,
    fs,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, String>;

#[derive(Default)]
pub(super) struct Package<'a> {
    strict: bool,
    paths: Vec<PathBuf>,
    sources: Vec<Cow<'a, str>>,
    tokens: Vec<Vec<Token>>,
    modules: Vec<Option<Module>>,
    imports: Vec<(usize, usize, Name, Exposure)>,
    exports: Vec<(usize, Export)>,
}

pub(super) fn syntax(path: &Path, source: &str) -> Result<(Module, Vec<Token>)> {
    faun_syntax::parse_with_tokens(source).map_err(|errors| diagnostic(path, &errors))
}

pub(super) fn diagnostic(path: &Path, errors: &[faun_syntax::SyntaxError]) -> String {
    let error = &errors[0];
    let pos = error.span.start;
    format!("{} at byte {pos}: {}", path.display(), error.message.text)
}

pub(super) fn load<'a>(root: &str, text: &'a str, strict: bool) -> Result<Package<'a>> {
    let mut package = Package {
        strict,
        ..Package::default()
    };
    package.paths.push(PathBuf::from(root));
    package.add(Cow::Borrowed(text))?;
    while package.sources.len() < package.paths.len() {
        let path = &package.paths[package.sources.len()];
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        package.add(Cow::Owned(text))?;
    }
    Ok(package)
}

impl<'a> Package<'a> {
    fn add(&mut self, source: Cow<'a, str>) -> Result<()> {
        let id = self.sources.len();
        let tokens = lex::lex(&source).map_err(|e| e.to_string())?;
        let (tokens, module) = if tokens
            .iter()
            .any(|t| matches!(t.kind, Kind::KwImport | Kind::KwExport))
        {
            let (module, tokens) = faun_syntax::parse_tokens(&source, tokens)
                .map_err(|errors| diagnostic(&self.paths[id], &errors))?;
            self.link_names(id, &source, &module)?;
            (tokens, Some(module))
        } else {
            (tokens, None)
        };
        self.sources.push(source);
        self.tokens.push(tokens);
        self.modules.push(module);
        Ok(())
    }

    fn link_names(&mut self, id: usize, source: &str, ast: &Module) -> Result<()> {
        for item in &ast.items {
            match item {
                Item::Exports(list) => self
                    .exports
                    .extend(ast.tree[list.exports].iter().map(|&e| (id, e))),
                Item::Import(import) => {
                    let [name] = ast.tree[import.path] else {
                        return Err("expected a sibling import".into());
                    };
                    let Imported::Names(names) = import.imported else {
                        return Err("expected an explicit list of imported names".into());
                    };
                    let path = self.paths[0].with_file_name(format!("{}.fn", name.text(source)));
                    let paths = &mut self.paths;
                    let from = paths.iter().position(|p| *p == path).unwrap_or_else(|| {
                        paths.push(path);
                        paths.len() - 1
                    });
                    self.imports
                        .extend(ast.tree[names].iter().map(|&e| (id, from, name, e)));
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn index(&mut self) -> Result<Vec<Index<'_>>> {
        let mut scopes = Vec::with_capacity(self.sources.len());
        let mut base = 0;
        for ((source, tokens), module) in self
            .sources
            .iter()
            .zip(&self.tokens)
            .zip(std::mem::take(&mut self.modules))
        {
            let path = &self.paths[scopes.len()];
            let fast = !self.strict && module.is_none();
            let scope = if fast && let Some(scope) = index(source, tokens, base, path) {
                scope
            } else {
                Index::parsed(source, tokens, base, module.as_ref(), path)?
            };
            base += scope.defs.len();
            scopes.push(scope);
        }
        if scopes.iter().filter(|s| s.data.is_some()).count() > 1 {
            return Err("only one recursive type is supported".into());
        }

        if scopes.iter().filter(|s| s.record.is_some()).count() > 1 {
            return Err("only one record layout is supported".into());
        }
        if scopes.iter().filter(|s| s.natural.is_some()).count() > 1 {
            return Err("only one natural layout is supported".into());
        }
        self.link(&mut scopes)?;
        Ok(scopes)
    }

    fn link(&self, scopes: &mut [Index<'_>]) -> Result<()> {
        let mut public = FxHashMap::default();
        for &(id, export) in &self.exports {
            let scope = &scopes[id];
            let name = export.name.text(scope.source);
            let def = *scope
                .names
                .get(name)
                .ok_or_else(|| format!("unknown export {name}"))?;
            if export.constructors || public.insert((id, name), def).is_some() {
                return Err(format!("invalid export {name}"));
            }
        }
        for &(id, from, origin, item) in &self.imports {
            let scope = &mut scopes[id];
            let local = item.local.text(scope.source);
            let name = item.exported.text(scope.source);
            let def = *public
                .get(&(from, name))
                .ok_or_else(|| format!("{} does not export {name}", origin.text(scope.source)))?;
            if item.constructors || scope.names.insert(local, def).is_some() {
                return Err(format!("invalid import {local}"));
            }
        }
        Ok(())
    }
}

#[test]
fn validate_unused_syntax_before_emitting() {
    let source = "Row = {value: Nat} first([]) -> 0 first([x, *]) -> x main!(h) -> h.exit!(1)";
    for mode in ["demand", "ssa"] {
        let build =
            |text: &str| crate::compile("test.fn", text, 1, mode, std::time::Instant::now());
        assert_eq!(build(source).unwrap().1, 1);
        assert!(build(&source.replace("[x, *]", "[x,")).is_err());
        assert!(build(&format!("{source} import missing")).is_err());
    }
}

#[test]
fn list_pattern_fallback_keeps_the_lexers_tokens() {
    let source = "first([]) -> 0 first([x, *]) -> x main!(h) -> h.exit!(1)";
    let mut package = load("test.fn", source, false).unwrap();
    assert!(package.modules[0].is_none());
    let original = package.tokens[0].as_ptr();
    let files = package.index().unwrap();
    assert_eq!(files[0].tokens.as_ptr(), original);
    assert_eq!(files[0].defs.len(), 2);
}

#[test]
fn validate_skipped_clauses_and_prioritize_syntax_errors() {
    for mode in ["demand", "ssa"] {
        let compile =
            |source| crate::compile("test.fn", source, 1, mode, std::time::Instant::now());
        let duplicate = "f(x) if True then x else 0 f(y) -> y main!(h) -> h.exit!(1)";
        assert!(compile(duplicate).unwrap_err().contains("duplicate"));
        let invalid = "f(x) -> (x + ) main!(h) -> h.exit!(U8.wrap(missing(1)))";
        let expected = syntax(Path::new("test.fn"), invalid).err().unwrap();
        assert_eq!(compile(invalid).unwrap_err(), expected);
    }
}

#[test]
fn demand_matches_strict_on_reached_bodies() {
    let build = |mode, source: &str| {
        crate::compile("test.fn", source, 1, mode, std::time::Instant::now()).map(|out| out.0)
    };
    let pattern = "Tree : [Empty, Node(Tree, Tree)] f(True) -> 1 f(False) -> 0 main!(h) -> h.exit!(U8.wrap(f(True)))";
    assert_eq!(
        build("demand", pattern).unwrap(),
        build("ssa", pattern).unwrap()
    );

    let chain = format!("List.range(1){}.size()", ".reverse()".repeat(1000));
    for body in [
        "x << 1 + 2",
        "x ^ 2 & 1",
        "if True return 1 2",
        "if 1e10001 < 0.1 then 1 else 0",
        "x # \u{202e}",
        &chain,
    ] {
        let source = format!("f(x) -> {body}\nmain!(h) -> h.exit!(U8.wrap(f(1)))");
        let expected = build("ssa", &source).unwrap_err();
        assert_eq!(build("demand", &source).unwrap_err(), expected);
    }
}

#[test]
fn mixed_files_defer_bodies_independently_of_their_signatures() {
    let source = "a(x) -> x + 1
                  b(x) -> (y = a(x) y * 2)
                  c : (Int, Int) -> Int
                  c(x, y) -> x + y
                  unused(x) -> missing(x)
                  main!(h) -> h.exit!(U8.wrap(c(b(1), 2)))";
    let mut package = load("test.fn", source, false).unwrap();
    let files = package.index().unwrap();
    let file = &files[0];
    let (_, deferred) = file.unchecked.unwrap();
    assert_eq!(deferred, 4);
    assert_eq!(file.names["b"].index(), deferred);
    assert_eq!(
        file.signature(file.defs[file.names["c"].index()])
            .unwrap()
            .args
            .len(),
        2
    );
    let build = |mode, text: &str| {
        crate::compile("test.fn", text, 1, mode, std::time::Instant::now()).map(|out| out.0)
    };
    assert_eq!(
        build("demand", source).unwrap(),
        build("ssa", source).unwrap()
    );
    for bad in [
        source.replace("missing(x)", "(x + )"),
        source.replace("y * 2", "y *"),
        source.replace("(Int, Int)", "(Int, Int, Int)"),
        source.replace("b(x)", "b(x) -> x b(x)"),
    ] {
        assert_eq!(
            build("demand", &bad).unwrap_err(),
            build("ssa", &bad).unwrap_err()
        );
    }
}
