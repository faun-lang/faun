//! Load each sibling once. Link imports after indexing every module so
//! cycles can refer to functions whose bodies have not yet been read.
use crate::index::{Index, index};
use faun_syntax::ast::{Export, Exposure, Imported, Item, Module, Name};
use faun_syntax::lex::{
    self,
    Kind::{KwExport, KwImport, RBrace},
    Token,
};
use rustc_hash::FxHashMap;
use std::{
    borrow::Cow,
    fs,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, String>;

#[derive(Default)]
pub(super) struct Package<'a> {
    paths: Vec<PathBuf>,
    sources: Vec<Cow<'a, str>>,
    inputs: Vec<(Vec<Token>, Option<Module>)>,
    imports: Vec<(usize, usize, Name, Exposure)>,
    exports: Vec<(usize, Export)>,
}

pub(super) fn syntax(path: &Path, source: &str) -> Result<(Module, Vec<Token>)> {
    faun_syntax::parse_with_tokens(source).map_err(|errors| {
        let error = &errors[0];
        let pos = error.span.start;
        format!("{} at byte {pos}: {}", path.display(), error.message.text)
    })
}

pub(super) fn load<'a>(root: &str, text: &'a str, strict: bool) -> Result<Package<'a>> {
    let mut package = Package::default();
    package.paths.push(PathBuf::from(root));
    package.add(Cow::Borrowed(text), strict)?;
    while package.sources.len() < package.paths.len() {
        let path = &package.paths[package.sources.len()];
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        package.add(Cow::Owned(text), strict)?;
    }
    Ok(package)
}

impl<'a> Package<'a> {
    fn add(&mut self, source: Cow<'a, str>, strict: bool) -> Result<()> {
        let id = self.sources.len();
        let (tokens, module) = if strict || source.contains(['"', '|']) {
            let (module, tokens) = syntax(&self.paths[id], &source)?;
            self.link_names(id, &source, &module)?;
            (tokens, Some(module))
        } else {
            let mut tokens = lex::lex(&source).map_err(|e| e.to_string())?;
            if source.contains('{') || source.contains("import") {
                // Only prefix directives can be removed without joining fragments
                // of a clause. Interleaved directives need whole-file syntax.
                let mut end = 0;
                while matches!(tokens[end].kind, KwExport | KwImport) {
                    end = (end..tokens.len())
                        .find(|&i| tokens[i].kind == RBrace)
                        .map_or(tokens.len() - 1, |i| i + 1);
                }
                if end == 0
                    || tokens[end..]
                        .iter()
                        .any(|t| matches!(t.kind, KwImport | KwExport))
                {
                    return self.add(source, true);
                }
                let byte = usize::try_from(tokens[end].start).unwrap();
                let (module, _) = syntax(&self.paths[id], &source[..byte])?;
                self.link_names(id, &source, &module)?;
                tokens.drain(..end);
            }
            (tokens, None)
        };
        self.sources.push(source);
        self.inputs.push((tokens, module));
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
        for (source, (tokens, module)) in self.sources.iter().zip(std::mem::take(&mut self.inputs))
        {
            let scope = if let Some(module) = module {
                Index::parsed(source, tokens, base, &module)?
            } else if let Some(scope) = index(source, tokens, base) {
                scope
            } else {
                let (module, tokens) = syntax(&self.paths[scopes.len()], source)?;
                Index::parsed(source, tokens, base, &module)?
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

    pub(super) fn error(&self, message: &str) -> String {
        self.paths
            .iter()
            .zip(&self.sources)
            .find_map(|(path, source)| syntax(path, source).err())
            .unwrap_or_else(|| message.to_owned())
    }
}

#[test]
fn validate_unused_syntax_before_emitting() {
    let source = "Row = {value: Nat} first([]) -> 0 first([x, *]) -> x main!(h) -> h.exit!(1)";
    for mode in ["ssa", "demand"] {
        let build =
            |text: &str| crate::compile("test.fn", text, 1, mode, std::time::Instant::now());
        assert_eq!(build(source).unwrap().1, 1);
        assert!(build(&source.replace("[x, *]", "[x,")).is_err());
        assert!(build(&format!("{source} import missing")).is_err());
    }
}
