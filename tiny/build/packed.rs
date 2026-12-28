//! Pack the library modules that declare types such as `Map`. A program that
//! names one of the types compiles its module like a file of its own.
use super::{File, imported, representation};
use faun_syntax::{
    ast::{Clause, Exposure, Imported, Item, MethodItem, Name, SignatureDecl},
    lex::{Kind, Token, lex},
};
use std::{collections::BTreeSet, fmt::Write, ops::Range};

/// A definition or a type, with every clause of a function apart.
struct Part<'a> {
    name: &'a str,
    span: Range<u32>,
}

impl File {
    fn imports(&self) -> impl Iterator<Item = (&str, &[Exposure])> {
        self.ast.items.iter().filter_map(|item| match item {
            Item::Import(import) => match import.imported {
                Imported::Names(names) => {
                    let path = self.ast.tree[import.path].last()?;
                    Some((path.text(&self.text), &self.ast.tree[names]))
                }
                Imported::Module => None,
            },
            _ => None,
        })
    }

    /// The types that the module declares and the prelude exports.
    fn types<'a>(&'a self, prelude: &Self) -> Vec<&'a str> {
        let declared = self.ast.items.iter().filter_map(|item| match item {
            Item::Data(d) => Some(d.name.text(&self.text)),
            _ => None,
        });
        declared
            .filter(|name| imported(prelude, &self.module, name))
            .collect()
    }

    /// The parts to leave out: tests, constraints and the module's header.
    fn omitted(&self) -> Vec<Range<u32>> {
        let mut spans = Vec::new();
        let tree = &self.ast.tree;
        let constraint = |s: &SignatureDecl| {
            let mut tokens = self.tokens.iter();
            let token = tokens.find(|t| t.kind == Kind::KwWhere && t.start >= s.span.start)?;
            (token.start < s.span.end).then_some(token.start..s.span.end)
        };
        for item in &self.ast.items {
            match item {
                Item::Expect(c) => spans.push(c.span.start..c.span.end),
                Item::Import(i) => spans.push(i.span.start..i.span.end),
                Item::Exports(e) => spans.push(e.span.start..e.span.end),
                Item::Signature(s) => spans.extend(constraint(s)),
                Item::Data(d) => {
                    for m in &tree[d.methods] {
                        match m {
                            MethodItem::Expect(c) => spans.push(c.span.start..c.span.end),
                            MethodItem::Signature(s) => spans.extend(constraint(s)),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        spans
    }

    fn parts(&self) -> Vec<Part<'_>> {
        let part = |name: Name, start, end| Part {
            name: name.text(&self.text),
            span: start..end,
        };
        let items = self.ast.items.iter();
        items
            .filter_map(|item| match *item {
                Item::Signature(SignatureDecl { name, span, .. })
                | Item::Clause(Clause { name, span, .. }) => Some(part(name, span.start, span.end)),
                Item::Data(d) => Some(part(d.name, d.span.start, d.span.end)),
                _ => None,
            })
            .collect()
    }

    /// The exported names, and those that their definitions use.
    fn used<'a, T: Iterator<Item = &'a Token>>(
        &'a self,
        parts: &[Part<'a>],
        inside: impl Fn(&Part<'a>) -> T,
    ) -> BTreeSet<&'a str> {
        let mut used: BTreeSet<&str> = BTreeSet::new();
        for item in &self.ast.items {
            if let Item::Exports(e) = item {
                let names = self.ast.tree[e.exports].iter();
                used.extend(names.map(|e| e.name.text(&self.text)));
            }
        }
        loop {
            let before = used.len();
            for part in parts {
                if used.contains(part.name) {
                    let names =
                        inside(part).filter(|t| matches!(t.kind, Kind::Ident | Kind::TypeIdent));
                    used.extend(names.map(|t| t.text(&self.text)));
                }
            }
            if used.len() == before {
                return used;
            }
        }
    }

    /// The source without comments, tests and what only the tests use.
    fn packed(&self) -> String {
        let omitted = self.omitted();
        let kept = |at: u32| !omitted.iter().any(|s| s.contains(&at));
        let inside = |p: &Part<'_>| {
            let (start, end) = (p.span.start, p.span.end);
            let tokens = self.tokens.iter();
            tokens.filter(move |t| (start..end).contains(&t.start) && kept(t.start))
        };
        let parts = self.parts();
        let used = self.used(&parts, inside);
        let mut text = String::new();
        let mut end = 0;
        for part in parts.iter().filter(|p| used.contains(p.name)) {
            for token in inside(part) {
                let start = usize::try_from(token.start).unwrap();
                if start != end {
                    let lines = self.text[end.min(start)..start].contains('\n');
                    text.push(if lines { '\n' } else { ' ' });
                }
                let word = token.text(&self.text);
                text.push_str(word);
                end = start + word.len();
            }
        }
        text
    }
}

struct Module<'a> {
    file: &'a File,
    source: String,
    tokens: Vec<Token>,
    /// The names that the prelude exports.
    names: Vec<&'a str>,
    /// Whether they include the constructors.
    open: bool,
    /// The modules whose names it uses.
    needs: BTreeSet<&'a str>,
}

impl<'a> Module<'a> {
    fn new(file: &'a File, prelude: &File) -> Option<Self> {
        let types = file.types(prelude);
        (representation(&file.module).is_none() && !types.is_empty()).then_some(())?;
        let exposed = prelude.imports().find(|i| i.0 == file.module)?.1;
        let source = file.packed();
        Some(Self {
            file,
            tokens: lex(&source).unwrap(),
            source,
            names: types,
            open: exposed.iter().any(|e| e.constructors),
            needs: file.imports().map(|i| i.0).collect(),
        })
    }

    fn constructors(&self) -> impl Iterator<Item = &'a str> {
        let file = self.file;
        let items = file.ast.items.iter().filter(|_| self.open);
        items
            .filter_map(|item| match item {
                Item::Data(d) => Some(&file.ast.tree[d.constructors()]),
                _ => None,
            })
            .flatten()
            .map(|c| c.name.text(&file.text))
    }
}

/// The library's modules. Each one follows those that it uses.
fn sorted<'a>(files: &'a [File], prelude: &File) -> Vec<Module<'a>> {
    let mut waiting: Vec<_> = files
        .iter()
        .filter_map(|f| Module::new(f, prelude))
        .collect();
    let names: Vec<(&str, &str)> = waiting
        .iter()
        .flat_map(|m| {
            let names = m.names.iter().copied().chain(m.constructors());
            names.map(|name| (m.file.module.as_str(), name))
        })
        .collect();
    for module in &mut waiting {
        let words: BTreeSet<_> = module
            .tokens
            .iter()
            .map(|t| t.text(&module.source))
            .collect();
        let used = names.iter().filter(|n| words.contains(n.1)).map(|n| n.0);
        module.needs.extend(used);
        module.needs.remove(module.file.module.as_str());
        module.needs.retain(|m| names.iter().any(|n| n.0 == *m));
    }
    let mut modules: Vec<Module<'_>> = Vec::new();
    while !waiting.is_empty() {
        let done = |name: &&str| modules.iter().any(|m| m.file.module == **name);
        let ready = waiting.iter().position(|m| m.needs.iter().all(&done));
        modules.push(waiting.remove(ready.expect("library modules that use each other")));
    }
    modules
}

pub(super) fn write(source: &mut String, files: &[File], prelude: &File) {
    let modules = sorted(files, prelude);
    source.push_str("pub(crate) static MODULES: &[Module] = &[\n");
    let position = |name: &str| modules.iter().position(|m| m.file.module == name);
    for module in &modules {
        let needs: Vec<_> = module.needs.iter().filter_map(|n| position(n)).collect();
        let mut imports = Vec::new();
        for (from, names) in module.file.imports() {
            if let Some(from) = position(from) {
                let names = names.iter().map(|n| n.exported.text(&module.file.text));
                let functions = names.filter(|n| !n.starts_with(char::is_uppercase));
                imports.extend(functions.map(|n| (from, n)));
            }
        }
        writeln!(
            source,
            "Module {{ name: {:?}, types: &{:?}, constructors: &{:?}, needs: &{needs:?}, \
            imports: &{imports:?}, source: {:?}, tokens: &[",
            module.file.module,
            module.names,
            module.constructors().collect::<Vec<_>>(),
            module.source,
        )
        .unwrap();
        for Token { kind, start, end } in &module.tokens {
            let token = format_args!("kind: Kind::{kind:?}, start: {start}, end: {end}");
            writeln!(source, "Token {{ {token} }},").unwrap();
        }
        source.push_str("]},\n");
    }
    source.push_str("];\n");
    // Matching bytes needs no comparison with every name.
    source.push_str(
        "pub(crate) const fn module(name: &str) -> Option<usize> { Some(match name.as_bytes() {\n",
    );
    for (i, module) in modules.iter().enumerate() {
        let names = module.names.iter().copied().chain(module.constructors());
        let names: Vec<_> = names.map(|name| format!("b{name:?}")).collect();
        writeln!(source, "{} => {i},", names.join(" | ")).unwrap();
    }
    source.push_str("_ => return None }) }\n");
}
