//! Pack the library modules that declare types such as `Map`, and those that a
//! program imports from `faun`. A program that names one of the types or has the
//! import compiles the module like a file of its own.
use super::{File, imported, representation};
use faun_syntax::{
    ast::{self, Clause, Exposure, Imported, Item, MethodItem, Name, SignatureDecl},
    lex::{Kind, Token},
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

    /// The types that the module declares and `by` imports.
    fn types<'a>(&'a self, by: &Self) -> Vec<&'a str> {
        let declared = self.ast.items.iter().filter_map(|item| match item {
            Item::Data(d) => Some(d.name.text(&self.text)),
            _ => None,
        });
        declared
            .filter(|name| imported(by, &self.module, name))
            .collect()
    }

    /// The exported names, and whether the constructors come with them.
    fn exports(&self) -> impl Iterator<Item = (&str, bool)> {
        let lists = self.ast.items.iter().filter_map(|item| match item {
            Item::Exports(e) => Some(&self.ast.tree[e.exports]),
            _ => None,
        });
        lists
            .flatten()
            .map(|e| (e.name.text(&self.text), e.constructors))
    }

    fn constructors(&self) -> impl Iterator<Item = &str> {
        let data = self.ast.items.iter().filter_map(|item| match item {
            Item::Data(d) => Some(&self.ast.tree[d.constructors()]),
            _ => None,
        });
        data.flatten().map(|c| c.name.text(&self.text))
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
                Item::Alias(a) => Some(part(a.name, a.span.start, a.span.end)),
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
        let mut used: BTreeSet<&str> = self.exports().map(|e| e.0).collect();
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
    /// The tokens without the bodies of functions.
    outline: Vec<Token>,
    /// Where each lambda starts and ends, and how many parameters it has.
    lambdas: Vec<(u32, u32, usize)>,
    /// The types that programs can use.
    names: Vec<&'a str>,
    /// Whether the prelude has them, so that they need no import.
    global: bool,
    /// Whether they include the constructors.
    open: bool,
    /// The modules whose names it uses.
    needs: BTreeSet<&'a str>,
}

impl<'a> Module<'a> {
    fn new(file: &'a File, prelude: &File, root: &File) -> Option<Self> {
        let exposed = |by: &File| {
            let names = by.imports().find(|i| i.0 == file.module)?.1;
            Some(names.iter().any(|e| e.constructors))
        };
        (representation(&file.module).is_none() && !file.parts().is_empty()).then_some(())?;
        let global = exposed(prelude);
        let types = file.types(if global.is_some() { prelude } else { root });
        let open = if global.is_some() {
            (!types.is_empty()).then_some(global)?
        } else {
            exposed(root).or_else(|| root.exports().any(|e| e.0 == file.module).then_some(false))
        }?;
        Some(Self {
            names: types,
            open,
            global: global.is_some(),
            needs: file.imports().map(|i| i.0).collect(),
            ..Self::packed(file)
        })
    }

    fn packed(file: &'a File) -> Self {
        let source = file.packed();
        let (module, tokens) = faun_syntax::parse_with_tokens(&source).unwrap();
        let lambdas = module.tree.lambdas();
        Self {
            file,
            outline: outline(&module, &tokens),
            lambdas: lambdas.map(|(s, n)| (s.start, s.end, n)).collect(),
            tokens,
            source,
            names: vec![],
            open: false,
            global: false,
            needs: BTreeSet::new(),
        }
    }

    fn constructors(&self) -> impl Iterator<Item = &'a str> {
        self.file.constructors().filter(|_| self.open)
    }
}

fn clauses(module: &ast::Module) -> impl Iterator<Item = &Clause> {
    module.items.iter().flat_map(|item| {
        let (clause, methods) = match item {
            Item::Clause(c) => (Some(c), &[][..]),
            Item::Data(d) => (None, &module.tree[d.methods]),
            _ => (None, &[][..]),
        };
        let methods = methods.iter().filter_map(|m| match m {
            MethodItem::Clause(c) => Some(c),
            _ => None,
        });
        clause.into_iter().chain(methods)
    })
}

/// The arrow, `if` or `=` that follows the head of a clause.
const fn head_end(tokens: &[Token], mut at: usize) -> usize {
    let mut depth = 0;
    while depth > 0 || !matches!(tokens[at].kind, Kind::Arrow | Kind::KwIf | Kind::Eq) {
        match tokens[at].kind {
            Kind::CallParen | Kind::LParen | Kind::LBracket | Kind::LBrace => depth += 1,
            Kind::RParen | Kind::RBracket | Kind::RBrace => depth -= 1,
            _ => {}
        }
        at += 1;
    }
    at
}

/// Put one name in place of each body, so that indexing reads one token for it.
/// A clause that can go on to the next one keeps a guard.
fn outline(module: &ast::Module, tokens: &[Token]) -> Vec<Token> {
    let mut outline = Vec::new();
    let mut next = 0;
    for clause in clauses(module) {
        let at = |byte| tokens.partition_point(|t| t.start < byte);
        let start = head_end(tokens, at(clause.span.start));
        let end = at(clause.span.end);
        outline.extend_from_slice(&tokens[next..start]);
        let join = |kind, i: usize, last: usize| Token {
            kind,
            start: tokens[i].start,
            end: tokens[last].end,
        };
        if clause.results.otherwise.is_none() {
            outline.extend([
                join(Kind::KwIf, start, start),
                join(Kind::Ident, start + 1, start + 1),
                join(Kind::KwThen, start + 2, start + 2),
                join(Kind::Ident, start + 3, end - 1),
            ]);
        } else {
            let constant = tokens[start].kind == Kind::Eq;
            let kind = if constant { Kind::Eq } else { Kind::Arrow };
            outline.push(join(kind, start, start));
            outline.push(join(Kind::Ident, start + 1, end - 1));
        }
        next = end;
    }
    outline.extend_from_slice(&tokens[next..]);
    outline
}

/// The library's modules. Each one follows those that it uses.
fn sorted<'a>(files: &'a [File], prelude: &File, root: &File) -> Vec<Module<'a>> {
    let mut waiting: Vec<_> = files
        .iter()
        .filter_map(|f| Module::new(f, prelude, root))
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

/// What `import faun {…}` and `import faun.module {…}` can name, with the
/// packed module of each name that isn't in the prelude.
fn write_exports(source: &mut String, files: &[File], modules: &[Module<'_>], roots: [&File; 2]) {
    let find = |name: &str| files.iter().find(|f| f.module == name);
    let position = |name: &str| {
        let packed = |m: &Module<'_>| m.file.module == name && !m.global;
        modules.iter().position(packed)
    };
    source.push_str("pub(crate) static EXPORTS: &[(&str, &str, Option<usize>)] = &[\n");
    let mut row = |path, name, module: &str| {
        writeln!(source, "({path:?}, {name:?}, {:?}),", position(module)).unwrap();
    };
    row("host", "Host", "host");
    for (name, open) in roots[0].exports() {
        let from = roots.iter().flat_map(|f| f.imports());
        let mut from = from.filter(|(_, names)| !names.is_empty());
        let exposes = |by: &File, module: &str| imported(by, module, name);
        let Some((module, _)) = from.find(|(m, _)| roots.iter().any(|by| exposes(by, m))) else {
            let file = find(name).expect("an exported module");
            file.exports().for_each(|(item, _)| row(name, item, name));
            continue;
        };
        row("", name, module);
        if let Some(file) = find(module).filter(|_| open) {
            file.constructors().for_each(|c| row("", c, module));
        }
    }
    source.push_str("];\n");
}

pub(super) fn write(source: &mut String, files: &[File], floats: &[File]) {
    let find = |name| files.iter().find(|f| f.module == name);
    let [root, prelude] = ["faun", "prelude"].map(|n| find(n).expect("a library file"));
    let mut modules = sorted(files, prelude, root);
    modules.extend(floats.iter().map(Module::packed));
    write_exports(source, files, &modules, [root, prelude]);
    source.push_str("pub(crate) static MODULES: &[Module] = &[\n");
    let position = |name: &str| modules.iter().position(|m| m.file.module == name);
    assert!(modules.len() <= 64);
    let mut masks = Vec::new();
    for (i, module) in modules.iter().enumerate() {
        let earlier = module.needs.iter().filter_map(|n| position(n));
        let needs = earlier.fold(1_u64 << i, |bits, n| bits | masks[n]);
        masks.push(needs);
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
            "Module {{ name: {:?}, global: {}, types: &{:?}, constructors: &{:?}, \
            needs: {needs}, imports: &{imports:?}, source: {:?}, lambdas: &{:?},",
            module.file.module,
            module.global,
            module.names,
            module.constructors().collect::<Vec<_>>(),
            module.source,
            module.lambdas,
        )
        .unwrap();
        write_tokens(source, "tokens", &module.tokens);
        write_tokens(source, "outline", &module.outline);
        source.push_str("},\n");
    }
    source.push_str("];\n");
    write_names(source, &modules, &masks);
}

fn write_tokens(source: &mut String, field: &str, tokens: &[Token]) {
    write!(source, "{field}: &[").unwrap();
    for Token { kind, start, end } in tokens {
        let token = format_args!("kind: Kind::{kind:?}, start: {start}, end: {end}");
        writeln!(source, "Token {{ {token} }},").unwrap();
    }
    source.push_str("],");
}

fn write_names(source: &mut String, modules: &[Module<'_>], masks: &[u64]) {
    // Matching bytes needs no comparison with every name.
    source.push_str("pub(crate) const fn module(name: &str) -> u64 { match name.as_bytes() {\n");
    for (i, module) in modules.iter().enumerate().filter(|m| m.1.global) {
        let names = module.names.iter().copied().chain(module.constructors());
        let names: Vec<_> = names.map(|name| format!("b{name:?}")).collect();
        writeln!(source, "{} => {},", names.join(" | "), masks[i]).unwrap();
    }
    source.push_str("_ => 0 } }\n");
}
