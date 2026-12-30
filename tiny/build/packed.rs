//! Pack the library modules that declare types such as `Map`, and those that a
//! program imports from `faun`. A program that names one of the types or has the
//! import compiles the module like a file of its own.
#[path = "parts.rs"]
mod parts;
use super::{File, Platform, imported, representation};
use faun_syntax::{
    ast::{self, Clause, Exposure, Imported, Item, MethodItem, Name, SignatureDecl, Type},
    lex::{Kind, Token},
};
use parts::Imports;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
};

/// A definition or a type, with every clause of a function apart.
struct Part<'a> {
    name: &'a str,
    span: Range<u32>,
}

impl File {
    /// The names of modules have `shared.` before them for the files that targets
    /// share, which import each other without it.
    pub(super) fn imports(&self) -> impl Iterator<Item = (String, &[Exposure])> {
        self.ast.items.iter().filter_map(|item| match item {
            Item::Import(import) => match import.imported {
                Imported::Names(names) => {
                    let path = &self.ast.tree[import.path];
                    let shared = [&self.module, path[0].text(&self.text)];
                    let shared = shared.iter().any(|m| m.split('.').next() == Some("shared"));
                    let last = path.last()?.text(&self.text);
                    let prefix = if shared && last != "faun" {
                        "shared."
                    } else {
                        ""
                    };
                    Some((format!("{prefix}{last}"), &self.ast.tree[names]))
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

    fn constructors_of(&self, name: &str) -> impl Iterator<Item = &str> {
        let data = self.ast.items.iter().filter_map(move |item| match item {
            Item::Data(d) if d.name.text(&self.text) == name => {
                Some(&self.ast.tree[d.constructors()])
            }
            _ => None,
        });
        data.flatten().map(|c| c.name.text(&self.text))
    }

    /// The sets of constructors, such as `Kind = [Regular, Folder]`.
    fn sets(&self) -> impl Iterator<Item = &str> {
        self.ast.items.iter().filter_map(|item| match item {
            Item::Alias(a) if matches!(self.ast.tree[a.ty], Type::Variants { .. }) => {
                Some(a.name.text(&self.text))
            }
            _ => None,
        })
    }

    /// The parts to leave out: tests, constraints and the module's header.
    fn omitted(&self) -> Vec<Range<u32>> {
        let mut spans = Vec::new();
        let tree = &self.ast.tree;
        // Only what the methods of a `where` clause return can decide a type.
        let constraint = |s: &SignatureDecl| {
            let member = |c: &ast::Constraint| matches!(c, ast::Constraint::Member { .. });
            if tree[s.constraints].iter().any(member) {
                return None;
            }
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
                    let names = inside(part).filter(|t| {
                        matches!(t.kind, Kind::Ident | Kind::EffectIdent | Kind::TypeIdent)
                    });
                    used.extend(names.map(|t| t.text(&self.text)));
                }
            }
            if used.len() == before {
                return used;
            }
        }
    }

    /// The source without comments, tests and what only the tests use. A set of
    /// constructors that isn't for errors becomes a type of its own.
    fn packed(&self, sets: &[&str]) -> String {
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
                let is_set = token.kind == Kind::Eq && sets.contains(&part.name);
                text.push_str(if is_set { ":" } else { word });
                end = start + word.len();
            }
        }
        text
    }
}

struct Module<'a> {
    file: &'a File,
    source: String,
    ast: ast::Module,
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
    needs: BTreeSet<String>,
    /// The sets of constructors that are types.
    sets: Vec<&'a str>,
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
            ..Self::packed(file, &[])
        })
    }

    /// A module that a program's `Host` uses.
    fn host(file: &'a File, sets: &[&str], root: &File) -> Self {
        let mut needs = BTreeSet::new();
        for (from, names) in file.imports() {
            for name in names {
                let name = name.exported.text(&file.text);
                needs.insert(declaring(root, &from, name));
            }
        }
        Self {
            needs,
            ..Self::packed(file, sets)
        }
    }

    fn packed(file: &'a File, sets: &[&str]) -> Self {
        let source = file.packed(sets);
        let (module, tokens) = faun_syntax::parse_with_tokens(&source).unwrap();
        let lambdas = module.tree.lambdas();
        let mut lambdas: Vec<_> = lambdas.map(|(s, n)| (s.start, s.end, n)).collect();
        lambdas.sort_unstable();
        Self {
            file,
            outline: outline(&module, &tokens),
            lambdas,
            ast: module,
            tokens,
            source,
            names: vec![],
            open: false,
            global: false,
            needs: BTreeSet::new(),
            sets: file.sets().filter(|s| sets.contains(s)).collect(),
        }
    }

    /// In place of a module that another platform has.
    fn missing(file: &'a File) -> Self {
        let (ast, tokens) = faun_syntax::parse_with_tokens("").unwrap();
        Self {
            file,
            source: String::new(),
            ast,
            outline: tokens.clone(),
            tokens,
            lambdas: vec![],
            names: vec![],
            global: false,
            open: false,
            needs: BTreeSet::new(),
            sets: vec![],
        }
    }

    const fn is_missing(&self) -> bool {
        self.source.is_empty()
    }

    fn constructors(&self) -> impl Iterator<Item = &'a str> {
        self.file.constructors().filter(|_| self.open)
    }
}

/// The module that declares a name, which `faun` exports from others.
fn declaring(root: &File, from: &str, name: &str) -> String {
    let mut imports = root.imports().filter(|_| from == "faun");
    let exposes = |names: &[Exposure]| names.iter().any(|e| e.exported.text(&root.text) == name);
    let found = imports.find(|i| exposes(i.1));
    found.map_or_else(|| from.to_owned(), |i| i.0)
}

/// The sets of constructors that no `Result` has as its errors, nor a type like
/// `LinesError(e, f)`.
fn plain_sets(files: &[&File]) -> Vec<String> {
    let mut sets: BTreeSet<&str> = files.iter().flat_map(|f| f.sets()).collect();
    for file in files {
        let word = |t: &Token| t.text(&file.text);
        let mut calls = Vec::new();
        for (i, t) in file.tokens.iter().enumerate() {
            match t.kind {
                Kind::CallParen => calls.push(word(&file.tokens[i - 1])),
                Kind::LParen => calls.push(""),
                Kind::RParen => _ = calls.pop(),
                Kind::TypeIdent => {
                    let last = file
                        .tokens
                        .get(i + 1)
                        .is_some_and(|t| t.kind == Kind::RParen);
                    let call = calls.last().copied().unwrap_or_default();
                    if call == "Result" && last || call == "LinesError" {
                        sets.remove(word(t));
                    }
                }
                _ => {}
            }
        }
    }
    // `IoError` is only for programs.
    sets.into_iter()
        .filter(|s| !s.ends_with("Error"))
        .map(str::to_owned)
        .collect()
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

/// The modules of one platform, in any order.
fn gathered<'a>(platform: &'a Platform, floats: &'a [File]) -> Vec<Module<'a>> {
    let files = &platform.files;
    let [prelude, root] = ["prelude", "faun"].map(|n| platform.file(n));
    let mut all: Vec<_> = floats.iter().map(|f| Module::packed(f, &[])).collect();
    let library = files.iter().filter_map(|f| Module::new(f, prelude, root));
    all.extend(library);
    let hosts: Vec<_> = HOSTS.iter().filter_map(|n| platform.host(n)).collect();
    let sets = plain_sets(&hosts);
    let sets: Vec<_> = sets.iter().map(String::as_str).collect();
    all.extend(hosts.iter().map(|f| Module::host(f, &sets, root)));
    let known: BTreeSet<_> = all.iter().map(|m| m.file.module.clone()).collect();
    let names: Vec<(&str, &str)> = all
        .iter()
        .flat_map(|m| {
            let names = m.names.iter().copied().chain(m.constructors());
            names.map(|name| (m.file.module.as_str(), name))
        })
        .collect();
    for module in &mut all {
        let words: BTreeSet<_> = module
            .tokens
            .iter()
            .map(|t| t.text(&module.source))
            .collect();
        let used = names.iter().filter(|n| words.contains(n.1));
        module.needs.extend(used.map(|n| n.0.to_owned()));
        // `float_format` has what `f32` uses of `float.format`.
        let format = module.file.module == "f32";
        module
            .needs
            .extend(format.then(|| "float_format".to_owned()));
        module.needs.remove(&module.file.module);
        module.needs.retain(|m| known.contains(m));
    }
    all
}

/// Give every platform the same modules in the same order, with an empty one where it has
/// none of the name. Each one follows those that it uses.
fn sorted<'a>(platforms: &'a [Platform], floats: &'a [File]) -> Vec<Vec<Module<'a>>> {
    let mut waiting: Vec<_> = platforms.iter().map(|p| gathered(p, floats)).collect();
    let mut order: Vec<Vec<Module<'_>>> = platforms.iter().map(|_| Vec::new()).collect();
    let mut done = BTreeSet::new();
    while let Some(first) = waiting.iter().find_map(|w| w.first()) {
        let ready = |name: &str| {
            let mut all = waiting.iter().flatten().filter(|m| m.file.module == name);
            all.all(|m| m.needs.iter().all(|n| done.contains(n)))
        };
        let all = waiting.iter().flatten().map(|m| m.file);
        let next = all.clone().find(|f| ready(&f.module));
        let file = next.unwrap_or_else(|| panic!("{} uses itself", first.file.module));
        for (waiting, order) in waiting.iter_mut().zip(&mut order) {
            let at = waiting.iter().position(|m| m.file.module == file.module);
            order.push(at.map_or_else(|| Module::missing(file), |i| waiting.remove(i)));
        }
        done.insert(file.module.clone());
    }
    order
}

/// What `import faun {…}` and `import faun.module {…}` can name, with the
/// packed module of each name that isn't in the prelude.
fn write_exports(source: &mut String, files: &[File], modules: &[Module<'_>], roots: [&File; 2]) {
    let host = files.iter().find(|f| f.module == "host").unwrap();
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
    for (name, open) in host.exports() {
        let exposes =
            |names: &[Exposure]| names.iter().any(|e| e.exported.text(&host.text) == name);
        let Some((module, _)) = host.imports().find(|i| exposes(i.1)) else {
            continue;
        };
        if let Some(m) = modules.iter().find(|m| m.file.module == module) {
            row("host", name, &module);
            let own = m.file.constructors_of(name).filter(|_| open);
            own.for_each(|c| row("host", c, &module));
        }
    }
    for (name, open) in roots[0].exports() {
        let from = roots.iter().flat_map(|f| f.imports());
        let mut from = from.filter(|(_, names)| !names.is_empty());
        let exposes = |by: &File, module: &str| imported(by, module, name);
        let Some((module, _)) = from.find(|(m, _)| roots.iter().any(|by| exposes(by, m))) else {
            let file = find(name).expect("an exported module");
            file.exports().for_each(|(item, _)| row(name, item, name));
            continue;
        };
        row("", name, &module);
        if let Some(file) = find(&module).filter(|_| open) {
            file.constructors().for_each(|c| row("", c, &module));
        }
    }
    source.push_str("];\n");
}

/// The modules that a program's `Host` uses. A file in `library/host` is instead of
/// the library's own.
const HOSTS: &[&str] = &[
    "shared.types",
    "shared.reader",
    "shared.streams",
    "shared.lines",
    "system",
    "calls",
    "tasks",
    "paths",
    "network",
    "streams",
    "files",
    "directories",
    "shared.arguments",
    "environment",
    "entropy",
    "clocks",
    "pipes",
    "programs",
    "local",
    "display",
    "sound",
    "appkit",
];

impl Platform {
    fn file(&self, name: &str) -> &File {
        let mut files = self.files.iter();
        files.find(|f| f.module == name).expect("a library file")
    }

    fn host(&self, name: &str) -> Option<&File> {
        let mut all = self.own.iter().chain(&self.files);
        all.find(|f| f.module == name)
    }
}

/// Constants that platforms share.
#[derive(Default)]
struct Shared {
    text: String,
    names: BTreeMap<String, usize>,
}

impl Shared {
    /// The name of a constant with this type and value.
    fn add(&mut self, ty: &str, value: String) -> String {
        let next = self.names.len();
        let id = *self.names.entry(value).or_insert_with_key(|value| {
            writeln!(self.text, "static SHARED_{next}: {ty} = {value};").unwrap();
            next
        });
        format!("SHARED_{id}")
    }
}

pub(super) fn write(source: &mut String, platforms: &[Platform], floats: &[File]) {
    let mut shared = Shared::default();
    let all = sorted(platforms, floats);
    let [root, prelude] = ["faun", "prelude"].map(|n| platforms[0].file(n));
    assert!(all[0].len() <= 64);
    write_exports(source, &platforms[0].files, &all[0], [root, prelude]);
    let position = |name: &str| all[0].iter().position(|m| m.file.module == name);
    let fields = host_fields(platforms[0].file("host"), position);
    writeln!(
        source,
        "pub(crate) const HOST_FIELDS: &[(&str, usize, &str)] = &{fields:?};"
    )
    .unwrap();
    source.push_str("#[allow(clippy::unreadable_literal, reason = \"a set of modules\")]\n");
    source.push_str("pub(crate) static LIBRARIES: &[Library] = &[\n");
    for (platform, modules) in platforms.iter().zip(&all) {
        let imports: Vec<_> = modules.iter().map(|m| imports(m, root, modules)).collect();
        writeln!(source, "Library {{ name: {:?},", platform.name).unwrap();
        let parts = parts::write(
            source,
            &mut shared,
            &platform.files,
            modules,
            &imports,
            &fields,
        );
        let masks = masks(modules, position);
        source.push_str("modules: &[\n");
        for (i, module) in modules.iter().enumerate() {
            write_module(
                source,
                &mut shared,
                module,
                (masks[i], &parts[i]),
                &imports[i],
            );
        }
        source.push_str("] },\n");
    }
    writeln!(source, "];\n{}", shared.text).unwrap();
    write_names(source, &all[0], &masks(&all[0], position));
}

/// Each module with those that it uses, as a bit for each.
fn masks(modules: &[Module<'_>], position: impl Fn(&str) -> Option<usize>) -> Vec<u64> {
    let mut masks: Vec<u64> = Vec::new();
    for (i, module) in modules.iter().enumerate() {
        let earlier = module.needs.iter().filter_map(|n| position(n));
        masks.push(earlier.fold(1_u64 << i, |bits, n| bits | masks[n]));
    }
    masks
}

/// The packed module of each import, its name there and here, and whether its
/// constructors come with it.
fn imports<'a>(module: &'a Module<'_>, root: &File, modules: &[Module<'_>]) -> Imports<'a> {
    let file = module.file;
    let mut all = Vec::new();
    if module.is_missing() {
        return all;
    }
    for (from, names) in file.imports() {
        for item in names {
            let [name, local] = [item.exported, item.local].map(|n| n.text(&file.text));
            let from = match declaring(root, &from, name) {
                from if from == "format" => String::from("float_format"),
                from => from,
            };
            let Some(from) = modules.iter().position(|m| m.file.module == from) else {
                continue;
            };
            if !modules[from].global || !name.starts_with(char::is_uppercase) {
                all.push((from, name, local, item.constructors));
            }
        }
    }
    all
}

fn write_module(
    source: &mut String,
    shared: &mut Shared,
    module: &Module<'_>,
    (needs, parts): (u64, &Range<usize>),
    imports: &Imports<'_>,
) {
    let at = |byte| module.tokens.partition_point(|t| t.start < byte);
    let lambdas = module.lambdas.iter().map(|&(s, e, n)| (at(s), at(e), n));
    let lambdas: Vec<_> = lambdas.collect();
    writeln!(
        source,
        "Module {{ name: {:?}, global: {}, types: &{:?}, host: {}, constructors: &{:?}, \
        needs: {needs}, imports: &{imports:?}, sets: &{:?}, \
        missing: {}, source: {}, lambdas: {}, tokens: {}, outline: {}, parts: {parts:?} }},",
        module.file.module,
        module.global,
        module.names,
        HOSTS.contains(&module.file.module.as_str()),
        module.constructors().collect::<Vec<_>>(),
        module.sets,
        module.is_missing(),
        shared.add("&str", format!("{:?}", module.source)),
        shared.add("&[(u32, u32, u16)]", format!("&{lambdas:?}")),
        shared.add("&[Token]", tokens(&module.tokens)),
        shared.add("&[Token]", tokens(&module.outline)),
    )
    .unwrap();
}

/// The fields of `Host`, with the module and the name of the type of each. One
/// method is in a module too.
fn host_fields(host: &File, position: impl Fn(&str) -> Option<usize>) -> Vec<(&str, usize, &str)> {
    let tree = &host.ast.tree;
    let mut fields = Vec::new();
    for item in &host.ast.items {
        let Item::Data(d) = item else { continue };
        let ast::DataRepresentation::Wrapper(id) = d.representation else {
            continue;
        };
        let Type::Record { fields: all, .. } = tree[id] else {
            continue;
        };
        for field in &tree[all] {
            let Type::Named { name, .. } = tree[field.ty] else {
                continue;
            };
            let name = name.text(&host.text);
            let exposes =
                |names: &[Exposure]| names.iter().any(|e| e.exported.text(&host.text) == name);
            let module = host.imports().find(|i| exposes(i.1));
            if let Some(module) = module.and_then(|m| position(&m.0)) {
                fields.push((field.name.text(&host.text), module, name));
            }
        }
    }
    if let Some(module) = position("environment") {
        fields.push(("environment!", module, "read_environment!"));
    }
    fields
}

fn tokens(tokens: &[Token]) -> String {
    let mut out = String::from("&[");
    for Token { kind, start, end } in tokens {
        let token = format_args!("kind: Kind::{kind:?}, start: {start}, end: {end}");
        writeln!(out, "Token {{ {token} }},").unwrap();
    }
    out.push(']');
    out
}

fn write_names(source: &mut String, modules: &[Module<'_>], masks: &[u64]) {
    // Matching bytes needs no comparison with every name.
    source.push_str("#[allow(clippy::unreadable_literal, reason = \"a set of modules\")]\n");
    source.push_str("pub(crate) const fn module(name: &str) -> u64 { match name.as_bytes() {\n");
    for (i, module) in modules.iter().enumerate().filter(|m| m.1.global) {
        let names = module.names.iter().copied().chain(module.constructors());
        let names: Vec<_> = names.map(|name| format!("b{name:?}")).collect();
        writeln!(source, "{} => {},", names.join(" | "), masks[i]).unwrap();
    }
    source.push_str("_ => 0 } }\n");
}
