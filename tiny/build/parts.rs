//! Split each packed module into definitions, so that the compiler reads only those
//! that a program can reach by their names.
use super::{File, Module, Shared};
use crate::hash::hash;
use faun_syntax::{
    Span,
    ast::{Constraint, DataDecl, Item, MethodItem, Name, SignatureDecl},
    lex::Kind,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
};

/// The methods that the compiler calls for operators, interpolation and `Map` keys.
/// A type always comes with them.
const IMPLIED: &[&str] = &[
    "equals",
    "compare",
    "hash_into",
    "write_u64",
    "write_bytes",
    "inspect",
    "add",
    "sub",
    "mul",
    "div",
    "mod",
    "xor",
    "or",
    "and",
    "not",
    "neg",
];

/// A word in a definition, and whether a dot comes before it.
type Word<'a> = (bool, &'a str);

/// A function with its signature, or a type without its methods, which follow it.
struct Part<'a> {
    /// Its name, or those of a type and its constructors.
    names: Vec<&'a str>,
    words: BTreeSet<Word<'a>>,
    /// Where its source and its tokens in the outline are.
    span: Range<u32>,
    outline: Range<usize>,
    /// The type that a method belongs to.
    owner: Option<usize>,
    /// The part after the last method of a type, or after this one.
    next: usize,
    /// Where its lambdas are among those of the module.
    lambdas: Range<usize>,
}

impl<'a> Part<'a> {
    fn new(module: &'a Module<'_>, names: Vec<&'a str>, start: u32, end: u32) -> Self {
        let first = module.tokens.partition_point(|t| t.start < start);
        let tokens = module.tokens[first..].windows(2).enumerate();
        let words = tokens.take_while(|(_, t)| t[0].start < end);
        let words = words.filter_map(|(i, t)| {
            let name = matches!(t[0].kind, Kind::Ident | Kind::EffectIdent | Kind::TypeIdent);
            // Not a field in `{size: 1}`, nor a new variable.
            let new = matches!(t[1].kind, Kind::Colon | Kind::Eq);
            let dotted = i > 0 && module.tokens[first + i - 1].kind == Kind::Dot;
            (name && !new).then(|| (dotted, t[0].text(&module.source)))
        });
        let at = |byte| module.outline.partition_point(|t| t.start < byte);
        let lambda = |byte| module.lambdas.partition_point(|l| l.0 < byte);
        Self {
            names,
            words: words.collect(),
            span: start..end,
            outline: at(start)..at(end),
            owner: None,
            next: 0,
            lambdas: lambda(start)..lambda(end),
        }
    }
}

/// Join each signature and the clauses after it.
fn functions<'a>(
    module: &'a Module<'_>,
    owner: Option<usize>,
    items: impl Iterator<Item = (Name, Span)>,
    all: &mut Vec<Part<'a>>,
) {
    let first = all.len();
    for (name, span) in items {
        let name = name.text(&module.source);
        let continues = all.len() > first && all[all.len() - 1].names == [name];
        let before = if continues { all.pop() } else { None };
        let start = before.map_or(span.start, |p| p.span.start);
        let next = all.len() + 1;
        let part = Part::new(module, vec![name], start, span.end);
        all.push(Part {
            owner,
            next,
            ..part
        });
    }
}

fn add_type<'a>(module: &'a Module<'_>, d: &DataDecl, all: &mut Vec<Part<'a>>) {
    let tree = &module.ast.tree;
    let mut names = vec![d.name.text(&module.source)];
    let constructors = tree[d.constructors()].iter();
    names.extend(constructors.map(|c| c.name.text(&module.source)));
    // The compiler gives `compare` its result.
    names.extend((names[0] == "Order").then_some(""));
    let methods = tree[d.methods].iter().filter_map(|m| match m {
        MethodItem::Signature(s) => Some((s.name, s.span)),
        MethodItem::Clause(c) => Some((c.name, c.span)),
        _ => None,
    });
    let methods: Vec<_> = methods.collect();
    let end = methods.first().map_or(d.span.end, |m| m.1.start);
    let owner = all.len();
    let mut part = Part::new(module, names, d.span.start, end);
    // Without `.(`, which only comes with a method.
    part.outline.end -= if methods.is_empty() { 0 } else { 2 };
    all.push(part);
    functions(module, Some(owner), methods.into_iter(), all);
    all[owner].next = all.len();
}

/// The parts of a module, in the order of its source.
fn parts<'a>(module: &'a Module<'_>, all: &mut Vec<Part<'a>>) {
    let mut items = module.ast.items.iter().peekable();
    while let Some(item) = items.next() {
        if let Item::Data(d) = item {
            add_type(module, d, all);
            continue;
        }
        let function = |item: &Item| match item {
            Item::Signature(s) => Some((s.name, s.span)),
            Item::Clause(c) => Some((c.name, c.span)),
            Item::Alias(a) => Some((a.name, a.span)),
            _ => None,
        };
        let more = std::iter::from_fn(|| function(items.peek()?).inspect(|_| _ = items.next()));
        functions(module, None, function(item).into_iter().chain(more), all);
    }
}

/// The methods that the constraints of each function name, such as `close!` for
/// `close_after!`. The function can call them without a mention in the program.
fn required(files: &[File]) -> BTreeMap<&str, BTreeSet<&str>> {
    let mut all = BTreeMap::<_, BTreeSet<_>>::new();
    for file in files {
        let tree = &file.ast.tree;
        let mut add = |s: &SignatureDecl| {
            for c in &tree[s.constraints] {
                if let Constraint::Member { member, .. } = c {
                    let members = all.entry(s.name.text(&file.text)).or_default();
                    members.insert(member.text(&file.text));
                }
            }
        };
        for item in &file.ast.items {
            match item {
                Item::Signature(s) => add(s),
                Item::Data(d) => {
                    for m in &tree[d.methods] {
                        if let MethodItem::Signature(s) = m {
                            add(s);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    all
}

/// All parts, and the names that lead to them: those of types and methods, those of
/// functions with constraints, and the fields of `Host`.
struct Graph<'a> {
    all: Vec<Part<'a>>,
    /// Where the parts of each module are.
    ranges: Vec<Range<usize>>,
    names: Vec<&'a str>,
    /// What a name needs besides the parts with that name.
    required: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

/// A field of `Host`, and the module and the name of what it gives.
type Field<'a> = (&'a str, usize, &'a str);

/// The module of each import, its name there and here, and whether the constructors of a
/// type come with it.
pub(super) type Imports<'a> = Vec<(usize, &'a str, &'a str, bool)>;

impl<'a> Graph<'a> {
    fn new(files: &'a [File], modules: &'a [Module<'_>], fields: &[Field<'a>]) -> Self {
        let mut all = Vec::new();
        let ranges = modules.iter().map(|module| {
            let start = all.len();
            parts(module, &mut all);
            start..all.len()
        });
        let ranges: Vec<_> = ranges.collect();
        let mut names: BTreeSet<_> = all.iter().flat_map(|p| &p.names).copied().collect();
        names.insert("");
        let mut required = required(files);
        // The private binary32 helpers are loaded after their type. Include
        // the methods they call when deciding which parts of F32 to keep.
        required.entry("of_f32").or_default().insert("to_bits");
        for (name, module) in [
            ("exp", "float_exp32"),
            ("tanh", "float_exp32"),
            ("log", "float_log32"),
        ] {
            let Some(index) = modules.iter().position(|m| m.file.module == module) else {
                continue;
            };
            for part in &all[ranges[index].clone()] {
                let used = part
                    .words
                    .iter()
                    .filter_map(|&(dot, word)| dot.then_some(word));
                required.entry(name).or_default().extend(used);
            }
        }
        for &(field, _, name) in fields {
            required.entry(field).or_default().insert(name);
        }
        required.retain(|_, used| used.iter().any(|name| names.contains(name)));
        names.extend(required.keys());
        Self {
            all,
            ranges,
            names: names.into_iter().collect(),
            required,
        }
    }

    fn name(&self, name: &str) -> Option<usize> {
        self.names.binary_search(&name).ok()
    }

    /// The parts of a module that a word there can mean, apart from any method.
    fn own(&self, module: usize, owner: Option<usize>, word: &str) -> Vec<usize> {
        let parts = self.ranges[module].clone();
        let visible = |part: &Part<'_>| part.owner.is_none() || part.owner == owner;
        let named = |part: &Part<'_>| part.names.contains(&word);
        parts
            .filter(|&i| visible(&self.all[i]) && named(&self.all[i]))
            .collect()
    }

    /// The part that an import gives a name, from the module that declares it.
    fn imported(&self, all: &[Imports<'_>], module: usize, word: &str) -> Vec<usize> {
        let Some(&(from, name, ..)) = all[module].iter().find(|i| i.2 == word) else {
            return Vec::new();
        };
        let own = self.own(from, None, name);
        if own.is_empty() {
            self.imported(all, from, name)
        } else {
            own
        }
    }

    /// The names that a word leads to, then the parts, which have the numbers after
    /// those of all names.
    fn resolve(
        &self,
        module: usize,
        owner: Option<usize>,
        imports: &[Imports<'_>],
        (dotted, word): Word<'_>,
    ) -> Vec<usize> {
        if dotted {
            return self.name(implied(word)).into_iter().collect();
        }
        let mut parts = self.own(module, owner, word);
        // A method can have the name of what the module imports.
        parts.extend(self.imported(imports, module, word));
        let other = parts.is_empty()
            && (word.starts_with(char::is_uppercase) || self.required.contains_key(word));
        let name = self.name(word).filter(|_| other);
        let parts = parts.into_iter().map(|i| self.names.len() + i);
        name.into_iter().chain(parts).collect()
    }

    /// What the name `i` leads to besides the parts with that name.
    fn others(&self, i: usize, fields: &[Field<'_>]) -> Vec<usize> {
        let name = self.names[i];
        let mut all = Vec::new();
        for used in self.required.get(name).into_iter().flatten() {
            all.extend(self.name(implied(used)));
        }
        for &(_, module, function) in fields.iter().filter(|f| f.0 == name) {
            let parts = self.own(module, None, function);
            all.extend(parts.into_iter().map(|i| self.names.len() + i));
        }
        all
    }
}

/// The name of a method, or none if its type always comes with it.
fn implied(name: &str) -> &str {
    if IMPLIED.contains(&name) { "" } else { name }
}

/// Lists of names and parts, one after another.
#[derive(Default)]
struct Uses(Vec<usize>);

impl Uses {
    fn add(&mut self, mut some: Vec<usize>) -> Range<usize> {
        let start = self.0.len();
        some.sort_unstable();
        some.dedup();
        // The name of the methods that always come with a type needs no mention.
        some.retain(|&u| u != 0);
        self.0.extend(some);
        start..self.0.len()
    }
}

/// Write the parts of all modules, and a table of the names that lead to them. Return
/// where the parts of each module are.
pub(super) fn write(
    source: &mut String,
    shared: &mut Shared,
    files: &[File],
    modules: &[Module<'_>],
    imports: &[Imports<'_>],
    fields: &[Field<'_>],
) -> Vec<Range<usize>> {
    let graph = Graph::new(files, modules, fields);
    let mut uses = Uses::default();
    let parts = parts_table(&graph, imports, &mut uses);
    let (names, owners) = names_table(&graph, fields, &mut uses);
    let slots = slots(&graph.names);
    for (field, ty, table) in [
        ("parts", "&[Part]", parts),
        ("names", "&[Name]", names),
        ("named", "&[(u16, u16)]", format!("&{owners:?}")),
        ("uses", "&[u16]", format!("&{:?}", uses.0)),
        ("slots", "&[u16]", format!("&{slots:?}")),
    ] {
        writeln!(source, "{field}: {},", shared.add(ty, table)).unwrap();
    }
    graph.ranges
}

fn parts_table(graph: &Graph<'_>, imports: &[Imports<'_>], uses: &mut Uses) -> String {
    let mut table = String::from("&[\n");
    for (module, range) in graph.ranges.iter().enumerate() {
        for i in range.clone() {
            let part = &graph.all[i];
            // The code of a type and of its methods can name its methods.
            let owner = part.owner.or_else(|| (part.next > i + 1).then_some(i));
            let words = part.words.iter();
            let named = words.flat_map(|&w| graph.resolve(module, owner, imports, w));
            let name = part.names[0];
            let name = part.owner.map_or(name, |_| implied(name));
            writeln!(
                table,
                "Part {{ name: {}, next: {}, uses: {:?}, outline: {:?}, \
                lambdas: {:?} }},",
                graph.name(name).unwrap(),
                part.next,
                uses.add(named.collect()),
                part.outline,
                part.lambdas,
            )
            .unwrap();
        }
    }
    table.push(']');
    table
}

/// The names, and the parts with each and their owners.
fn names_table(
    graph: &Graph<'_>,
    fields: &[Field<'_>],
    uses: &mut Uses,
) -> (String, Vec<(usize, usize)>) {
    let mut table = String::from("&[\n");
    let mut named = Vec::new();
    for (i, name) in graph.names.iter().enumerate() {
        let start = named.len();
        for (id, part) in graph.all.iter().enumerate() {
            // Only an import leads to a function.
            let function = part.owner.is_none() && name.starts_with(char::is_lowercase);
            if !function && part.names.contains(name) {
                named.push((id, part.owner.unwrap_or(id)));
            }
        }
        let uses = uses.add(graph.others(i, fields));
        writeln!(
            table,
            "Name {{ text: {name:?}, parts: {start}..{}, uses: {uses:?} }},",
            named.len(),
        )
        .unwrap();
    }
    table.push(']');
    (table, named)
}

/// The number of each name at its hash, or after it if that place is taken.
fn slots(names: &[&str]) -> Vec<usize> {
    let mut slots = vec![0; (names.len() * 4).next_power_of_two()];
    for (i, name) in names.iter().enumerate().skip(1) {
        let mut slot = usize::try_from(hash("", name) >> 16).unwrap() % slots.len();
        while slots[slot] != 0 {
            slot = (slot + 1) % slots.len();
        }
        slots[slot] = i;
    }
    slots
}
