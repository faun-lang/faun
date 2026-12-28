//! Index library declarations once, while building tiny-core.

use crate::{hash::hash, intrinsics::Rules};
use faun_syntax::ast::{
    Arrow, Clause, DataRepresentation, Exposure, ExprId, Imported, Item, MethodItem, Name, Pattern,
    SignatureDecl, Tree, Type,
};
use faun_syntax::visit::{self, Visit};
use std::{collections::BTreeMap, env, fmt::Write, fs, path::PathBuf};

#[derive(Default)]
struct Definition {
    signature: Option<SignatureDecl>,
    clauses: Vec<Clause>,
}

struct File {
    module: String,
    text: String,
    ast: faun_syntax::Module,
    tokens: Vec<faun_syntax::lex::Token>,
}

type Spans = Vec<(u32, u32, usize)>;

struct Row<'a> {
    key: String,
    file: &'a File,
    owner: &'a str,
    name: &'a str,
    def: Definition,
}

struct Cost<'a> {
    expressions: usize,
    lambdas: &'a mut Spans,
    original: u32,
    packed: u32,
}

impl Visit for Cost<'_> {
    fn expr(&mut self, tree: &Tree, id: ExprId) {
        self.expressions += 1;
        if let faun_syntax::ast::ExprKind::Lambda(params, _) = tree[id].kind {
            let span = tree[id].span;
            let at = |i| i - self.original + self.packed;
            self.lambdas
                .push((at(span.start), at(span.end), params.len()));
        }
        visit::walk_expr(self, tree, id);
    }
}

fn pack_body(row: &Row, text: &mut String, spans: &mut Spans, arity: usize) -> usize {
    let file = row.file;
    let body = text.len();
    let mut cost = Cost {
        expressions: 0,
        lambdas: spans,
        original: 0,
        packed: 0,
    };
    for clause in &row.def.clauses {
        if text.len() > body {
            text.push('\n');
        }
        cost.original = clause.span.start;
        cost.packed = u32::try_from(text.len() - body).unwrap();
        text.push_str(clause.span.text(&file.text));
        assert_eq!(clause.patterns.len(), arity);
        cost.clause(&file.ast.tree, clause);
    }
    cost.expressions
}

fn matches_head(tree: &Tree, clause: &Clause) -> bool {
    use Pattern::{Constructor, List, Number};
    tree[clause.patterns]
        .iter()
        .any(|&p| matches!(tree[p], List { .. } | Number { .. } | Constructor { .. }))
}

fn write_entry(
    row: &Row,
    rules: &Rules,
    source: &mut String,
    text: &mut String,
    keys: &mut String,
    spans: &mut Spans,
) {
    let file = row.file;
    let tree = &file.ast.tree;
    let sig = row.def.signature;
    let clauses = row.def.clauses.as_slice();
    let pure = sig.map_or_else(|| !row.name.ends_with('!'), |s| s.ty.arrow() == Arrow::Pure);
    let params = sig.map_or(&[][..], |s| &tree[s.ty.parameters]);
    let callbacks = params
        .iter()
        .filter(|&&id| matches!(tree[id], Type::Function { .. }))
        .count();
    let arity = clauses.first().map_or(params.len(), |c| c.patterns.len());
    let matched = clauses.first().is_some_and(|c| matches_head(tree, c));
    let start = text.len();
    let signature = sig.map_or("", |s| s.span.text(&file.text));
    text.push_str(signature);
    text.push_str(&file.module);
    let body = text.len();
    let first = spans.len();
    let expressions = pack_body(row, text, spans, arity);
    spans[first..].sort_unstable();
    let op = rules.ops.get(&(row.owner, row.name));
    let op = op.map_or_else(|| "None".to_owned(), |op| format!("Some(Op::{op})"));
    writeln!(
        source,
        "Entry {{ lambdas:{first}..{}, key:{}, start:0x{start:04x}, name_len:{}, \
        signature_len:{}, module_len:{}, source_len:{}, arity:{arity}, pure:{pure}, \
        callbacks:{callbacks}, clauses:{}, cost:{expressions}, op:{op}, matched:{matched} }},",
        spans.len(),
        keys.len(),
        row.key.len(),
        signature.len(),
        file.module.len(),
        text.len() - body,
        clauses.len()
    )
    .unwrap();
    keys.push_str(&row.key);
}

fn definitions<'a>(file: &'a File) -> BTreeMap<(&'a str, &'a str), Definition> {
    let text = &file.text;
    let mut defs = BTreeMap::<_, Definition>::new();
    let mut add = |owner: &'a str, item| {
        let key = |n: Name| (owner, n.text(text));
        match item {
            MethodItem::Signature(s) => defs.entry(key(s.name)).or_default().signature = Some(s),
            MethodItem::Clause(c) => defs.entry(key(c.name)).or_default().clauses.push(c),
            _ => (),
        }
    };
    for &item in &file.ast.items {
        match item {
            Item::Signature(s) => add(&file.module, MethodItem::Signature(s)),
            Item::Clause(c) => add(&file.module, MethodItem::Clause(c)),
            Item::Data(d) => {
                for &m in &file.ast.tree[d.methods] {
                    add(d.name.text(text), m);
                }
            }
            _ => (),
        }
    }
    defs
}

fn collect<'a>(file: &'a File, rules: &mut Rules<'a>, rows: &mut Vec<Row<'a>>) {
    let (text, tokens) = (&file.text, &file.tokens);
    for ((owner, name), def) in definitions(file) {
        let owner = rules.role(owner);
        if matches!(owner, "list" | "nat" | "u8" | "u16" | "u32" | "u64" | "str")
            || rules.types.contains_key(owner)
        {
            let at = |offset| tokens.partition_point(|t| t.start < offset);
            let clauses = def
                .clauses
                .iter()
                .map(|c| &tokens[at(c.span.start)..at(c.span.end)]);
            rules
                .bodies
                .insert((owner, name), (text, clauses.collect()));
        }
        let spelling = rules.types.get(owner).copied().unwrap_or(owner);
        rows.push(Row {
            key: format!("{spelling}.{name}"),
            file,
            owner,
            name,
            def,
        });
    }
}

type Tags = &'static [(&'static str, usize)];

fn representation(module: &str) -> Option<(&'static str, Tags)> {
    Some(match module {
        "nat" => ("Nat", &[("Zero", 0), ("Succ", 1)]),
        "int" => ("Int", &[("Pos", 1), ("NegSucc", 1)]),
        "list" => ("List", &[("Nil", 0), ("Cons", 2)]),
        "bool" => ("Bool", &[("False", 0), ("True", 0)]),
        "result" => ("Result", &[("Ok", 1), ("Error", 1)]),
        "u8" => ("U8", &[]),
        "u16" => ("U16", &[]),
        "u32" => ("U32", &[]),
        "u64" => ("U64", &[]),
        "f64" => ("F64", &[]),
        "str" => ("Str", &[]),
        "host" => ("Host", &[]),
        _ => return None,
    })
}

fn imported_names<'a>(prelude: &'a File, module: &str) -> &'a [Exposure] {
    let tree = &prelude.ast.tree;
    for item in &prelude.ast.items {
        if let Item::Import(import) = item
            && let Imported::Names(names) = import.imported
            && tree[import.path]
                .last()
                .is_some_and(|n| n.text(&prelude.text) == module)
        {
            return &tree[names];
        }
    }
    &[]
}

fn host_streams<'a>(file: &'a File, repr: DataRepresentation, rules: &mut Rules<'a>) -> Option<()> {
    let tree = &file.ast.tree;
    let DataRepresentation::Wrapper(id) = repr else {
        return None;
    };
    let Type::Record { fields, .. } = tree[id] else {
        return None;
    };
    for (field, role) in [("stdin", "Stdin"), ("stdout", "Stdout")] {
        let stream = tree[fields]
            .iter()
            .find(|f| f.name.text(&file.text) == field)
            .unwrap();
        if let Type::Named { name, .. } = tree[stream.ty] {
            rules.types.insert(role, name.text(&file.text));
        }
    }
    Some(())
}

// These modules supply the representations understood by the native ABI.
// Keep the spelling from each declaration for the generated Rust constants.
fn roles<'a>(prelude: &File, file: &'a File, rules: &mut Rules<'a>) {
    let (module, text, ast) = (file.module.as_str(), &file.text, &file.ast);
    let Some((role, tags)) = representation(module) else {
        return;
    };
    let imported = imported_names(prelude, module);
    let exported = |name| {
        imported
            .iter()
            .any(|n| n.exported.text(&prelude.text) == name)
    };
    let tree = &ast.tree;
    for item in &ast.items {
        let Item::Data(d) = item else { continue };
        let name = d.name.text(text);
        if role != "Host" && !exported(name) {
            continue;
        }
        let constructors = &tree[d.constructors()];
        let arities = constructors.iter().map(|c| c.fields.len());
        if !arities.eq(tags.iter().map(|t| t.1)) {
            continue;
        }
        if role == "Host" && host_streams(file, d.representation, rules).is_none() {
            continue;
        }
        assert!(
            rules.types.insert(role, name).is_none(),
            "ambiguous {role} representation"
        );
        for (c, &(tag, _)) in constructors.iter().zip(tags) {
            rules.types.insert(tag, c.name.text(text));
        }
    }
}

fn read_library() -> Vec<File> {
    let mut files = Vec::new();
    for dir in ["", "float", "targets/shared", "targets/x86_64-linux"] {
        for file in fs::read_dir(format!("../library/{dir}")).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_none_or(|ext| ext != "fn") {
                continue;
            }
            let stem = path.file_stem().unwrap().to_str().unwrap();
            let module = if dir == "targets/shared" {
                format!("shared.{stem}")
            } else {
                stem.to_owned()
            };
            let text = fs::read_to_string(&path).unwrap();
            let (ast, tokens) = faun_syntax::parse_with_tokens(&text)
                .unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
            files.push(File {
                module,
                text,
                ast,
                tokens,
            });
        }
    }
    files
}

fn qualify_duplicates(rows: &mut [Row]) {
    // Several modules define their own private Label type.
    rows.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    for group in rows.chunk_by_mut(|a, b| a.key == b.key) {
        if group.len() > 1 {
            for row in group {
                row.key = format!("{}.{}", row.file.module, row.key);
            }
        }
    }
    rows.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    assert!(rows.windows(2).all(|w| w[0].key < w[1].key));
}

fn operations(rules: &mut Rules) -> String {
    let variants = rules.analyze();
    let mut source = String::from(
        r#"#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "A changed library can omit any recognized operation")]
pub(crate) enum Op {
"#,
    );
    for op in variants {
        writeln!(source, "{op},").unwrap();
    }
    source.push_str(
        "}\nconst TRAVERSALS: &[(Op, Pattern, Pattern)] = { \
         use Kind::{Ident, CallParen, LBracket, RBracket, Comma, Wild, RParen, Arrow, Star, KwIf, KwThen, KwElse}; &[\n",
    );
    for (op, base, step) in &rules.traversals {
        writeln!(source, "(Op::{op}, &{base:?}, &{step:?}),").unwrap();
    }
    source.push_str("]};\n");
    source
}

fn entries(source: &mut String, rules: &Rules, rows: &[Row]) {
    source.push_str("pub(crate) static STANDARD: &[Entry] = &[\n");
    // Keep lookup keys together and all three tables free of relocations.
    let mut text = String::new();
    let mut keys = String::new();
    let mut spans = Vec::new();
    // Each slot has the number of a definition, counting from one.
    let mut slots = vec![0; (2 * rows.len()).next_power_of_two()];
    let last = slots.len() - 1;
    for (i, row) in rows.iter().enumerate() {
        let (owner, name) = row.key.rsplit_once('.').unwrap();
        // The top bits depend on every letter.
        let mut slot = usize::try_from(hash(owner, name) >> 16).unwrap() & last;
        while slots[slot] != 0 {
            slot = (slot + 1) & last;
        }
        slots[slot] = i + 1;
        write_entry(row, rules, source, &mut text, &mut keys, &mut spans);
    }
    writeln!(source, "];\nconst TEXT: &str = {text:?};").unwrap();
    writeln!(source, "const KEYS: &str = {keys:?};").unwrap();
    writeln!(source, "static SLOTS: [u16; {}] = {slots:?};", slots.len()).unwrap();
    writeln!(source, "const SPANS: &[(u16,u16,u8)] = &{spans:?};").unwrap();
}

pub(crate) fn generate() {
    println!("cargo:rerun-if-changed=../library");
    let files = read_library();
    let prelude = files
        .iter()
        .find(|f| f.module == "prelude")
        .expect("library prelude");
    let mut rules = Rules::default();
    for file in &files {
        roles(prelude, file, &mut rules);
    }
    let mut rows = Vec::new();
    for file in &files {
        collect(file, &mut rules, &mut rows);
    }
    qualify_duplicates(&mut rows);
    let mut source = operations(&mut rules);
    entries(&mut source, &rules, &rows);
    source.push_str("pub(crate) mod ty {\n");
    for role in [
        "Nat", "Succ", "List", "Int", "U8", "U16", "U32", "U64", "F64", "Bool", "True", "False",
        "Result", "Ok", "Error", "Host", "Stdout", "Stdin", "Str",
    ] {
        let constant = role.to_uppercase();
        let name = rules.types[role];
        writeln!(source, "pub(crate) const {constant}: &str = {name:?};").unwrap();
    }
    source.push_str("}\n");
    let output = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("standard.rs");
    fs::write(output, source).unwrap();
}
