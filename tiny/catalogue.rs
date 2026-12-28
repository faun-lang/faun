//! Index library declarations once, while building tiny-core.

#![expect(
    clippy::too_many_lines,
    reason = "functions here predate the limits and are still to split"
)]

use crate::{facts::hash, intrinsics::Rules};
use faun_syntax::ast::{Arrow, Clause, ExprId, Item, MethodItem, Name, SignatureDecl, Tree, Type};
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

struct Row {
    key: String,
    module: String,
    signature: String,
    fields: String,
    lambdas: Spans,
    source: String,
}

#[derive(Default)]
struct Cost {
    expressions: usize,
    lambdas: Spans,
}

impl Visit for Cost {
    fn expr(&mut self, tree: &Tree, id: ExprId) {
        self.expressions += 1;
        if let faun_syntax::ast::ExprKind::Lambda(params, _) = tree[id].kind {
            let span = tree[id].span;
            self.lambdas.push((span.start, span.end, params.len()));
        }
        visit::walk_expr(self, tree, id);
    }
}

fn facts(owner: &str, name: &str, tree: &Tree, def: &Definition, rules: &Rules) -> (String, Spans) {
    let sig = def.signature;
    let clauses = def.clauses.as_slice();
    let pure = sig.map_or_else(|| !name.ends_with('!'), |s| s.ty.arrow() == Arrow::Pure);
    let params = sig.map_or(&[][..], |s| &tree[s.ty.parameters]);
    let callbacks = params
        .iter()
        .filter(|&&id| matches!(tree[id], Type::Function { .. }))
        .count();
    let arity = clauses.first().map_or(params.len(), |c| c.patterns.len());
    let matched = clauses.first().is_some_and(|c| {
        tree[c.patterns].iter().any(|&p| {
            matches!(
                tree[p],
                faun_syntax::ast::Pattern::List { .. }
                    | faun_syntax::ast::Pattern::Number { .. }
                    | faun_syntax::ast::Pattern::Constructor { .. }
            )
        })
    });
    let mut cost = Cost::default();
    let mut offset = 0;
    for clause in clauses {
        assert_eq!(clause.patterns.len(), arity);
        let first = cost.lambdas.len();
        cost.clause(tree, clause);
        // The packed source separates adjacent clauses by one newline.
        let start = clause.span.start;
        for (a, b, _) in &mut cost.lambdas[first..] {
            *a = *a - start + offset;
            *b = *b - start + offset;
        }
        offset += clause.span.end - start + 1;
    }
    cost.lambdas.sort_unstable();
    let op = rules.ops.get(&(owner, name));
    let op = op.map_or_else(|| "None".to_owned(), |op| format!("Some(Op::{op:?})"));
    let metadata = format!(
        "arity:{arity}, pure:{pure}, callbacks:{callbacks}, \
             clauses:{}, cost:{}, op:{op}, matched:{matched}",
        clauses.len(),
        cost.expressions
    );
    (metadata, cost.lambdas)
}

fn collect<'a>(
    file: &'a File,
    rules: &mut Rules<'a>,
    pending: &mut Vec<(&'a File, &'a str, &'a str, Definition)>,
) {
    let File {
        module,
        text,
        ast,
        tokens,
    } = file;
    let mut defs = BTreeMap::<_, Definition>::new();
    let mut add = |owner: &'a str, item| {
        let key = |n: Name| (owner, n.text(text));
        match item {
            MethodItem::Signature(s) => defs.entry(key(s.name)).or_default().signature = Some(s),
            MethodItem::Clause(c) => defs.entry(key(c.name)).or_default().clauses.push(c),
            _ => (),
        }
    };
    for &item in &ast.items {
        match item {
            Item::Signature(s) => add(module, MethodItem::Signature(s)),
            Item::Clause(c) => add(module, MethodItem::Clause(c)),
            Item::Data(d) => {
                for &m in &ast.tree[d.methods] {
                    add(d.name.text(text), m);
                }
            }
            _ => (),
        }
    }
    for ((owner, name), def) in defs {
        let owner = rules.role(owner);
        let clauses = def.clauses.as_slice();
        let body = clauses.iter().map(|c| {
            let at = |offset| tokens.partition_point(|t| t.start < offset);
            tokens[at(c.span.start)..at(c.span.end)]
                .iter()
                .map(|t| (t.kind, t.text(text)))
                .collect()
        });
        rules.add(owner, name, body);
        pending.push((file, owner, name, def));
    }
}

// These modules supply the representations understood by the native ABI.
// Keep the spelling from each declaration for the generated Rust constants.
fn roles<'a>(
    prelude: &File,
    module: &str,
    text: &'a str,
    ast: &'a faun_syntax::Module,
    rules: &mut Rules<'a>,
) {
    use faun_syntax::ast::DataRepresentation::Wrapper;
    let (role, tags): (_, &[(&str, usize)]) = match module {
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
        _ => return,
    };
    let imported = prelude.ast.items.iter().find_map(|item| {
        let Item::Import(import) = item else {
            return None;
        };
        let tree = &prelude.ast.tree;
        let faun_syntax::ast::Imported::Names(names) = import.imported else {
            return None;
        };
        (tree[import.path].last()?.text(&prelude.text) == module).then_some(&tree[names])
    });
    let tree = &ast.tree;
    for item in &ast.items {
        let Item::Data(d) = item else { continue };
        if role != "Host"
            && !imported.is_some_and(|names| {
                names
                    .iter()
                    .any(|n| n.exported.text(&prelude.text) == d.name.text(text))
            })
        {
            continue;
        }
        let constructors = &tree[d.constructors()];
        if !constructors
            .iter()
            .map(|c| c.fields.len())
            .eq(tags.iter().map(|t| t.1))
        {
            continue;
        }
        if role == "Host" {
            let Wrapper(id) = d.representation else {
                continue;
            };
            let Type::Record { fields, .. } = tree[id] else {
                continue;
            };
            for (field, role) in [("stdin", "Stdin"), ("stdout", "Stdout")] {
                let f = tree[fields]
                    .iter()
                    .find(|f| f.name.text(text) == field)
                    .unwrap();
                let Type::Named { name, .. } = tree[f.ty] else {
                    continue;
                };
                rules.types.insert(role, name.text(text));
            }
        }
        assert!(
            rules.types.insert(role, d.name.text(text)).is_none(),
            "ambiguous {role} representation"
        );
        for (c, &(tag, _)) in constructors.iter().zip(tags) {
            rules.types.insert(tag, c.name.text(text));
        }
    }
}

pub(crate) fn generate() {
    println!("cargo:rerun-if-changed=../library");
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
    let prelude = files
        .iter()
        .find(|f| f.module == "prelude")
        .expect("library prelude");
    let mut rules = Rules::default();
    for file in &files {
        roles(prelude, &file.module, &file.text, &file.ast, &mut rules);
    }
    let mut pending = vec![];
    for file in &files {
        collect(file, &mut rules, &mut pending);
    }
    rules.analyze();
    let mut rows = Vec::new();
    for (file, owner, name, def) in pending {
        let (fields, lambdas) = facts(owner, name, &file.ast.tree, &def, &rules);
        rows.push(Row {
            key: format!(
                "{}.{name}",
                rules.types.get(owner).copied().unwrap_or(owner)
            ),
            module: file.module.clone(),
            signature: def
                .signature
                .map_or("", |s| s.span.text(&file.text))
                .to_owned(),
            source: def
                .clauses
                .iter()
                .map(|c| c.span.text(&file.text))
                .collect::<Vec<_>>()
                .join("\n"),
            fields,
            lambdas,
        });
    }
    // Several modules define their own private Label type.
    rows.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    for group in rows.chunk_by_mut(|a, b| a.key == b.key) {
        if group.len() > 1 {
            for row in group {
                row.key = format!("{}.{}", row.module, row.key);
            }
        }
    }
    rows.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    assert!(rows.windows(2).all(|w| w[0].key < w[1].key));
    let mut source = HEADER.to_owned();
    // Keep lookup keys together and all three tables free of relocations.
    let mut text = String::new();
    let mut keys = String::new();
    let mut spans = Vec::new();
    // Each slot has the number of a definition, counting from one.
    let mut slots = vec![0; (2 * rows.len()).next_power_of_two()];
    let last = slots.len() - 1;
    for (i, row) in rows.into_iter().enumerate() {
        let (owner, name) = row.key.rsplit_once('.').unwrap();
        // The top bits depend on every letter.
        let mut slot = usize::try_from(hash(owner, name) >> 16).unwrap() & last;
        while slots[slot] != 0 {
            slot = (slot + 1) & last;
        }
        slots[slot] = i + 1;
        let first = spans.len();
        spans.extend(row.lambdas);
        let end = spans.len();
        let key = keys.len();
        let (start, name_len, signature_len) = (text.len(), row.key.len(), row.signature.len());
        let (module_len, source_len) = (row.module.len(), row.source.len());
        writeln!(
            source,
            "Entry {{ lambdas:{first}..{end}, key:{key}, start:0x{start:04x}, name_len:{name_len}, signature_len:{signature_len}, module_len:{module_len}, source_len:{source_len}, {} }},",
            row.fields
        )
        .unwrap();
        keys.push_str(&row.key);
        text.push_str(&row.signature);
        text.push_str(&row.module);
        text.push_str(&row.source);
    }
    writeln!(source, "];\nconst TEXT: &str = {text:?};").unwrap();
    writeln!(source, "const KEYS: &str = {keys:?};").unwrap();
    writeln!(source, "static SLOTS: [u16; {}] = {slots:?};", slots.len()).unwrap();
    writeln!(source, "const SPANS: &[(u16,u16,u8)] = &{spans:?};").unwrap();
    source.push_str("pub(crate) mod ty {\n");
    for role in [
        "Nat", "Succ", "List", "Int", "U8", "U16", "U32", "U64", "F64", "Bool", "True", "False",
        "Result", "Ok", "Error", "Host", "Stdout", "Stdin", "Str",
    ] {
        writeln!(
            source,
            "pub(crate) const {}: &str = {:?};",
            role.to_uppercase(),
            rules.types[role]
        )
        .unwrap();
    }
    source.push_str("}\n");
    let output = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("standard.rs");
    fs::write(output, source).unwrap();
}

const HEADER: &str = r"
#[derive(Debug)]
pub(crate) struct Entry {
    start: u32,
    key: u32,
    name_len: u16,
    signature_len: u16,
    module_len: u16,
    source_len: u16,
    pub(crate) op: Option<Op>,
    pub(crate) matched:bool,
    lambdas: std::ops::Range<u16>,
    pub(crate) arity: u8,
    pub(crate) clauses: u16,
    pub(crate) cost: u16,
    pub(crate) callbacks: u8,
    pub(crate) pure: bool,
}
impl Entry {
    pub(crate) fn key(&self) -> &'static str {
        let i = crate::wide(self.key);
        &KEYS[i..i + usize::from(self.name_len)]
    }
    pub(crate) fn lambdas(&self) -> &'static [(u16,u16,u8)] {
        &SPANS[usize::from(self.lambdas.start)..usize::from(self.lambdas.end)]
    }
    pub(crate) fn signature(&self) -> &'static str {
        let i = crate::wide(self.start);
        &TEXT[i..i + usize::from(self.signature_len)]
    }
}
pub(crate) static STANDARD: &[Entry] = &[
";
