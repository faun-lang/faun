//! Index library declarations once, while building tiny-core.
use crate::{peano, recipes, recognize};
use faun_syntax::ast::{Arrow, Clause, ExprId, Item, MethodItem, Name, SignatureDecl, Tree, Type};
use faun_syntax::visit::{self, Visit};
use std::{collections::BTreeMap, env, fmt::Write, fs, path::PathBuf};

#[derive(Default)]
struct Definition {
    signature: Option<SignatureDecl>,
    clauses: Vec<Clause>,
}

struct Row {
    key: String,
    module: String,
    signature: String,
    fields: String,
}

struct Cost(usize);

impl Visit for Cost {
    fn expr(&mut self, tree: &Tree, id: ExprId) {
        self.0 += 1;
        visit::walk_expr(self, tree, id);
    }
}

fn fields(owner: &str, name: &str, text: &str, tree: &Tree, def: Definition) -> String {
    let sig = def.signature;
    let clauses = def.clauses.as_slice();
    let pure = sig.map_or_else(|| !name.ends_with('!'), |s| s.ty.arrow() == Arrow::Pure);
    let params = sig.map_or(&[][..], |s| &tree[s.ty.parameters]);
    let callbacks = params
        .iter()
        .filter(|&&id| matches!(tree[id], Type::Function { .. }))
        .count();
    let arity = clauses.first().map_or(params.len(), |c| c.patterns.len());
    let mut cost = Cost(0);
    for clause in clauses {
        assert_eq!(clause.patterns.len(), arity);
        cost.clause(tree, clause);
    }
    let (op, body) = if clauses.is_empty() {
        (None, Vec::new())
    } else {
        let op = match owner {
            "List" => recognize::sequence(text, tree, clauses, None),
            "Nat" => peano::classify(text, tree, clauses, "Zero", "Succ", true),
            _ => None,
        }
        .or_else(|| recipes::primitive(owner, name));
        let body = if op.is_none() {
            recipes::compile(owner, text, tree, clauses, sig)
        } else {
            vec![]
        };
        (op, body)
    };
    let op = op.map_or_else(|| "None".to_owned(), |op| format!("Some(Op::{op:?})"));
    format!(
        "arity:{arity}, pure:{pure}, callbacks:{callbacks}, \
             clauses:{}, cost:{}, op:{op}, body:&{body:?}",
        clauses.len(),
        cost.0
    )
}

fn collect<'a>(text: &'a str, module: &'a str, ast: &'a faun_syntax::Module, rows: &mut Vec<Row>) {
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
        rows.push(Row {
            key: format!("{owner}.{name}"),
            module: module.to_owned(),
            signature: def.signature.map_or("", |s| s.span.text(text)).to_owned(),
            fields: fields(owner, name, text, &ast.tree, def),
        });
    }
}

pub(crate) fn generate() {
    println!("cargo:rerun-if-changed=../library");
    let mut rows = Vec::new();
    for dir in ["", "float", "targets/shared", "targets/x86_64-linux"] {
        for file in fs::read_dir(format!("../library/{dir}")).unwrap() {
            let path = file.unwrap().path();
            if !path.extension().is_some_and(|ext| ext == "fn") {
                continue;
            }
            let stem = path.file_stem().unwrap().to_str().unwrap();
            let module = if dir == "targets/shared" {
                format!("shared.{stem}")
            } else {
                stem.to_owned()
            };
            let text = fs::read_to_string(&path).unwrap();
            let ast =
                faun_syntax::parse(&text).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
            collect(&text, &module, &ast, &mut rows);
        }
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
    // Offsets avoid two dynamic relocations per definition.
    let mut text = String::new();
    for row in rows {
        let (start, name_len, signature_len) = (text.len(), row.key.len(), row.signature.len());
        writeln!(
            source,
            "Entry {{ start:{start}, name_len:{name_len}, signature_len:{signature_len}, {} }},",
            row.fields
        )
        .unwrap();
        text.push_str(&row.key);
        text.push_str(&row.signature);
    }
    writeln!(source, "];\nconst TEXT: &str = {text:?};").unwrap();
    let output = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("standard.rs");
    fs::write(output, source).unwrap();
}

const HEADER: &str = r"
#[derive(Debug)]
pub(crate) struct Entry {
    start: u32,
    name_len: u16,
    signature_len: u16,
    pub(crate) op: Option<Op>,
    pub(crate) body: &'static [Step],
    pub(crate) arity: usize,
    pub(crate) clauses: u16,
    pub(crate) cost: u16,
    pub(crate) callbacks: u8,
    pub(crate) pure: bool,
}
impl Entry {
    pub(crate) fn key(&self) -> &'static str {
        let i = usize::try_from(self.start).unwrap();
        &TEXT[i..i + usize::from(self.name_len)]
    }
    pub(crate) fn signature(&self) -> &'static str {
        let i = usize::try_from(self.start).unwrap() + usize::from(self.name_len);
        &TEXT[i..i + usize::from(self.signature_len)]
    }
}
pub(crate) static STANDARD: &[Entry] = &[
";
