//! Index library declarations once, while building tiny-core.
use crate::{peano, recipes, recognize};
use faun_syntax::ast::{Arrow, Clause, ExprId, Item, MethodItem, SignatureDecl, Tree, Type};
use faun_syntax::visit::{self, Visit};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

#[derive(Default)]
struct Definition {
    signature: Option<SignatureDecl>,
    clauses: Vec<Clause>,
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
    let signature = sig.map_or("", |s| s.span.text(text));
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
        .or_else(|| recipes::classify(owner, name, text, tree, clauses));
        (op, recipes::compile(owner, text, tree, clauses, sig))
    };
    let op = op.map_or_else(|| "None".to_owned(), |op| format!("Some(Op::{op:?})"));
    format!(
        "signature:{signature:?}, arity:{arity}, pure:{pure}, callbacks:{callbacks}, \
             clauses:{}, cost:{}, op:{op}, body:&{body:?}",
        clauses.len(),
        cost.0
    )
}

fn collect<'a>(
    text: &'a str,
    module: &'a str,
    ast: &'a faun_syntax::Module,
    rows: &mut Vec<(String, String, String)>,
) {
    let mut defs = BTreeMap::<_, Definition>::new();
    let mut add = |owner: &'a str, item| match item {
        MethodItem::Signature(s) => {
            defs.entry((owner, s.name.text(text)))
                .or_default()
                .signature = Some(s)
        }
        MethodItem::Clause(c) => defs
            .entry((owner, c.name.text(text)))
            .or_default()
            .clauses
            .push(c),
        _ => (),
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
        rows.push((
            format!("{owner}.{name}"),
            module.to_owned(),
            fields(owner, name, text, &ast.tree, def),
        ));
    }
}

pub fn generate() {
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
    rows.sort_unstable();
    for group in rows.chunk_by_mut(|a, b| a.0 == b.0) {
        if group.len() > 1 {
            for (key, module, _) in group {
                *key = format!("{module}.{key}");
            }
        }
    }
    rows.sort_unstable();
    assert!(rows.windows(2).all(|w| w[0].0 < w[1].0));
    let mut source = String::from(
        r"
#[derive(Debug)]
pub struct Entry {
    pub key: &'static str,
    pub signature: &'static str,
    pub op: Option<Op>,
    pub body: &'static [Step],
    pub arity: usize,
    pub clauses: u16,
    pub cost: u16,
    pub callbacks: u8,
    pub pure: bool,
}
pub static STANDARD: &[Entry] = &[
",
    );
    for (key, _, fields) in rows {
        source.push_str(&format!("Entry {{ key:{key:?}, {fields} }},\n"));
    }
    source.push_str("];\n");
    fs::write(
        PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("standard.rs"),
        source,
    )
    .unwrap();
}
