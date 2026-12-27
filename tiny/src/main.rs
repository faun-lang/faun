//! Compile a single main! with literal writes and a literal exit status.
mod driver;
mod elf;

use driver::Op;
use faun_syntax::ast::{ExprId, ExprKind, Item, Pattern, Statement, StringPart, Tree};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    driver::run(|path| {
        let source = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
        let module = faun_syntax::parse(&source).map_err(|e| format!("syntax error: {e:?}"))?;
        lower(&source, &module)
            .ok_or_else(|| "expected main! with literal writes and a final exit!(0..255)".into())
    })
}

fn lower(source: &str, module: &faun_syntax::Module) -> Option<Vec<Op>> {
    let [Item::Clause(main)] = module.items.as_slice() else {
        return None;
    };
    let t = &module.tree;
    let &[arg] = &t[main.patterns] else {
        return None;
    };
    let Pattern::Bind(host) = t[arg] else {
        return None;
    };
    if main.name.text(source) != "main!" || !main.results.guarded.is_empty() {
        return None;
    }
    let host = host.text(source);
    let body = main.results.otherwise?;
    let lines = match t[body].kind {
        ExprKind::Block(lines) => &t[lines],
        ExprKind::Paren(value) => &[Statement::Value(value)][..],
        _ => &[Statement::Value(body)][..],
    };
    let (Statement::Value(last), writes) = lines.split_last()? else {
        return None;
    };
    let mut ops = Vec::with_capacity(lines.len());
    for &line in writes {
        ops.push(write(t, line, source, host)?);
    }
    let (receiver, "exit!", &[status]) = method(t, *last, source)? else {
        return None;
    };
    let ExprKind::Number(n) = t[status].kind else {
        return None;
    };
    if !is_host(t, receiver, source, host) {
        return None;
    }
    ops.push(Op::Exit(n.text(source).parse().ok()?));
    Some(ops)
}

fn is_host(t: &Tree, id: ExprId, source: &str, host: &str) -> bool {
    matches!(t[id].kind, ExprKind::Name(name) if name.text(source) == host)
}

fn method<'a>(t: &'a Tree, id: ExprId, source: &'a str) -> Option<(ExprId, &'a str, &'a [ExprId])> {
    match t[id].kind {
        ExprKind::Method {
            receiver,
            name,
            arguments,
        } => Some((receiver, name.text(source), &t[arguments])),
        _ => None,
    }
}

fn write(t: &Tree, line: Statement, source: &str, host: &str) -> Option<Op> {
    let (receiver, name, literal) = match line {
        Statement::Value(id) => match method(t, id, source)? {
            (receiver, name @ ("print!" | "println!"), &[arg]) => (receiver, name, arg),
            _ => return None,
        },
        Statement::Binding { pattern, value } if matches!(t[pattern], Pattern::Wild(_)) => {
            let (stdout, name @ "write_some!", &[bytes]) = method(t, value, source)? else {
                return None;
            };
            let ExprKind::Member(receiver, field) = t[stdout].kind else {
                return None;
            };
            let (text, "to_utf8", []) = method(t, bytes, source)? else {
                return None;
            };
            if field.text(source) != "stdout" {
                return None;
            }
            (receiver, name, text)
        }
        _ => return None,
    };
    if !is_host(t, receiver, source, host) {
        return None;
    }
    let mut bytes = text(t, literal, source)?;
    if name == "println!" {
        bytes.push(b'\n');
    }
    Some(Op::Write(bytes, name != "write_some!"))
}

fn text(t: &Tree, literal: ExprId, source: &str) -> Option<Vec<u8>> {
    let ExprKind::String(parts) = t[literal].kind else {
        return None;
    };
    let mut bytes = Vec::new();
    for &part in &t[parts] {
        let StringPart::Text(span) = part else {
            return None;
        };
        let text = faun_syntax::literal::decode_text(span.text(source)).ok()?;
        bytes.extend_from_slice(text.as_bytes());
    }
    Some(bytes)
}
