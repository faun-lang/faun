//! Follow known values through checked, unoptimized Barb, starting at the entry.
//! Effects become operations in evaluation order. A write result cannot be inspected.

use crate::Op;
use ::barb::{Body, ConstId, ConstantView, CtorId, Expr, FnId, Program};
use std::{path::Path, rc::Rc};

#[derive(Clone)]
enum Value {
    Literal(ConstId),
    Constructed(CtorId, Rc<[Self]>),
    Ignored,
}

pub(crate) fn lower(path: &Path) -> Result<Vec<Op>, String> {
    let platform =
        faun_frontend::Platform::new("x86_64-linux").with_longest_list(Some((1 << 47) - 1));
    let p = faun_frontend::lower_to_barb(path, &platform).map_err(|e| e.to_string())?;
    let mut ops = Vec::new();
    let entry = p.function(p.entry()).body().ok_or("missing entry body")?;
    let mut lower = Lower {
        p: &p,
        ops: &mut ops,
        fuel: 65_536,
    };
    lower
        .body(entry, vec![], 64)
        .ok_or("unsupported Barb program")?;
    if !matches!(ops.last(), Some(Op::Exit(_))) {
        return Err("expected a constant exit status".into());
    }
    Ok(ops)
}

struct Lower<'a> {
    p: &'a Program,
    ops: &'a mut Vec<Op>,
    fuel: usize,
}

impl Lower<'_> {
    fn body(&mut self, body: Body, mut locals: Vec<Value>, depth: usize) -> Option<Value> {
        let depth = depth.checked_sub(1)?;
        let p = self.p;
        for id in p.expressions(body) {
            self.fuel = self.fuel.checked_sub(1)?;
            let args = |range| p.atoms(range).iter().map(|a| locals[a.0.index()].clone());
            let value = match p.expr(id) {
                Expr::Atom(a) => locals[a.0.index()].clone(),
                Expr::Static(id) => Value::Literal(id),
                Expr::Con(ctor, fields) => Value::Constructed(ctor, args(fields).collect()),
                Expr::Call(f, inputs) => self.call(f, args(inputs).collect(), depth)?,
                Expr::Match(a, arms) => {
                    let Value::Constructed(ctor, fields) = &locals[a.0.index()] else {
                        return None;
                    };
                    let arm = p.arms(arms).iter().find(|arm| arm.ctor == *ctor)?;
                    let mut inner = locals.clone();
                    inner.extend_from_slice(fields);
                    self.body(arm.body, inner, depth)?
                }
            };
            if matches!(self.ops.last(), Some(Op::Exit(_))) {
                return Some(Value::Ignored);
            }
            locals.push(value);
        }
        locals.pop()
    }

    fn call(&mut self, id: FnId, args: Vec<Value>, depth: usize) -> Option<Value> {
        let p = self.p;
        let f = p.function(id);
        let name = p.name(f.name);
        match (f.in_library(), name, args.as_slice()) {
            (true, "Host.print!" | "Host.println!", [_, Value::Constructed(_, fields)]) => {
                let mut bytes = self.bytes(fields.first()?)?;
                if name == "Host.println!" {
                    bytes.push(b'\n');
                }
                self.ops.push(Op::Write(bytes, true));
            }
            (true, "Stdout.write_some!", [_, bytes]) => {
                self.ops.push(Op::Write(self.bytes(bytes)?, false));
            }
            (true, "Host.exit!", [_, Value::Constructed(_, fields)]) => {
                let Value::Literal(n) = fields.first()? else {
                    return None;
                };
                let ConstantView::Natural(n) = p.constant(*n).view() else {
                    return None;
                };
                self.ops.push(Op::Exit(n.try_u64().ok()?.try_into().ok()?));
            }
            _ => return self.body(f.body()?, args, depth),
        }
        Some(Value::Ignored)
    }

    fn bytes(&self, value: &Value) -> Option<Vec<u8>> {
        let Value::Literal(id) = value else {
            return None;
        };
        let ConstantView::Spine(s) = self.p.constant(*id).view() else {
            return None;
        };
        s.to_bytes()
    }
}
