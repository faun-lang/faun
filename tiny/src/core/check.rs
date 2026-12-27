// Allocate a signature on the first call, before visiting the callee.
// Recursive calls constrain those same variables, even across files.
use super::{Bin, Expr, Fun, Module};
use std::collections::HashMap;

pub(super) const INT: usize = 0;
pub(super) const BOOL: usize = 1;
pub(super) const RANGE: usize = 2;
pub(super) const ITEMS: usize = 3;
pub(super) const DATA: usize = 4;
type Source = (usize, usize);

struct Check<'a> {
    names: HashMap<&'a str, (Source, usize, Option<usize>)>,
    queue: Vec<(Source, usize)>, // result variable, followed by parameters
    types: Types,
}

pub(crate) fn check(modules: &mut [Module<'_>]) -> Result<Vec<Source>, String> {
    let mut c = Check {
        names: HashMap::with_capacity(modules.iter().map(|m| m.funs.len()).sum()),
        queue: vec![],
        types: Types::new(),
    };
    for (m, module) in modules.iter().enumerate() {
        for (i, f) in module.funs.iter().enumerate() {
            if c.names
                .insert(f.name, ((m, i), f.params.len(), None))
                .is_some()
            {
                return Err(format!("duplicate definition of {}", f.name));
            }
        }
    }
    c.demand("main!", 1)?;
    let mut i = 0;
    while i < c.queue.len() {
        let ((file, index), result) = c.queue[i];
        let module = &mut modules[file];
        let f = &mut module.funs[index];
        if i == 0 {
            entry(&module.exprs, f)?;
            c.types.unify(result, INT)?;
        }
        for (j, param) in f.params.iter().enumerate() {
            if f.params[..j].contains(param) {
                return Err(format!("duplicate parameter {param}"));
            }
        }
        let ty = c
            .expr(&mut module.exprs, f.body, f, result)
            .map_err(|e| format!("{}: {e}", f.name))?;
        c.types.unify(result, ty)?;
        if i == 0 {
            f.params.clear();
        }
        i += 1;
    }
    Ok(c.queue.into_iter().map(|s| s.0).collect())
}

fn entry(nodes: &[Expr<'_>], f: &mut Fun<'_>) -> Result<(), String> {
    let Expr::Exit(host, value, wrap) = nodes[f.body] else {
        return Err("expected exit!".into());
    };
    if host != f.params[0] || (!wrap && !matches!(nodes[value], Expr::Num(0..=255))) {
        return Err("expected host.exit!(byte) or host.exit!(U8.wrap(number))".into());
    }
    f.body = value;
    Ok(())
}

impl Check<'_> {
    fn demand(&mut self, name: &str, args: usize) -> Result<usize, String> {
        let Some(&mut (source, arity, ref mut seen)) = self.names.get_mut(name) else {
            return Err(format!("unknown function {name}"));
        };
        if args != arity {
            return Err(format!("{name} expects {arity} arguments"));
        }
        Ok(*seen.get_or_insert_with(|| {
            let result = self.types.fresh(arity);
            self.queue.push((source, result));
            self.queue.len() - 1
        }))
    }

    fn expr(
        &mut self,
        nodes: &mut [Expr<'_>],
        id: usize,
        f: &Fun<'_>,
        ret: usize,
    ) -> Result<usize, String> {
        match nodes[id] {
            Expr::Num(_) => Ok(INT),
            Expr::Bool(_) => Ok(BOOL),
            Expr::Argc(h) if f.name == "main!" && h == f.params[0] => Ok(INT),
            Expr::Name(name) if f.name != "main!" => {
                let i = f
                    .params
                    .iter()
                    .position(|p| *p == name)
                    .ok_or_else(|| format!("unknown parameter {name}"))?;
                nodes[id] = Expr::Param(i);
                Ok(ret + 1 + i)
            }
            Expr::Binary(op, left, right) => {
                let a = self.expr(nodes, left, f, ret)?;
                let b = self.expr(nodes, right, f, ret)?;
                self.types.binary(op, a, b)
            }
            Expr::If(test, yes, no) => {
                let cond = self.expr(nodes, test, f, ret)?;
                self.types.unify(cond, BOOL)?;
                let a = self.expr(nodes, yes, f, ret)?;
                let b = self.expr(nodes, no, f, ret)?;
                self.types.unify(a, b)?;
                Ok(a)
            }
            Expr::Call(name, ref mut args) if name != "main!" && !f.params.contains(&name) => {
                let target = self.demand(name, args.len())?;
                let result = self.queue[target].1;
                let args = std::mem::take(args);
                for (i, &arg) in args.iter().enumerate() {
                    let ty = self.expr(nodes, arg, f, ret)?;
                    self.types.unify(ty, result + 1 + i)?;
                }
                nodes[id] = Expr::Resolved(target, args);
                Ok(result)
            }
            _ => Err("invalid host or function use".into()),
        }
    }
}

pub(super) struct Types(Vec<usize>);
impl Types {
    pub(super) fn new() -> Self {
        Self(vec![INT, BOOL, RANGE, ITEMS, DATA])
    }
    pub(super) fn fresh(&mut self, arity: usize) -> usize {
        let result = self.0.len();
        self.0.extend(result..=result + arity);
        result
    }
    pub(super) fn root(&mut self, mut t: usize) -> usize {
        while self.0[t] != t {
            self.0[t] = self.0[self.0[t]];
            t = self.0[t];
        }
        t
    }

    pub(super) fn unify(&mut self, a: usize, b: usize) -> Result<(), String> {
        let a = self.root(a);
        let b = self.root(b);
        if a != b && a.max(b) == DATA {
            return Err("incompatible recursive type".into());
        }
        if a != b && (RANGE..=ITEMS).contains(&a.max(b)) {
            return Err("incompatible list types".into());
        }
        if a != b && a.max(b) == BOOL {
            return Err("cannot mix Bool and integer".into());
        }
        self.0[a.max(b)] = a.min(b);
        Ok(())
    }

    pub(super) fn binary(&mut self, op: Bin, a: usize, b: usize) -> Result<usize, String> {
        self.unify(a, b)?;
        if (RANGE..=DATA).contains(&self.root(a)) {
            return Err("expected scalar operands".into());
        }
        if !matches!(op, Bin::Eq | Bin::Ne) {
            self.unify(a, INT)?;
        }
        Ok(if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            INT
        } else {
            BOOL
        })
    }
}
