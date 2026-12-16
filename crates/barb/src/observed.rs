//! A field carried unchanged through updates may be read only modulo
//! a fixed number or through a fixed mask. Both projections are idempotent.
//! Project fresh writes and keep the reads, so constants and outside inputs
//! still work. Ordinary ranges can then discharge redundant projections.

use crate::{
    Atom, ConstId, CtorId, Expr, ExprId, FnId, Local, Operation, Program, TypeId, copy,
    scoped::{self, Origin},
    walk,
};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

type Field = (CtorId, usize);
#[derive(Clone, Copy)]
struct Projection {
    function: FnId,
    constant: ConstId,
}

#[derive(Default)]
struct Reads {
    projected: Map<Field, Projection>,
    excluded: Set<Field>,
    forwarded: Set<(ExprId, Field)>,
    updated: Set<Field>,
}

pub(super) fn project(p: &mut Program) {
    let known = p.recognised().clone();
    if !known
        .operations
        .iter()
        .any(|op| matches!(op, Some(Operation::And | Operation::Mod)))
    {
        return;
    }
    let mut reads = Reads::default();
    for id in p.function_ids() {
        let Some(body) = p.function(id).body() else {
            continue;
        };
        scoped::visit(p, body, &mut scoped::parameters(p, id), &mut |e, scope| {
            reads.record(p, &known, e, scope);
        });
    }
    reads.projected.retain(|field, _| {
        matches!(
            crate::type_shape(p, p.ctor(field.0).owner),
            crate::TypeShape::Product { .. }
        ) && reads.updated.contains(field)
            && !reads.excluded.contains(field)
    });
    if reads.projected.is_empty() {
        return;
    }
    let exposed = visible(p);
    reads
        .projected
        .retain(|&(c, _), _| !exposed.contains(&p.ctor(c).owner));
    if !reads.projected.is_empty() {
        reads.apply(p);
    }
}

// A program result or an argument to a host call may expose the
// original field even if no Barb expression reads it.
fn visible(p: &Program) -> Set<TypeId> {
    let mut stack = vec![p.function(p.entry()).result];
    for id in p
        .function_ids()
        .filter(|&id| p.function(id).body().is_none())
    {
        stack.extend_from_slice(p.params(id));
    }
    let mut visible = Set::default();
    while let Some(ty) = stack.pop() {
        if visible.insert(ty) {
            for c in p.ctors(ty) {
                stack.extend_from_slice(p.types_of(c.fields));
            }
        }
    }
    visible
}

impl Reads {
    fn record(
        &mut self,
        p: &Program,
        known: &crate::facts::Recognised,
        e: ExprId,
        scope: &[Origin],
    ) {
        for (i, a) in walk::operands(p, e).enumerate() {
            let Origin::Field { ctor, at, .. } = scope[a.0.index()] else {
                continue;
            };
            let field = (ctor, at);
            if matches!(p.expr(e), Expr::Con(c, _) if c == ctor && i == at) {
                self.forwarded.insert((e, field));
                self.updated.insert(field);
            } else if i == 0
                && let Expr::Call(f, args) = p.expr(e)
                && args.len() == 2
                && matches!(
                    known.operations[f.index()],
                    Some(Operation::And | Operation::Mod)
                )
                && let Origin::Binding(value) = scope[p.atoms(args)[1].0.index()]
                && let Expr::Static(constant) = p.expr(value)
            {
                let old = self.projected.entry(field).or_insert(Projection {
                    function: f,
                    constant,
                });
                if old.function != f
                    || p.constant(old.constant).encoded() != p.constant(constant).encoded()
                {
                    self.excluded.insert(field);
                }
            } else {
                self.excluded.insert(field);
            }
        }
    }

    fn writes(&self, p: &Program, e: ExprId) -> bool {
        let Expr::Con(c, args) = p.expr(e) else {
            return false;
        };
        (0..args.len())
            .any(|i| self.projected.contains_key(&(c, i)) && !self.forwarded.contains(&(e, (c, i))))
    }

    fn apply(&self, p: &mut Program) {
        let mut changes = Vec::new();
        for id in p.function_ids() {
            let Some(body) = p.function(id).body() else {
                continue;
            };
            if !walk::within(p, body).any(|e| self.writes(p, e)) {
                continue;
            }
            let mut rewrite = |p: &mut Program, s: &mut copy::Scope, e, expr| {
                if !self.writes(p, e) {
                    return expr;
                }
                let Expr::Con(ctor, args) = expr else {
                    unreachable!()
                };
                let mut fields = p.atoms(args).to_vec();
                for (i, a) in fields.iter_mut().enumerate() {
                    let field = (ctor, i);
                    if let Some(op) = self.projected.get(&field)
                        && !self.forwarded.contains(&(e, field))
                    {
                        let k = copy::push(p, s, Expr::Static(op.constant));
                        let args = p.terms.store_atoms([*a, k].into_iter());
                        *a = copy::push(p, s, Expr::Call(op.function, args));
                    }
                }
                Expr::Con(ctor, p.terms.store_atoms(fields.into_iter()))
            };
            let n = p.params(id).len();
            let body = copy::body(
                p,
                body,
                (0..n).map(|i| Atom(Local::at(i))).collect(),
                n,
                Some(&mut rewrite),
            );
            changes.push(crate::program::FunctionBody::new(id, body));
        }
        p.replace_bodies(changes);
    }
}
