//! Carry overlapping reads of an unchanged list through a counted walk.
//! The list can have any length. Each saved item includes the result of
//! the original bounds check, so the fallback must agree across offsets.

use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Indexed, Local, Program, Scope, SequenceOperation,
    TypeShape, copy, type_shape, walk, window,
};
use crate::{ConstId, TypeId};

struct Row {
    list: Atom,
    fallback: ConstId,
    drop: FnId,
    item: TypeId,
    reads: Vec<(usize, ExprId)>,
    width: usize,
}

struct Columns {
    index: Atom,
    add: FnId,
    rows: Vec<Row>,
}

impl Indexed<'_> {
    pub(super) fn columns(&mut self, count: usize) {
        let mut changed = Vec::new();
        for id in (0..count).map(FnId::at) {
            if self.recognised.is_recognised(id) {
                continue;
            }
            if let Some(plan) = self.plan(id) {
                let inner = plan.apply(self.program, id);
                changed.extend([id, inner]);
            }
        }
        crate::normalize::resimplify(self.program, &changed);
    }

    fn plan(&self, id: FnId) -> Option<Columns> {
        let p = &*self.program;
        let body = p.function(id).body()?;
        let step = window::countdown(p, id, body)?;
        let args = p.atoms(step.args);
        let arity = p.params(id).len();
        let spine = spine(p, step.step, arity + 1);
        let bound = |a: Atom| spine[a.0.index()];
        let (index, add) = args.iter().enumerate().find_map(|(i, &arg)| {
            let start = Atom(Local::at(i));
            let (amount, add) = self.distance(start, arg, bound)?;
            (amount == 1).then_some((start, add))
        })?;
        let mut rows = Vec::new();
        for (level, &expr) in spine.iter().enumerate() {
            let Some(e) = expr else { continue };
            let Some(read) = self.column(&spine, level, e) else {
                continue;
            };
            if args.get(read.list.0.index()) != Some(&read.list) {
                continue;
            }
            let offset = if read.at == index {
                0
            } else {
                let Some((n @ 1..=2, _)) = self.distance(index, read.at, bound) else {
                    continue;
                };
                usize::try_from(n).ok()?
            };
            read.record(&mut rows, offset, e);
        }
        rows.retain(|r| r.width > 0 && r.reads.iter().any(|&(i, _)| i == 0));
        // Limit the extra loop parameters, even for very wide products.
        let slots: usize = rows.iter().map(|r| r.width).sum();
        (1..=8)
            .contains(&slots)
            .then_some(Columns { index, add, rows })
    }

    fn column(&self, spine: &[Option<ExprId>], level: usize, e: ExprId) -> Option<Read> {
        let p = &*self.program;
        let (get, fallback) = lookup(p, spine, level, e)?;
        let Expr::Call(drop, args) = p.expr(get) else {
            return None;
        };
        if self.recognised.sequences.get(drop.index()) != Some(&Some(SequenceOperation::Drop)) {
            return None;
        }
        let [list, at] = *p.atoms(args) else {
            return None;
        };
        let TypeShape::Sequence { element: item, .. } = type_shape(p, p.function(drop).result)
        else {
            return None;
        };
        Some(Read {
            list,
            at,
            fallback,
            drop,
            item,
        })
    }
}

// Only bindings that dominate the unique back edge. Product fields occupy
// levels too, but have no defining expression.
fn spine(p: &Program, mut body: Body, base: usize) -> Vec<Option<ExprId>> {
    let mut bindings = vec![None; base];
    loop {
        bindings.extend(p.bindings(body.bindings).iter().copied().map(Some));
        let Expr::Match(_, arms) = p.expr(body.tail) else {
            return bindings;
        };
        let [arm] = p.arms(arms) else { return bindings };
        bindings.resize(bindings.len() + p.fields(arm.ctor).len(), None);
        body = arm.body;
    }
}

struct Read {
    list: Atom,
    at: Atom,
    fallback: ConstId,
    drop: FnId,
    item: TypeId,
}

impl Read {
    fn record(self, rows: &mut Vec<Row>, offset: usize, e: ExprId) {
        let Self {
            list,
            fallback,
            drop,
            item,
            ..
        } = self;
        if let Some(row) = rows
            .iter_mut()
            .find(|r| r.list == list && r.fallback == fallback)
        {
            row.width = row.width.max(offset);
            row.reads.push((offset, e));
        } else {
            rows.push(Row {
                list,
                fallback,
                drop,
                item,
                reads: vec![(offset, e)],
                width: offset,
            });
        }
    }
}

// Recognise the two projections in get(i).ok_or(k) by their constructors.
// Any other work in either projection must stay in place.
pub(super) fn lookup(
    p: &Program,
    spine: &[Option<ExprId>],
    level: usize,
    e: ExprId,
) -> Option<(ExprId, ConstId)> {
    let Expr::Match(result, arms) = p.expr(e) else {
        return None;
    };
    let at = result.0.index();
    let Expr::Match(suffix, branches) = p.expr(spine[at]?) else {
        return None;
    };
    let get = spine[suffix.0.index()]?;
    let Expr::Call(drop, _) = p.expr(get) else {
        return None;
    };
    let crate::sequence::SequenceConstructors {
        empty,
        push,
        recursive,
    } = crate::sequence::sequence(p, p.function(drop).result)?;
    let [nil, cons] = walk::split_arms(p, branches, empty, push)?;
    let Expr::Static(miss) = p.expr(nil.body.tail) else {
        return None;
    };
    let Expr::Con(hit, args) = p.expr(cons.body.tail) else {
        return None;
    };
    if p.atoms(args) != [Atom(Local::at(at + 1 - recursive))] || !cons.body.bindings.is_empty() {
        return None;
    }
    let [bad, good] = walk::split_arms(p, arms, p.constant(miss).constructor(), hit)?;
    let Expr::Static(fallback) = p.expr(bad.body.tail) else {
        return None;
    };
    if !matches!(p.expr(good.body.tail),Expr::Atom(a) if a.0.index()==level) {
        return None;
    }
    [nil, bad, good]
        .iter()
        .all(|arm| static_bindings(p, arm.body))
        .then_some((get, fallback))
}

fn static_bindings(p: &Program, body: Body) -> bool {
    p.bindings(body.bindings)
        .iter()
        .all(|&id| matches!(p.expr(id), Expr::Static(_)))
}

impl Columns {
    fn apply(&self, p: &mut Program, id: FnId) -> FnId {
        let mut types = p.params(id).to_vec();
        let arity = types.len();
        let locals: Vec<_> = (0..arity).map(|i| Atom(Local::at(i))).collect();
        let mut args = locals.clone();
        let mut scope = Scope::at(arity);
        for row in &self.rows {
            for offset in 0..row.width {
                let mut at = self.index;
                if offset > 0 {
                    let ty = types[self.index.0.index()];
                    let one = p.intern_number(ty, 1).expect("unit increment");
                    let delta = copy::push(p, &mut scope, Expr::Static(one));
                    let sum = p.terms.store_atoms([at, delta].into_iter());
                    at = copy::push(p, &mut scope, Expr::Call(self.add, sum));
                }
                args.push(row.seed(p, &mut scope, at));
                types.push(row.item);
            }
        }
        let name = format!("{}.columns", p.name(p.function(id).name));
        let inner = p.declare(&name, &types, p.function(id).result);
        self.advance(p, id, inner, locals);
        let args = p.terms.store_atoms(args.into_iter());
        let value = copy::push(p, &mut scope, Expr::Call(inner, args));
        let entry = copy::close(p, scope, value);
        p.replace_body(id, entry);
        inner
    }

    fn advance(&self, p: &mut Program, id: FnId, inner: FnId, locals: Vec<Atom>) {
        let arity = locals.len();
        let body = p.function(id).body().expect("a counted reader");
        let mut fresh = vec![None; self.rows.len()];
        let mut edit = |p: &mut Program, scope: &mut Scope, e: ExprId, expr: Expr| {
            if let Expr::Call(f, xs) = expr
                && f == id
            {
                let mut args = p.atoms(xs).to_vec();
                for (row, last) in self.rows.iter().zip(&fresh) {
                    let first = args.len();
                    args.extend((1..row.width).map(|i| Atom(Local::at(first + i))));
                    args.push(last.expect("read before the back edge"));
                }
                return Expr::Call(inner, p.terms.store_atoms(args.into_iter()));
            }
            let mut first = arity;
            for (row, last) in self.rows.iter().zip(&mut fresh) {
                if let Some(&(offset, _)) = row.reads.iter().find(|&&(_, read)| read == e) {
                    if offset < row.width {
                        return Expr::Atom(Atom(Local::at(first + offset)));
                    }
                    *last = Some(Atom(Local::at(scope.level)));
                }
                first += row.width;
            }
            expr
        };
        let copied = copy::body(p, body, locals, p.params(inner).len(), Some(&mut edit));
        p.replace_body(inner, copied);
    }
}

impl Row {
    fn seed(&self, p: &mut Program, scope: &mut Scope, at: Atom) -> Atom {
        let args = p.terms.store_atoms([self.list, at].into_iter());
        let suffix = copy::push(p, scope, Expr::Call(self.drop, args));
        let seq = crate::sequence::sequence(p, p.function(self.drop).result).expect("indexed list");
        let mut arms = [seq.empty, seq.push].map(|ctor| {
            let result = if ctor == seq.empty {
                Expr::Static(self.fallback)
            } else {
                Expr::Atom(Atom(Local::at(scope.level + 1 - seq.recursive)))
            };
            let tail = p.terms.push(result);
            Arm {
                ctor,
                body: p.terms.store_body(&[], tail),
            }
        });
        arms.sort_by_key(|arm| p.tag(arm.ctor));
        let arms = p.terms.store_arms(&arms);
        copy::push(p, scope, Expr::Match(suffix, arms))
    }
}
