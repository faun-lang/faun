//! Two counted walks can write a destination in row order. Prove that
//! the inner write position is row * stride + column and that the next
//! row starts exactly where the previous one stopped.

use super::{
    Atom, Body, ConstantView, Expr, ExprId, FnId, Indexed, Local, Map, Operation, Program, Scope,
    TypeShape, copy, type_shape, walk, window,
};

pub(super) struct Rows {
    width: usize,
    stride: usize,
    multiply: FnId,
    start: Option<usize>,
    inner: FnId,
    plan: Box<Map>,
}

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

fn zero(p: &Program, expr: ExprId) -> bool {
    let Expr::Static(k) = p.expr(expr) else {
        return false;
    };
    matches!(p.constant(k).view(), ConstantView::Natural(n) if n.try_u64() == Ok(0))
}

impl Indexed<'_> {
    pub(super) fn rows(&self, id: FnId) -> Option<Map> {
        let p = &*self.program;
        let body = p.function(id).body()?;
        let step = window::countdown(p, id, body)?;
        let params = p.params(id);
        let base = params.len() + 1;
        let arms = walk::top_match(p, body)?.arms;
        let TypeShape::Natural { empty, push, .. } = type_shape(p, params[step.count]) else {
            return None;
        };
        let [done, _] = walk::split_arms(p, arms, empty, push)?;
        let Expr::Atom(Atom(acc)) = p.expr(done.body.tail) else {
            return None;
        };
        let acc = acc.index();
        let next = p.atoms(step.args);
        if acc >= params.len() || !matches!(p.expr(step.step.tail), Expr::Call(..)) {
            return None;
        }
        let append = walk::bound(p, step.step, base, next[acc].0.index())?;
        let Expr::Call(inner, inputs) = p.expr(append) else {
            return None;
        };
        let args = p.atoms(inputs);
        let plan = self.overwrite_plan(inner, true)?;
        if args[plan.acc] != local(acc)
            || walk::reads(p, walk::within(p, body), acc) != 2
            || walk::reads(p, walk::within(p, step.step), next[acc].0.index()) != 1
        {
            return None;
        }
        let column = args[plan.index].0.index();
        let start = if column < params.len() && next[column] == local(column) {
            Some(column)
        } else if zero(p, walk::bound(p, step.step, base, column)?) {
            None
        } else {
            return None;
        };
        self.rows_from(id, &step, acc, append, plan, start)
    }

    fn rows_from(
        &self,
        id: FnId,
        step: &window::Countdown,
        acc: usize,
        append: ExprId,
        plan: Map,
        start: Option<usize>,
    ) -> Option<Map> {
        let p = &*self.program;
        let body = p.function(id).body()?;
        let params = p.params(id);
        let base = params.len() + 1;
        let next = p.atoms(step.args);
        let Expr::Call(inner, inputs) = p.expr(append) else {
            return None;
        };
        let args = p.atoms(inputs);
        let fixed = |i: usize| next.get(i) == Some(&local(i));
        let list = args[plan.list].0.index();
        if !fixed(list) || walk::reads(p, walk::within(p, body), list) != 2 {
            return None;
        }
        let (index, stride, multiply) = self.position(inner, &plan, args, step.step, base, next)?;
        let width = args[plan.count].0.index();
        if !fixed(width) || params[step.count] != params[index] {
            return None;
        }
        let rows = Rows {
            width,
            stride,
            multiply,
            start,
            inner,
            plan: Box::new(plan),
        };
        Some(Map {
            index,
            count: step.count,
            list,
            acc,
            append,
            move_item: false,
            equal: self.equality(params[index])?,
            rows: Some(rows),
            position: None,
        })
    }

    fn position(
        &self,
        id: FnId,
        plan: &Map,
        args: &[Atom],
        outer: Body,
        base: usize,
        next: &[Atom],
    ) -> Option<(usize, usize, FnId)> {
        let p = &*self.program;
        let inner = window::countdown(p, id, p.function(id).body()?)?;
        let binary = |expr, op| {
            let Expr::Call(f, xs) = p.expr(expr) else {
                return None;
            };
            let &[a, b] = p.atoms(xs) else { return None };
            (self.recognised.operations.get(f.index()) == Some(&Some(op))).then_some((f, a, b))
        };
        let (_, a, b) = binary(plan.position?, Operation::Add)?;
        let product = if a == local(plan.index) {
            b
        } else if b == local(plan.index) {
            a
        } else {
            return None;
        };
        let mul = walk::bound(p, inner.step, args.len() + 1, product.0.index())?;
        let (multiply, left, right) = binary(mul, Operation::Mul)?;
        [(left, right), (right, left)]
            .into_iter()
            .find_map(|(row, width)| {
                let inner_next = p.atoms(inner.args);
                if *inner_next.get(row.0.index())? != row
                    || *inner_next.get(width.0.index())? != width
                {
                    return None;
                }
                let index = args[row.0.index()].0.index();
                let stride = args[width.0.index()].0.index();
                (*next.get(stride)? == local(stride)
                    && self.one_more(outer, base, *next.get(index)?, index))
                .then_some((index, stride, multiply))
            })
    }
}

impl Rows {
    pub(super) fn fits(&self, p: &Program, args: &[Atom], bound: &[Option<ExprId>]) -> bool {
        args[self.width] == args[self.stride]
            && self
                .start
                .is_none_or(|i| bound[args[i].0.index()].is_some_and(|e| zero(p, e)))
    }

    pub(super) fn size(&self, p: &mut Program, s: &mut Scope, count: Atom) -> Atom {
        let args = p.terms.store_atoms([count, local(self.width)].into_iter());
        copy::push(p, s, Expr::Call(self.multiply, args))
    }

    pub(super) fn worker(&self, p: &mut Program, ops: &super::Operations) -> FnId {
        let f = p.declare_variant(self.inner, "overwrite", |xs| {
            xs.remove(self.plan.acc);
        });
        let body = self.plan.placed(p, self.inner, f, ops);
        p.replace_body(f, body);
        f
    }

    pub(super) fn call(&self, p: &mut Program, f: FnId, args: crate::Range) -> Expr {
        let mut xs = p.atoms(args).to_vec();
        xs.remove(self.plan.acc);
        Expr::Call(f, p.terms.store_atoms(xs.into_iter()))
    }
}
