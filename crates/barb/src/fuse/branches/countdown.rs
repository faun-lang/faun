//! Expose reads in small constant countdowns. The caller keeps the
//! expansion only if the tree disappears.

use super::{Atom, Binding, Body, Expr, ExprId, FnId, HashMap, Local, Program, copy, walk};
use crate::{ConstantView, arithmetic, inline};

pub(super) fn expand(p: &mut Program, id: FnId, body: Body, mut loops: HashMap<ExprId, Countdown>) {
    let base = p.params(id).len();
    let locals = (0..base).map(|i| Atom(Local::at(i))).collect();
    let result = copy::body(
        p,
        body,
        locals,
        base,
        Some(&mut |p, scope, e, term| {
            if let Expr::Call(_, args) = term
                && let Some(loop_) = loops.remove(&e)
            {
                return loop_.expand(p, scope, p.atoms(args).to_vec());
            }
            term
        }),
    );
    p.replace_body(id, result);
}

pub(super) struct Countdown {
    done: Body,
    step: Body,
    count: usize,
    times: usize,
}

impl Countdown {
    pub(super) fn read(p: &Program, e: ExprId, scope: &[Binding]) -> Option<Self> {
        let Expr::Call(id, args) = p.expr(e) else {
            return None;
        };
        let args = p.atoms(args);
        if !args
            .iter()
            .any(|a| matches!(scope[a.0.index()], Binding::Tree(_)))
        {
            return None;
        }
        let input = walk::top_match(p, p.function(id).body()?)?;
        let count = input.subject;
        let (zero, succ) = arithmetic::natural(p, p.params(id)[count])?;
        let [done, step] = walk::split_arms(p, input.arms, zero, succ)?;
        let Expr::Call(f, next) = p.expr(step.body.tail) else {
            return None;
        };
        if f != id || p.atoms(next)[count].0.index() != args.len() {
            return None;
        }
        let Binding::Constant(n) = scope[args[count].0.index()] else {
            return None;
        };
        let ConstantView::Natural(n) = p.constant(n).view() else {
            return None;
        };
        let times = usize::try_from(n.try_u64().ok()?).ok()?;
        Some(Self {
            done: done.body,
            step: step.body,
            count,
            times,
        })
    }

    pub(super) fn cost(&self, p: &Program) -> usize {
        inline::cost(p, self.step)
            .saturating_mul(self.times)
            .saturating_add(inline::cost(p, self.done))
    }

    fn expand(self, p: &mut Program, scope: &mut copy::Scope, mut args: Vec<Atom>) -> Expr {
        let Expr::Call(id, next) = p.expr(self.step.tail) else {
            unreachable!()
        };
        let ty = p.params(id)[self.count];
        for i in (0..self.times).rev() {
            let n = p.intern_natural(ty, &i.into()).unwrap();
            args.push(copy::push(p, scope, Expr::Static(n)));
            for e in p.bindings(self.step.bindings).to_vec() {
                args.push(copy::expr(p, e, &args, scope, None));
            }
            args = p.atoms(next).iter().map(|a| args[a.0.index()]).collect();
        }
        Expr::Atom(copy::into(p, self.done, args, scope, None))
    }
}
