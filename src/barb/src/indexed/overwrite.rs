//! Lets a loop that maps over a list by position write its results into the
//! same list.
//!
//! This works if the loop reads the list only at the current position, because
//! the rest of the list is still unchanged at each step. A test before the loop
//! checks that the count equals the length of the list. If it doesn't, the
//! original loop runs.

use super::{
    Arm, Atom, Body, Comparison, ConstantView, Expr, ExprId, FnId, Indexed, Local, Operation,
    Program, Scope, SequenceOperation, TypeShape, copy, countdown, scoped, type_shape, walk,
};
use crate::inplace::Operations;

struct Map {
    index: usize,
    count: usize,
    acc: usize,
    list: usize,
    append: ExprId,
    move_item: bool,
    equal: Comparison,
}

impl Indexed<'_> {
    pub(super) fn overwrite(&mut self, count: usize) {
        let mut plans = super::HashMap::default();
        for id in (0..count).map(FnId::at) {
            if let Some(plan) = self.overwrite_plan(id) {
                plans.insert(id, plan);
            }
        }
        if plans.is_empty() {
            return;
        }
        let sites = entries(self.program, &self.recognised, &plans);
        let mut copies = super::HashMap::default();
        for (site, id) in sites {
            let plan = &plans[&id];
            let entry = copies.entry(id).or_insert_with(|| {
                let list = self.program.params(id)[plan.list];
                let ops = Operations::for_list(self.program, &self.recognised, list)?;
                (ops.count == self.program.params(id)[plan.index])
                    .then(|| plan.write(self.program, id, ops))
            });
            if let Some(f) = *entry
                && let Expr::Call(_, args) = self.program.expr(site)
            {
                self.program.write(site, Expr::Call(f, args));
            }
        }
    }

    fn equality(&self, ty: crate::TypeId) -> Option<Comparison> {
        self.recognised
            .operations
            .iter()
            .enumerate()
            .find_map(|(i, op)| {
                let Some(Operation::Equals { yes, no }) = *op else {
                    return None;
                };
                let callee = FnId::at(i);
                (self.program.params(callee) == [ty, ty]).then_some(Comparison { callee, yes, no })
            })
    }

    /// Returns whether `list` is read, and only at `index`.
    fn reads_at(&self, id: FnId, body: Body, list: usize, index: usize) -> bool {
        self.list_reads(id, body, list).is_some_and(|reads| {
            !reads.drops.is_empty()
                && reads
                    .drops
                    .iter()
                    .all(|read| read.position.0.index() == index)
        })
    }

    fn overwrite_plan(&self, id: FnId) -> Option<Map> {
        let shape = self.find_producer(id)?;
        let p = &*self.program;
        let body = p.function(id).body()?;
        let step = countdown(p, id, body)?;
        let params = p.params(id);
        let acc = shape.acc;
        let count = shape.count;
        let args = p.atoms(step.args);
        let output = args[acc].0.index();
        // The accumulator may only be returned at the end and appended to in
        // the step. The result of the append may only go to the recursive call.
        if walk::reads(p, walk::within(p, body), acc) != 2
            || output != params.len() + p.bindings(step.step.bindings).len()
            || args.iter().filter(|arg| arg.0.index() == output).count() != 1
        {
            return None;
        }

        let index = shape.up.iter().position(|&up| up)?;
        let list = (0..params.len()).find(|&i| {
            i != acc
                && params[i] == params[acc]
                && args[i].0.index() == i
                && self.reads_at(id, body, i, index)
        })?;
        let ty = params[index];
        if ty != params[count] {
            return None;
        }
        let equal = self.equality(ty)?;
        Some(Map {
            index,
            count,
            acc,
            list,
            append: shape.append,
            // The item can be moved if only the append reads it.
            move_item: !args.iter().any(|a| a.0.index() + 1 == output),
            equal,
        })
    }
}

fn entries(
    p: &Program,
    recognised: &super::Recognised,
    plans: &super::HashMap<FnId, Map>,
) -> Vec<(ExprId, FnId)> {
    let mut sites = Vec::new();
    for id in p.function_ids() {
        let Some(body) = p.function(id).body() else {
            continue;
        };
        let mut locals = vec![None; p.params(id).len()];
        scoped(p, body, &mut locals, &mut |e, bound| {
            let Expr::Call(f, xs) = p.expr(e) else { return };
            let Some(plan) = plans.get(&f) else { return };
            let args = p.atoms(xs);
            let value = |i: usize| bound[args[i].0.index()].map(|e| p.expr(e));
            // A slice often shares a larger buffer, and its length is unlikely
            // to match the output. Copying the loop for it isn't worthwhile.
            if let Some(Expr::Call(g, _)) = value(plan.list)
                && recognised.sequences.get(g.index()) == Some(&Some(SequenceOperation::Drop))
            {
                return;
            }
            let Some(Expr::Static(start)) = value(plan.index) else {
                return;
            };
            if !matches!(p.constant(start).view(),ConstantView::Natural(n) if n.try_u64()==Ok(0)) {
                return;
            }
            let TypeShape::Sequence { empty, .. } = type_shape(p, p.params(f)[plan.acc]) else {
                return;
            };
            let nil = match value(plan.acc) {
                Some(Expr::Static(k)) => p.constant(k).constructor() == empty,
                Some(Expr::Con(c, _)) => c == empty,
                _ => false,
            };
            if nil {
                sites.push((e, f));
            }
        });
    }
    sites
}

impl Map {
    fn write(&self, p: &mut Program, id: FnId, ops: Operations) -> FnId {
        let inner = p.declare_variant(id, "overwrite", |params| {
            params.remove(self.acc);
        });
        let entry = p.declare_variant(id, "destination", |_| {});
        let n = p.params(id).len();
        let args: Vec<_> = (0..n).map(|i| Atom(Local::at(i))).collect();
        let mut s = Scope::at(n);
        let input = p.terms.store_atoms(std::iter::once(args[self.list]));
        let len = copy::push(p, &mut s, Expr::Call(ops.length, input));
        let pair = p.terms.store_atoms([len, args[self.count]].into_iter());
        let fits = copy::push(p, &mut s, Expr::Call(self.equal.callee, pair));
        let mut arms = [self.equal.yes, self.equal.no].map(|ctor| {
            let mut xs = args.clone();
            let callee = if ctor == self.equal.yes {
                xs.remove(self.acc);
                inner
            } else {
                id
            };
            let inputs = p.terms.store_atoms(xs.into_iter());
            let tail = p.terms.push(Expr::Call(callee, inputs));
            Arm {
                ctor,
                body: p.terms.store_body(&[], tail),
            }
        });
        arms.sort_by_key(|a| p.tag(a.ctor));
        let arms = p.terms.store_arms(&arms);
        let result = copy::push(p, &mut s, Expr::Match(fits, arms));
        let body = copy::close(p, s, result);
        p.replace_body(entry, body);
        let body = self.placed(p, id, inner, &ops);
        p.replace_body(inner, body);
        entry
    }

    fn placed(&self, p: &mut Program, id: FnId, inner: FnId, ops: &Operations) -> Body {
        let (replace, drop) = (ops.replace, ops.drop);
        let param = |i| Atom(Local::at(i - usize::from(i > self.acc)));
        let n = p.params(id).len();
        let mut locals: Vec<_> = (0..n).map(param).collect();
        locals[self.acc] = param(self.list);
        let mut edit = |p: &mut Program, s: &mut Scope, e, expr| {
            let Expr::Call(f, args) = expr else {
                return expr;
            };
            if e == self.append {
                let item = p.atoms(args)[1];
                let xs = [param(self.list), param(self.index), item];
                if self.move_item
                    && let Some(choice) = conditional(p, s, xs, drop, replace)
                {
                    return choice;
                }
                return Expr::Call(replace, p.terms.store_atoms(xs.into_iter()));
            }
            if f == id {
                let mut xs = p.atoms(args).to_vec();
                xs[self.list] = xs[self.acc];
                xs.remove(self.acc);
                return Expr::Call(inner, p.terms.store_atoms(xs.into_iter()));
            }
            expr
        };
        let body = p.function(id).body().expect("counted map");
        copy::body(p, body, locals, n - 1, Some(&mut edit))
    }
}

// Moves the write into the arms of the match that chooses the new element. An
// arm that returns the old element then writes nothing.
fn conditional(
    p: &mut Program,
    scope: &mut Scope,
    [list, index, item]: [Atom; 3],
    drop: FnId,
    replace: FnId,
) -> Option<Expr> {
    let level = item.0.index();
    if level + 1 != scope.level {
        return None;
    }
    let Expr::Match(test, arms) = p.expr(*scope.bindings.last()?) else {
        return None;
    };
    let arms = p.arms(arms);
    if arms.len() != 2 {
        return None;
    }
    let keep = arms.iter().position(|arm| {
        let base = level + p.fields(arm.ctor).len();
        let mut bindings = vec![None; base];
        bindings.extend(p.bindings(arm.body.bindings).iter().copied().map(Some));
        let Some(read) = lookup(p, &bindings, bindings.len(), arm.body.tail) else {
            return false;
        };
        matches!(p.expr(read),Expr::Call(f,args) if f==drop && p.atoms(args)==[list,index])
    })?;
    let mut arms = arms.to_vec();
    for (i, arm) in arms.iter_mut().enumerate() {
        let body = arm.body;
        let mut bindings = p.bindings(body.bindings).to_vec();
        let tail = if i == keep {
            p.terms.push(Expr::Atom(list))
        } else {
            let value = Atom(Local::at(level + p.fields(arm.ctor).len() + bindings.len()));
            bindings.push(body.tail);
            let args = p.terms.store_atoms([list, index, value].into_iter());
            p.terms.push(Expr::Call(replace, args))
        };
        arm.body = p.terms.store_body(&bindings, tail);
    }
    scope.bindings.pop();
    scope.level -= 1;
    Some(Expr::Match(test, p.terms.store_arms(&arms)))
}

// Returns the read in `list.get(i).ok_or(k)`, which is two nested matches after
// inlining. It is recognized by the constructors. The arms may contain only
// constants, since any other work must stay where it is.
fn lookup(p: &Program, spine: &[Option<ExprId>], level: usize, e: ExprId) -> Option<ExprId> {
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
    if !matches!(p.expr(bad.body.tail), Expr::Static(_))
        || !matches!(p.expr(good.body.tail), Expr::Atom(a) if a.0.index() == level)
    {
        return None;
    }
    [nil, bad, good]
        .iter()
        .all(|arm| static_bindings(p, arm.body))
        .then_some(get)
}

fn static_bindings(p: &Program, body: Body) -> bool {
    p.bindings(body.bindings)
        .iter()
        .all(|&id| matches!(p.expr(id), Expr::Static(_)))
}
