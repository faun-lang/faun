//! A join starts with its first piece and puts a separator before later
//! pieces. For a prefixed join, append the first piece to the prefix.
//! An empty input already returns the accumulator.
use super::{
    Arm, Atom, Before, Body, Expr, ExprId, FnId, Local, Program, Recognised, Scope,
    SequenceOperation, copy,
};
use crate::{CtorId, walk};

#[derive(Clone, Copy)]
pub(super) struct Join {
    pub(super) input: usize,
    pub(super) acc: usize,
    pub(super) flag: usize,
    pub(super) first: CtorId,
    pub(super) wrapper: CtorId,
    reset: ExprId,
    append: ExprId,
    left: usize,
    right: usize,
}

fn unwrap(p: &Program, id: ExprId) -> Option<(Atom, Arm)> {
    let Expr::Match(on, arms) = p.expr(id) else {
        return None;
    };
    let &[arm] = p.arms(arms) else { return None };
    (p.fields(arm.ctor).len() == 1).then_some((on, arm))
}

// The only work in the arm is joining two lists and wrapping the result.
fn concat(p: &Program, r: &Recognised, arm: Arm, base: usize) -> Option<[Atom; 2]> {
    let &[call] = p.bindings(arm.body.bindings) else {
        return None;
    };
    let Expr::Call(id, args) = p.expr(call) else {
        return None;
    };
    let Expr::Con(ctor, fields) = p.expr(arm.body.tail) else {
        return None;
    };
    if ctor != arm.ctor
        || p.atoms(fields) != [Atom(Local::at(base))]
        || r.sequences[id.index()] != Some(SequenceOperation::Prepend)
    {
        return None;
    }
    p.atoms(args).try_into().ok()
}

pub(super) fn prefix(
    p: &Program,
    r: &Recognised,
    id: ExprId,
    level: usize,
) -> Option<(Before, Atom)> {
    let (built, arm) = unwrap(p, id)?;
    let [before, second] = concat(p, r, arm, level + 1)?;
    (second.0.index() == level && before.0.index() < level)
        .then_some((Before::Wrapped(before, arm.ctor), built))
}

// The second operand can already be unwrapped, as for a literal.
pub(super) fn extension(
    program: &Program,
    recognised: &Recognised,
    id: ExprId,
    level: usize,
) -> Option<[usize; 2]> {
    let (left, arm) = unwrap(program, id)?;
    if let Some([first, second]) = concat(program, recognised, arm, level + 1) {
        return (first.0.index() == level && second.0.index() < level)
            .then_some([left.0.index(), second.0.index()]);
    }
    append(program, recognised, id, level, arm.ctor)
}

fn append(
    p: &Program,
    r: &Recognised,
    id: ExprId,
    level: usize,
    wrapper: CtorId,
) -> Option<[usize; 2]> {
    let (left, outer) = unwrap(p, id)?;
    let (right, inner) = unwrap(p, outer.body.tail)?;
    if outer.ctor != wrapper
        || inner.ctor != wrapper
        || !outer.body.bindings.is_empty()
        || right.0.index() >= level
    {
        return None;
    }
    let [x, y] = concat(p, r, inner, level + 2)?;
    (x.0.index() == level && y.0.index() == level + 1).then_some([left.0.index(), right.0.index()])
}

fn onward(p: &Program, id: FnId, body: Body) -> Option<&[Atom]> {
    let Expr::Call(again, args) = p.expr(body.tail) else {
        return None;
    };
    (again == id).then(|| p.atoms(args))
}

fn phases(program: &Program, arms: &[Arm]) -> Option<[Arm; 2]> {
    let &[a, b] = arms else { return None };
    Some(if program.bindings(a.body.bindings).len() == 1 {
        [a, b]
    } else {
        [b, a]
    })
}

impl Join {
    pub(super) fn of(p: &Program, r: &Recognised, id: FnId) -> Option<Self> {
        let wrapper = crate::single_field(p, p.function(id).result)?.constructor;
        let body = p.function(id).body()?;
        let top = walk::top_match(p, body)?;
        let shape = crate::sequence::sequence(p, p.params(id)[top.subject])?;
        let [nil, step] = walk::split_arms(p, top.arms, shape.empty, shape.push)?;
        let Expr::Atom(acc) = p.expr(nil.body.tail) else {
            return None;
        };
        if !nil.body.bindings.is_empty() {
            return None;
        }
        let phase = walk::top_match(p, step.body)?;
        let [first, later] = phases(p, p.arms(phase.arms))?;
        let arity = p.params(id).len();
        let flag = phase.subject;
        if flag >= arity || !p.fields(first.ctor).is_empty() || !p.fields(later.ctor).is_empty() {
            return None;
        }
        let base = arity + 2;
        let acc = acc.0.index();
        let piece = arity + 1 - shape.recursive;
        let reset = first.body.tail;
        let &[_, append, _] = p.bindings(later.body.bindings) else {
            return None;
        };
        let join = Self {
            input: top.subject,
            acc,
            flag,
            first: first.ctor,
            wrapper,
            reset,
            append,
            left: base,
            right: piece,
        };
        join.valid_steps(p, r, id, first, later)?;
        Some(join)
    }

    // The first step resets the accumulator to the piece. Later steps
    // append separator then piece. No other argument may observe the
    // changed accumulator or either intermediate value.
    fn valid_steps(
        self,
        p: &Program,
        r: &Recognised,
        id: FnId,
        first: Arm,
        later: Arm,
    ) -> Option<()> {
        let Self {
            acc,
            flag,
            left: base,
            right: piece,
            wrapper,
            ..
        } = self;
        let &[initial] = p.bindings(first.body.bindings) else {
            return None;
        };
        let &[one, two, next] = p.bindings(later.body.bindings) else {
            return None;
        };
        for (arm, set, position) in [(first, initial, base), (later, next, base + 2)] {
            let args = onward(p, id, arm.body)?;
            if !matches!(p.expr(set), Expr::Con(c, _) if c == later.ctor)
                || args[flag].0.index() != position
                || args.iter().enumerate().any(|(i, v)| {
                    i != acc && (v.0.index() == acc || (base..position).contains(&v.0.index()))
                })
            {
                return None;
            }
        }

        let [start, separator] = append(p, r, one, base, wrapper)?;
        let [left, right] = append(p, r, two, base + 1, wrapper)?;
        if onward(p, id, first.body)?[acc].0.index() != piece
            || onward(p, id, later.body)?[acc].0.index() != base + 1
            || start != acc
            || separator == acc
            || left != base
            || right != piece
        {
            return None;
        }
        Some(())
    }

    pub(super) fn variant(self, p: &mut Program, id: FnId) -> FnId {
        let original = p.function(id);
        let body = original.body().unwrap();
        let name = format!("{}.seeded", p.name(original.name));
        let params = p.params(id).to_vec();
        let new = p.declare(&name, &params, original.result);
        let locals = (0..params.len()).map(|i| Atom(Local::at(i))).collect();
        let mut edit = |p: &mut Program, scope: &mut Scope, at: ExprId, expr: Expr| {
            let Expr::Call(callee, args) = expr else {
                return expr;
            };
            if callee != id {
                return expr;
            }
            let mut args = p.atoms(args).to_vec();
            if at == self.reset {
                let mut map = vec![Atom(Local::at(self.acc)); self.left + 1];
                map[self.right] = args[self.acc];
                args[self.acc] = copy::expr(p, self.append, &map, scope, None);
            }
            Expr::Call(new, p.terms.store_atoms(args.into_iter()))
        };
        let body = copy::body(p, body, locals, params.len(), Some(&mut edit));
        p.replace_body(new, body);
        new
    }
}
