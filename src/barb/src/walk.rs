//! Reading terms without a scope: every expression a body holds, however
//! deeply its matches nest, and the shapes equations are recognized by.
//!
//! A pass that asks only what is called or which local is read, not what a
//! local holds where it is read, needs no map of locals, and reads a body
//! through these rather than walking its arms by hand.

use super::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Program, Range};

/// Every expression in `roots` and in the arms of each match among them,
/// however deep: each before what its arms hold, and in the order written.
pub(super) fn nested(
    program: &Program,
    roots: impl IntoIterator<Item = ExprId>,
) -> impl Iterator<Item = ExprId> {
    let mut waiting: Vec<_> = roots.into_iter().collect();
    waiting.reverse();
    std::iter::from_fn(move || {
        let id = waiting.pop()?;
        if let Expr::Match(_, arms) = program.expr(id) {
            for arm in program.arms(arms).iter().rev() {
                waiting.push(arm.body.tail);
                waiting.extend(program.bindings(arm.body.bindings).iter().rev());
            }
        }
        Some(id)
    })
}

/// Every expression in `body`: see [`nested`].
pub(super) fn within(program: &Program, body: Body) -> impl Iterator<Item = ExprId> {
    let roots = program.bindings(body.bindings).iter().copied();
    nested(program, roots.chain([body.tail]))
}

/// Whether `body` calls `id` anywhere in it.
pub(super) fn calls(program: &Program, body: Body, id: FnId) -> bool {
    within(program, body)
        .any(|expr| matches!(program.expr(expr), Expr::Call(callee, _) if callee == id))
}

/// The locals `id` reads itself, not counting what its arms read.
pub(super) fn operands(program: &Program, id: ExprId) -> impl Iterator<Item = Atom> + '_ {
    let (one, many) = match program.expr(id) {
        Expr::Atom(atom) | Expr::Match(atom, _) => (Some(atom), &[][..]),
        Expr::Static(_) => (None, &[][..]),
        Expr::Con(_, args) | Expr::Call(_, args) => (None, program.atoms(args)),
    };
    one.into_iter().chain(many.iter().copied())
}

/// How many times `exprs` read local `level`. A local bound before every
/// one of them is read as itself in any arm, since arms bind only levels
/// past it.
pub(super) fn reads(program: &Program, exprs: impl Iterator<Item = ExprId>, level: usize) -> usize {
    exprs
        .map(|id| {
            operands(program, id)
                .filter(|atom| atom.0.index() == level)
                .count()
        })
        .sum()
}

#[derive(Clone, Copy)]
pub(super) struct TopMatch {
    pub(super) subject: usize,
    pub(super) arms: Range,
}

/// A body that is nothing but a match: which local it takes apart, which
/// with no bindings before it is a parameter, and its arms.
pub(super) fn top_match(program: &Program, body: Body) -> Option<TopMatch> {
    if !body.bindings.is_empty() {
        return None;
    }
    let Expr::Match(Atom(on), arms) = program.expr(body.tail) else {
        return None;
    };
    Some(TopMatch {
        subject: on.index(),
        arms,
    })
}

/// A match's two arms, `first`'s before `second`'s, whichever order the
/// declaration gave them.
pub(super) fn split_arms(
    program: &Program,
    arms: Range,
    first: CtorId,
    second: CtorId,
) -> Option<[Arm; 2]> {
    let &[a, b] = program.arms(arms) else {
        return None;
    };
    match (a.ctor, b.ctor) {
        (x, y) if x == first && y == second => Some([a, b]),
        (x, y) if x == second && y == first => Some([b, a]),
        _ => None,
    }
}

/// What wrote local `level`, where it is a binding of `body`, whose first
/// binding takes level `base`.
pub(super) fn bound(program: &Program, body: Body, base: usize, level: usize) -> Option<ExprId> {
    let at = level.checked_sub(base)?;
    program.bindings(body.bindings).get(at).copied()
}

/// Whether none of the bindings of `body` calls a function. A call could have an
/// effect even if nothing reads its result.
pub(super) fn only_builds_values(program: &Program, body: Body) -> bool {
    (program.bindings(body.bindings).iter()).all(|&id| {
        matches!(
            program.expr(id),
            Expr::Atom(_) | Expr::Con(..) | Expr::Static(_)
        )
    })
}

/// A dead construction does not count as reading its fields.
pub(super) fn live_reads(program: &Program, body: Body, base: usize) -> Vec<usize> {
    let bindings = program.bindings(body.bindings);
    let mut reads = vec![0; bindings.len()];
    for (at, &expr) in bindings.iter().chain([&body.tail]).enumerate() {
        for inner in nested(program, [expr]) {
            for atom in operands(program, inner) {
                let level = atom.0.index();
                if (base..base + at).contains(&level) {
                    reads[level - base] += 1;
                }
            }
        }
    }
    for at in (0..bindings.len()).rev() {
        if reads[at] == 0
            && let Expr::Con(_, fields) = program.expr(bindings[at])
        {
            for atom in program.atoms(fields) {
                let level = atom.0.index();
                if (base..base + at).contains(&level) {
                    reads[level - base] -= 1;
                }
            }
        }
    }
    reads
}

/// The matches in `body`, whose first binding takes level `base`, or in
/// any body within it, that are the only reader of the local they take
/// apart. A dead construction does not count as reading its fields.
pub(super) fn sole_readers(program: &Program, body: Body, base: usize) -> Vec<ExprId> {
    let mut readers = Readers {
        program,
        locals: vec![],
        sole: vec![],
    };
    readers.body(body, base);
    readers.sole
}

struct Readers<'a> {
    program: &'a Program,
    /// How often each local in scope is read, and the last match on it.
    locals: Vec<(usize, Option<ExprId>)>,
    sole: Vec<ExprId>,
}

impl Readers<'_> {
    fn body(&mut self, body: Body, base: usize) {
        let bindings = self.program.bindings(body.bindings);
        self.locals.resize(base, (0, None));
        for (level, &expr) in (base..).zip(bindings.iter().chain([&body.tail])) {
            for atom in operands(self.program, expr) {
                self.locals[atom.0.index()].0 += 1;
            }
            if let Expr::Match(on, arms) = self.program.expr(expr) {
                self.locals[on.0.index()].1 = Some(expr);
                for arm in self.program.arms(arms) {
                    self.body(arm.body, level + self.program.fields(arm.ctor).len());
                    self.locals.truncate(level);
                }
            }
            self.locals.push((0, None));
        }
        for at in (0..bindings.len()).rev() {
            let (reads, matched) = self.locals[base + at];
            if reads == 0
                && let Expr::Con(_, fields) = self.program.expr(bindings[at])
            {
                for atom in self.program.atoms(fields) {
                    if atom.0.index() >= base {
                        self.locals[atom.0.index()].0 -= 1;
                    }
                }
            }
            if reads == 1 {
                self.sole.extend(matched);
            }
        }
        self.locals.truncate(base);
    }
}

/// Whether two bodies say the same thing, term for term. Known values
/// are compared by what they are, since equal ones are held apart.
pub(super) fn same_body(program: &Program, a: Body, b: Body) -> bool {
    let (left, right) = (program.bindings(a.bindings), program.bindings(b.bindings));
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(&x, &y)| same_expr(program, x, y))
        && same_expr(program, a.tail, b.tail)
}

pub(super) fn same_expr(program: &Program, a: ExprId, b: ExprId) -> bool {
    match (program.expr(a), program.expr(b)) {
        (Expr::Atom(x), Expr::Atom(y)) => x == y,
        (Expr::Static(x), Expr::Static(y)) => {
            let (x, y) = (program.constant(x), program.constant(y));
            x.owner() == y.owner() && x.encoded() == y.encoded()
        }
        (Expr::Con(x, xs), Expr::Con(y, ys)) => x == y && program.atoms(xs) == program.atoms(ys),
        (Expr::Call(x, xs), Expr::Call(y, ys)) => x == y && program.atoms(xs) == program.atoms(ys),
        (Expr::Match(x, xs), Expr::Match(y, ys)) => {
            let (xs, ys) = (program.arms(xs), program.arms(ys));
            x == y
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(l, r)| l.ctor == r.ctor && same_body(program, l.body, r.body))
        }
        _ => false,
    }
}

/// Whether `deeper`, written after one more local, bound at `level`, than
/// `body`, says the same thing: it reads each local `body` reads from
/// before `level` as itself, each from `level` on one level further, and
/// never reads the local bound at `level`.
pub(super) fn same_body_deeper(program: &Program, body: Body, deeper: Body, level: usize) -> bool {
    let (left, right) = (
        program.bindings(body.bindings),
        program.bindings(deeper.bindings),
    );
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(&x, &y)| same_expr_deeper(program, x, y, level))
        && same_expr_deeper(program, body.tail, deeper.tail, level)
}

fn same_expr_deeper(program: &Program, a: ExprId, b: ExprId, level: usize) -> bool {
    let atom = |x: Atom, y: Atom| {
        let (x, y) = (x.0.index(), y.0.index());
        if x < level { x == y } else { y == x + 1 }
    };
    let atoms = |xs: Range, ys: Range| {
        let (xs, ys) = (program.atoms(xs), program.atoms(ys));
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| atom(x, y))
    };
    match (program.expr(a), program.expr(b)) {
        (Expr::Atom(x), Expr::Atom(y)) => atom(x, y),
        (Expr::Static(_), Expr::Static(_)) => same_expr(program, a, b),
        (Expr::Con(x, xs), Expr::Con(y, ys)) => x == y && atoms(xs, ys),
        (Expr::Call(x, xs), Expr::Call(y, ys)) => x == y && atoms(xs, ys),
        (Expr::Match(x, xs), Expr::Match(y, ys)) => {
            let (xs, ys) = (program.arms(xs), program.arms(ys));
            atom(x, y)
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(l, r)| {
                    l.ctor == r.ctor && same_body_deeper(program, l.body, r.body, level)
                })
        }
        _ => false,
    }
}

/// Check the possible results reached through tail matches.
pub(super) fn tails(p: &Program, e: ExprId, test: &mut impl FnMut(ExprId) -> bool) -> bool {
    match p.expr(e) {
        Expr::Match(_, arms) => p.arms(arms).iter().all(|a| tails(p, a.body.tail, test)),
        _ => test(e),
    }
}
