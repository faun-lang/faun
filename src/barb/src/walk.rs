//! Iterators and comparisons for terms that don't need to know what each local
//! contains.
//!
//! A pass that only asks which definitions are called or which locals are read
//! can use these functions. It then doesn't have to walk the arms of matches
//! itself.

use super::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Program, Range, TypeShape};

/// Returns every expression in `roots` and in the arms of their matches, at any
/// depth. A match comes before its arms, and everything else is in program
/// order.
pub(super) fn nested(
    program: &Program,
    roots: impl IntoIterator<Item = ExprId>,
) -> impl Iterator<Item = ExprId> {
    let mut roots = roots.into_iter();
    let mut waiting = Vec::new();
    std::iter::from_fn(move || {
        let id = waiting.pop().or_else(|| roots.next())?;
        if let Expr::Match(_, arms) = program.expr(id) {
            for arm in program.arms(arms).iter().rev() {
                waiting.extend(program.expressions(arm.body).rev());
            }
        }
        Some(id)
    })
}

pub(super) fn within(program: &Program, body: Body) -> impl Iterator<Item = ExprId> {
    nested(program, program.expressions(body))
}

/// Rewriting by expression ID is safe only when the site occurs once.
pub(super) fn unique(p: &Program, body: Body, site: ExprId) -> bool {
    within(p, body).filter(|&e| e == site).count() == 1
}

pub(super) fn calls(program: &Program, body: Body, id: FnId) -> bool {
    within(program, body)
        .any(|expr| matches!(program.expr(expr), Expr::Call(callee, _) if callee == id))
}

/// Returns the locals that `id` reads directly, without those read in its arms.
pub(super) fn operands(program: &Program, id: ExprId) -> impl Iterator<Item = Atom> + '_ {
    let (one, many) = match program.expr(id) {
        Expr::Atom(atom) | Expr::Match(atom, _) => (Some(atom), &[][..]),
        Expr::Static(_) => (None, &[][..]),
        Expr::Con(_, args) | Expr::Call(_, args) => (None, program.atoms(args)),
    };
    one.into_iter().chain(many.iter().copied())
}

/// Returns how many times `exprs` read local `level`. The local must be bound
/// before all of `exprs`. Arms only bind levels above it, so its level is the
/// same everywhere.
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

/// Returns the subject and arms of a body that consists of a single match. The
/// body has no bindings, so if it is a function's body the subject is a
/// parameter.
pub(super) fn top_match(program: &Program, body: Body) -> Option<TopMatch> {
    if !body.bindings.is_empty() {
        return None;
    }
    let (Atom(on), arms) = program.expr(body.tail).matched()?;
    Some(TopMatch {
        subject: on.index(),
        arms,
    })
}

/// The initial match of a walk over a list or a natural number. Keep the
/// original arm order for rewriting, and identify the base and step by tag.
pub(super) struct Spine {
    pub(super) subject: usize,
    pub(super) arms: Range,
    pub(super) done: Arm,
    pub(super) step: Arm,
    pub(super) recursive: usize,
}

pub(super) fn spine(p: &Program, id: FnId) -> Option<Spine> {
    let TopMatch { subject, arms } = top_match(p, p.function(id).body()?)?;
    let (TypeShape::Natural {
        empty,
        push,
        recursive,
    }
    | TypeShape::Sequence {
        empty,
        push,
        recursive,
        ..
    }) = super::type_shape(p, p.params(id)[subject])
    else {
        return None;
    };
    let [done, step] = split_arms(p, arms, empty, push)?;
    Some(Spine {
        subject,
        arms,
        done,
        step,
        recursive,
    })
}

/// A match on a natural parameter, with the zero case first. The caller
/// checks how the successor arm uses the predecessor.
pub(super) fn countdown(p: &Program, id: FnId, body: Body) -> Option<(usize, [Body; 2])> {
    let TopMatch { subject, arms } = top_match(p, body)?;
    let (zero, succ) = super::arithmetic::natural(p, p.params(id)[subject])?;
    Some((
        subject,
        split_arms(p, arms, zero, succ)?.map(|arm| arm.body),
    ))
}

/// Returns the arms for `first` and `second`, in that order. Returns `None` if
/// the match has other arms.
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

/// Returns the expression that binds local `level`, if that is a binding of
/// `body`. The first binding of `body` has level `base`.
pub(super) fn bound(program: &Program, body: Body, base: usize, level: usize) -> Option<ExprId> {
    let at = level.checked_sub(base)?;
    program.bindings(body.bindings).get(at).copied()
}

/// Whether an expression neither calls a function nor matches.
pub(super) fn builds_value(program: &Program, id: ExprId) -> bool {
    matches!(
        program.expr(id),
        Expr::Atom(_) | Expr::Con(..) | Expr::Static(_)
    )
}

/// Returns how often each binding of `body` is read. The fields of a
/// construction that is never read don't count.
pub(super) fn live_reads(program: &Program, body: Body, base: usize) -> Vec<usize> {
    let bindings = program.bindings(body.bindings);
    let mut reads = vec![0; bindings.len()];
    for (at, expr) in program.expressions(body).enumerate() {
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

#[derive(Default)]
pub(super) struct Readers {
    /// The number of reads of each local in scope, and the last match on it.
    locals: Vec<(usize, Option<ExprId>)>,
    sole: Vec<ExprId>,
}

impl Readers {
    /// Finds the matches in `body`, at any depth, that are the only reader of
    /// their subject.
    ///
    /// The subject must be a binding. The fields of a construction that is never
    /// read don't count as read. `base` is the level of the first binding.
    pub(super) fn find(&mut self, program: &Program, body: Body, base: usize) {
        self.locals.clear();
        self.sole.clear();
        self.body(program, body, base);
        self.sole.sort_unstable();
    }

    pub(super) fn contains(&self, id: ExprId) -> bool {
        self.sole.binary_search(&id).is_ok()
    }

    fn body(&mut self, program: &Program, body: Body, base: usize) {
        let bindings = program.bindings(body.bindings);
        self.locals.resize(base, (0, None));
        for (level, &expr) in (base..).zip(bindings.iter().chain([&body.tail])) {
            for atom in operands(program, expr) {
                self.locals[atom.0.index()].0 += 1;
            }
            if let Expr::Match(on, arms) = program.expr(expr) {
                self.locals[on.0.index()].1 = Some(expr);
                for arm in program.arms(arms) {
                    self.body(program, arm.body, level + program.fields(arm.ctor).len());
                    self.locals.truncate(level);
                }
            }
            self.locals.push((0, None));
        }
        for at in (0..bindings.len()).rev() {
            let (reads, matched) = self.locals[base + at];
            if reads == 0
                && let Expr::Con(_, fields) = program.expr(bindings[at])
            {
                for atom in program.atoms(fields) {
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

/// Returns whether two bodies are the same term. Constants are compared by
/// value, because equal constants can have different IDs.
pub(super) fn same_body(program: &Program, a: Body, b: Body) -> bool {
    same_body_by(program, a, b, |x, y| x == y)
}

/// Returns whether `deeper` is the same term as `body`, but written with one
/// more local in scope at `level`.
///
/// Locals from `level` on must be one level higher in `deeper`, and `deeper`
/// must not read the extra local.
pub(super) fn same_body_deeper(program: &Program, body: Body, deeper: Body, level: usize) -> bool {
    same_body_by(program, body, deeper, |x, y| {
        let (x, y) = (x.0.index(), y.0.index());
        if x < level { x == y } else { y == x + 1 }
    })
}

fn same_body_by(
    program: &Program,
    a: Body,
    b: Body,
    atom: impl Fn(Atom, Atom) -> bool + Copy,
) -> bool {
    a.bindings.len() == b.bindings.len()
        && program
            .expressions(a)
            .zip(program.expressions(b))
            .all(|(x, y)| same_expr_by(program, x, y, atom))
}

fn same_expr_by(
    program: &Program,
    a: ExprId,
    b: ExprId,
    atom: impl Fn(Atom, Atom) -> bool + Copy,
) -> bool {
    let atoms = |xs: Range, ys: Range| {
        let (xs, ys) = (program.atoms(xs), program.atoms(ys));
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| atom(x, y))
    };
    match (program.expr(a), program.expr(b)) {
        (Expr::Atom(x), Expr::Atom(y)) => atom(x, y),
        (Expr::Static(x), Expr::Static(y)) => {
            let (x, y) = (program.constant(x), program.constant(y));
            x.owner() == y.owner() && x.encoded() == y.encoded()
        }
        (Expr::Con(x, xs), Expr::Con(y, ys)) => x == y && atoms(xs, ys),
        (Expr::Call(x, xs), Expr::Call(y, ys)) => x == y && atoms(xs, ys),
        (Expr::Match(x, xs), Expr::Match(y, ys)) => {
            let (xs, ys) = (program.arms(xs), program.arms(ys));
            atom(x, y)
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(l, r)| l.ctor == r.ctor && same_body_by(program, l.body, r.body, atom))
        }
        _ => false,
    }
}

/// Returns whether `test` is true of every result that `e` can have through
/// tail matches.
pub(super) fn tails(p: &Program, e: ExprId, test: &mut impl FnMut(ExprId) -> bool) -> bool {
    match p.expr(e) {
        Expr::Match(_, arms) => p.arms(arms).iter().all(|a| tails(p, a.body.tail, test)),
        _ => test(e),
    }
}
