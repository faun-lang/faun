//! Stop a fold when no remaining step can change its state.
//!
//! The fold must return its state for the empty input, and each step must match
//! the state before it does any other work. If an arm of that match returns the
//! state unchanged, every later step would do the same. So the recursive call
//! moves into the other arms, whose work still runs in the same order.
//!
//! Two kinds of step are rewritten first so that they match their state first:
//!
//! - A chain such as `(ok & x) & y` is regrouped as `ok & (x & y)`.
//! - A step can test something else and return either the state or one
//!   constant, as in `if x == at then Found else s`. Once the state is that
//!   constant it never changes. The step becomes a match on the state, whose
//!   arm for the constant returns it and skips the pure work of the test.

use super::program::FunctionBody;
use super::walk;
use super::walk::top_match;
use super::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, Range};

pub(super) fn stop(program: &mut Program) {
    let recognised = program.recognised().clone();
    let pure = program.graph().pure(program, &recognised);
    let bodies = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id))
        .filter_map(|id| shorten(program, &pure, id).map(|body| FunctionBody::new(id, body)))
        .collect();
    program.replace_bodies(bodies);
}

fn shorten(program: &mut Program, pure: &[bool], id: FnId) -> Option<Body> {
    let body = program.function(id).body()?;
    let input = top_match(program, body)?;
    let mut arms = program.arms(input.arms).to_vec();
    let [first, second] = &mut arms[..] else {
        return None;
    };
    let (empty, step) = if program.fields(first.ctor).is_empty() {
        (first, second)
    } else {
        (second, first)
    };
    if !program.fields(empty.ctor).is_empty() {
        return None;
    }
    step.body = branch(
        program,
        pure,
        id,
        input.subject,
        empty.body,
        step.body,
        program.fields(step.ctor).len(),
    )?;
    let arms = program.terms.store_arms(&arms);
    let tail = program
        .terms
        .push(Expr::Match(Atom(Local::at(input.subject)), arms));
    Some(program.terms.store_body(&[], tail))
}

pub(super) fn branch(
    program: &mut Program,
    pure: &[bool],
    id: FnId,
    input: usize,
    empty: Body,
    step: Body,
    fields: usize,
) -> Option<Body> {
    let Expr::Atom(state) = program.expr(empty.tail) else {
        return None;
    };
    // The empty constructor has no fields. So if its arm has no bindings
    // either, the state it returns is a parameter.
    if !empty.bindings.is_empty() {
        return None;
    }
    let params = program.params(id).len();
    let level = params + fields;
    let step = prepared(program, pure, id, step, state, level);
    let Expr::Call(callee, args) = program.expr(step.tail) else {
        return None;
    };
    let args = program.atoms(args);
    if callee != id
        || !(params..level).contains(&args[input].0.index())
        || args[state.0.index()].0.index() != level
    {
        return None;
    }
    let mut choices = updates(program, step, state)?;
    let done: Vec<_> = choices
        .iter()
        .filter(|arm| unchanged(program, state, level, arm))
        .map(|arm| arm.ctor)
        .collect();
    if done.is_empty() {
        return None;
    }
    let call = Call {
        id,
        args: args.to_vec(),
        level,
        done,
    };
    call.advance(program, state, &mut choices);
    let choices = program.terms.store_arms(&choices);
    let tail = program.terms.push(Expr::Match(state, choices));
    Some(program.terms.store_body(&[], tail))
}

/// Rewrites the step so that its only binding matches the state. Returns the
/// step as it is now if that isn't possible.
fn prepared(
    program: &mut Program,
    pure: &[bool],
    id: FnId,
    mut step: Body,
    state: Atom,
    level: usize,
) -> Body {
    while updates(program, step, state).is_none()
        && let Some(regrouped) = regrouped(program, step, level)
    {
        step = regrouped;
    }
    if updates(program, step, state).is_none()
        && let Some(settled) = settled(program, pure, id, step, state, level)
    {
        step = settled;
    }
    step
}

fn updates(program: &Program, step: Body, state: Atom) -> Option<Vec<Arm>> {
    let &[update] = program.bindings(step.bindings) else {
        return None;
    };
    let Expr::Match(on, choices) = program.expr(update) else {
        return None;
    };
    (on == state).then(|| program.arms(choices).to_vec())
}

/// Regroups the last two bindings of a step, `a` and `b = match a`, so that
/// `(ok & x) & y` becomes `ok & (x & y)`.
///
/// If an arm of `a` returns a constructor that `b` returns unchanged, that arm
/// doesn't need `b`. The match of `b` moves into the one arm that does. The
/// same work runs in the same order, and the step can then match its state
/// first.
fn regrouped(program: &mut Program, step: Body, level: usize) -> Option<Body> {
    let bindings = program.bindings(step.bindings).to_vec();
    let [prefix @ .., first, second] = &bindings[..] else {
        return None;
    };
    let at = level + prefix.len();
    let (Expr::Match(on, inner), Expr::Match(outer_on, outer)) =
        (program.expr(*second), program.expr(*first))
    else {
        return None;
    };
    let passed: Vec<_> = program
        .arms(inner)
        .iter()
        .filter(|arm| decided(program, arm.body, &[arm.ctor]))
        .map(|arm| arm.ctor)
        .collect();
    if on.0.index() != at || passed.is_empty() {
        return None;
    }
    let arms = moved_into(program, outer, *second, at, &passed)?;
    let mut bindings = prefix.to_vec();
    bindings.push(program.terms.push(Expr::Match(outer_on, arms)));
    let tail = recalled(program, step.tail, |_, a| match a.0.index() {
        read if read == at => None,
        read if read == at + 1 => Some(Atom(Local::at(at))),
        _ => Some(a),
    })?;
    Some(program.terms.store_body(&bindings, tail))
}

/// Moves `then`, a match on the result of `outer`, into the arm of `outer` that
/// isn't decided by `passed`. Returns `None` if there is more than one such
/// arm. `at` is the level that `outer` binds.
fn moved_into(
    program: &mut Program,
    outer: Range,
    then: ExprId,
    at: usize,
    passed: &[CtorId],
) -> Option<Range> {
    let mut arms = program.arms(outer).to_vec();
    let mut moved = arms
        .iter()
        .filter(|arm| !decided(program, arm.body, passed));
    if moved.nth(1).is_some() {
        return None;
    }
    for arm in &mut arms {
        if decided(program, arm.body, passed) {
            continue;
        }
        let mut inside = program.bindings(arm.body.bindings).to_vec();
        let by = program.fields(arm.ctor).len() + inside.len();
        inside.push(arm.body.tail);
        let tail = shifted(program, then, at, by);
        arm.body = program.terms.store_body(&inside, tail);
    }
    Some(program.terms.store_arms(&arms))
}

/// Returns whether `body` only returns one of the constructors in `among`,
/// without fields.
fn decided(program: &Program, body: Body, among: &[CtorId]) -> bool {
    program.bindings(body.bindings).is_empty()
        && constant(program, program.expr(body.tail)).is_some_and(|c| among.contains(&c))
}

/// Copies the call `tail`, passing each argument and its position through
/// `arg`. Returns `None` if `arg` does.
fn recalled(
    program: &mut Program,
    tail: ExprId,
    arg: impl Fn(usize, Atom) -> Option<Atom>,
) -> Option<ExprId> {
    let Expr::Call(callee, args) = program.expr(tail) else {
        return None;
    };
    let args = program
        .atoms(args)
        .iter()
        .enumerate()
        .map(|(i, &a)| arg(i, a))
        .collect::<Option<Vec<_>>>()?;
    let args = program.terms.store_atoms(args.into_iter());
    Some(program.terms.push(Expr::Call(callee, args)))
}

/// Rewrites a step whose last binding matches a test that doesn't read the
/// state, if each arm returns the state or one constant `K` without fields.
///
/// Once the state is `K`, every arm returns `K` again. The new step has one
/// binding, a match on the state. It returns `K` for `K` and does the original
/// work for the other constructors.
fn settled(
    program: &mut Program,
    pure: &[bool],
    id: FnId,
    step: Body,
    state: Atom,
    level: usize,
) -> Option<Body> {
    let bindings = program.bindings(step.bindings).to_vec();
    let (&update, work) = bindings.split_last()?;
    let (settled, ctors) = absorbed(program, pure, id, update, work, state, level)?;
    let next = level + work.len();
    let tail = recalled(program, step.tail, |i, a| match a.0.index() {
        _ if i == state.0.index() => (a.0.index() == next).then(|| Atom(Local::at(level))),
        read if read >= level => None,
        _ => Some(a),
    })?;
    let mut choices = Vec::new();
    for ctor in ctors {
        let body = if ctor == settled {
            let none = program.terms.store_atoms(std::iter::empty());
            let tail = program.terms.push(Expr::Con(settled, none));
            program.terms.store_body(&[], tail)
        } else {
            let by = program.fields(ctor).len();
            deeper(program, work, update, level, by)
        };
        choices.push(Arm { ctor, body });
    }
    let choices = program.terms.store_arms(&choices);
    let update = program.terms.push(Expr::Match(state, choices));
    Some(program.terms.store_body(&[update], tail))
}

/// Returns the constant that `update` can't leave, and every constructor of the
/// state.
///
/// `update` must match the result of `work`, which must be pure and not read
/// the state. Each arm must return either the state or the constant.
fn absorbed(
    program: &Program,
    pure: &[bool],
    id: FnId,
    update: ExprId,
    work: &[ExprId],
    state: Atom,
    level: usize,
) -> Option<(CtorId, Vec<CtorId>)> {
    let Expr::Match(test, arms) = program.expr(update) else {
        return None;
    };
    let settled = program
        .arms(arms)
        .iter()
        .find_map(|arm| constant(program, program.expr(arm.body.tail)))?;
    let ty = program.params(id)[state.0.index()];
    let ctors: Vec<_> = (0..program.ctors(ty).len())
        .map(|tag| program.ctor_at(ty, u32::try_from(tag).expect("a tag fits")))
        .collect();
    let kept = program.arms(arms).iter().all(|arm| {
        let arm = Arm {
            ctor: settled,
            body: arm.body,
        };
        unchanged(program, state, level, &arm)
    });
    let work_reads = walk::nested(program, work.iter().copied()).any(|expr| {
        walk::operands(program, expr).any(|a| a == state)
            || matches!(program.expr(expr), Expr::Call(callee, _) if !pure[callee.index()])
    });
    if test == state
        || !kept
        || work_reads
        || !ctors.contains(&settled)
        || !program.fields(settled).is_empty()
    {
        return None;
    }
    Some((settled, ctors))
}

/// Returns a body of `bindings` and `tail` in which every local from `level` on
/// is `by` levels deeper.
fn deeper(
    program: &mut Program,
    bindings: &[ExprId],
    tail: ExprId,
    level: usize,
    by: usize,
) -> Body {
    let bindings: Vec<_> = bindings
        .iter()
        .map(|&expr| shifted(program, expr, level, by))
        .collect();
    let tail = shifted(program, tail, level, by);
    program.terms.store_body(&bindings, tail)
}

/// Returns the constructor if `expr` builds a value without fields.
fn constant(program: &Program, expr: Expr) -> Option<CtorId> {
    match expr {
        Expr::Con(ctor, fields) if program.atoms(fields).is_empty() => Some(ctor),
        Expr::Static(value) => Some(program.constant(value).constructor()),
        _ => None,
    }
}

/// Copies `expr` into an arm with `by` fields. The fields take the levels from
/// `level` on, so every local from there moves up by `by`.
fn shifted(program: &mut Program, expr: ExprId, level: usize, by: usize) -> ExprId {
    let atom = |a: Atom| {
        if a.0.index() < level {
            a
        } else {
            Atom(Local::at(a.0.index() + by))
        }
    };
    let copied = match program.expr(expr) {
        Expr::Atom(a) => Expr::Atom(atom(a)),
        Expr::Static(value) => Expr::Static(value),
        Expr::Con(ctor, fields) => {
            let fields = program.atoms(fields).to_vec();
            Expr::Con(
                ctor,
                program.terms.store_atoms(fields.into_iter().map(atom)),
            )
        }
        Expr::Call(callee, args) => {
            let args = program.atoms(args).to_vec();
            Expr::Call(
                callee,
                program.terms.store_atoms(args.into_iter().map(atom)),
            )
        }
        Expr::Match(on, arms) => {
            let mut arms = program.arms(arms).to_vec();
            for arm in &mut arms {
                let bindings = program.bindings(arm.body.bindings).to_vec();
                arm.body = deeper(program, &bindings, arm.body.tail, level, by);
            }
            Expr::Match(atom(on), program.terms.store_arms(&arms))
        }
    };
    program.terms.push(copied)
}

fn unchanged(program: &Program, state: Atom, level: usize, arm: &Arm) -> bool {
    if !arm.body.bindings.is_empty() {
        return false;
    }
    match program.expr(arm.body.tail) {
        Expr::Atom(a) => a == state,
        Expr::Con(ctor, fields) => {
            ctor == arm.ctor
                && program
                    .atoms(fields)
                    .iter()
                    .enumerate()
                    .all(|(i, a)| a.0.index() == level + i)
        }
        Expr::Static(value) => {
            program.fields(arm.ctor).is_empty() && program.constant(value).constructor() == arm.ctor
        }
        _ => false,
    }
}

struct Call {
    id: FnId,
    args: Vec<Atom>,
    level: usize,
    done: Vec<CtorId>,
}

impl Call {
    fn finishes(&self, program: &Program, tail: ExprId) -> bool {
        match program.expr(tail) {
            Expr::Con(ctor, _) => self.done.contains(&ctor),
            Expr::Static(value) => self.done.contains(&program.constant(value).constructor()),
            _ => false,
        }
    }

    fn advance(&self, program: &mut Program, state: Atom, choices: &mut [Arm]) {
        for i in 0..choices.len() {
            let arm = choices[i];
            if self.done.contains(&arm.ctor) {
                continue;
            }
            if self.done.len() + 1 == choices.len() && program.fields(arm.ctor).is_empty() {
                choices[i].body = self.decide(program, state, arm.body, choices);
                return;
            }
            self.resume(program, &mut choices[i]);
        }
    }

    // Only one value of the state continues the fold. Testing the new state
    // here stops the fold before a fused producer looks for another element.
    // The recursive call passes the old state, which is known in this arm, so
    // specialization can remove the test at the start of the next iteration.
    fn decide(&self, program: &mut Program, state: Atom, body: Body, choices: &[Arm]) -> Body {
        let mut bindings = program.bindings(body.bindings).to_vec();
        let next = Atom(Local::at(self.level + bindings.len()));
        bindings.push(body.tail);
        let again = self.recur(program, state);
        let result = program.terms.push(Expr::Atom(next));
        let mut arms = choices.to_vec();
        for arm in &mut arms {
            let tail = if self.done.contains(&arm.ctor) {
                result
            } else {
                again
            };
            arm.body = program.terms.store_body(&[], tail);
        }
        let arms = program.terms.store_arms(&arms);
        let tail = program.terms.push(Expr::Match(next, arms));
        program.terms.store_body(&bindings, tail)
    }

    // Move the call into the arms only if at most one path needs it, so that it
    // isn't duplicated.
    fn resume(&self, program: &mut Program, arm: &mut Arm) {
        if super::flow::tails(program, arm.body)
            .into_iter()
            .filter(|&tail| !self.finishes(program, tail))
            .nth(1)
            .is_none()
        {
            self.exits(program, self.level, arm);
        } else {
            self.continue_with(program, self.level, arm);
        }
    }

    fn exits(&self, program: &mut Program, base: usize, arm: &mut Arm) {
        let Expr::Match(on, choices) = program.expr(arm.body.tail) else {
            return self.continue_with(program, base, arm);
        };
        let level =
            base + program.fields(arm.ctor).len() + program.bindings(arm.body.bindings).len();
        let mut choices = program.arms(choices).to_vec();
        for choice in &mut choices {
            self.exits(program, level, choice);
        }
        let arms = program.terms.store_arms(&choices);
        arm.body.tail = program.terms.push(Expr::Match(on, arms));
    }

    fn continue_with(&self, program: &mut Program, base: usize, arm: &mut Arm) {
        if self.finishes(program, arm.body.tail) {
            return;
        }
        let mut bindings = program.bindings(arm.body.bindings).to_vec();
        let next = Atom(Local::at(
            base + program.fields(arm.ctor).len() + bindings.len(),
        ));
        bindings.push(arm.body.tail);
        let tail = self.recur(program, next);
        arm.body = program.terms.store_body(&bindings, tail);
    }

    fn recur(&self, program: &mut Program, next: Atom) -> ExprId {
        let args = program.terms.store_atoms(
            self.args
                .iter()
                .map(|&a| if a.0.index() == self.level { next } else { a }),
        );
        program.terms.push(Expr::Call(self.id, args))
    }
}
