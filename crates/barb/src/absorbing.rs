//! Stop a fold when every remaining step returns the same state.
//!
//! The empty arm returns the state. Each other step matches it before doing
//! any work. An arm that just returns that state will do so again on every
//! smaller input, without calling anything or even inspecting the element.
//! Move the recursive call into the other arms, keeping their work eager.

use super::program::FunctionBody;
use super::walk::top_match;
use super::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program};

pub(super) fn stop(program: &mut Program) {
    let recognised = program.recognised().clone();
    let bodies = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id))
        .filter_map(|id| shorten(program, id).map(|body| FunctionBody::new(id, body)))
        .collect();
    program.replace_bodies(bodies);
}

fn shorten(program: &mut Program, id: FnId) -> Option<Body> {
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
    id: FnId,
    input: usize,
    empty: Body,
    step: Body,
    fields: usize,
) -> Option<Body> {
    let Expr::Atom(state) = program.expr(empty.tail) else {
        return None;
    };
    let params = program.params(id).len();
    let level = params + fields;
    let Expr::Call(callee, args) = program.expr(step.tail) else {
        return None;
    };
    let args = program.atoms(args);
    if !empty.bindings.is_empty()
        || callee != id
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

fn updates(program: &Program, step: Body, state: Atom) -> Option<Vec<Arm>> {
    let &[update] = program.bindings(step.bindings) else {
        return None;
    };
    let Expr::Match(on, choices) = program.expr(update) else {
        return None;
    };
    (on == state).then(|| program.arms(choices).to_vec())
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

    // Only one value can continue. Test the update now, before a fused
    // producer searches for another element. Passing the old state on the
    // back edge lets specialization remove the test of the incoming state.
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

    // Split explicit exits only when at most one path needs the recursive call.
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
