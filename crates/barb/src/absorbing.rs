//! Stop a fold when every remaining step returns the same state.
//!
//! The empty arm returns the state. Each other step matches it before doing
//! any work. An arm that just returns that state will do so again on every
//! smaller input, without calling anything or even inspecting the element.
//! Move the recursive call into the other arms, keeping their work eager.

use super::program::FunctionBody;
use super::walk::top_match;
use super::{Arm, Atom, Body, Expr, FnId, Local, Program};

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
    if !program.fields(empty.ctor).is_empty() || !empty.body.bindings.is_empty() {
        return None;
    }
    let Expr::Atom(state) = program.expr(empty.body.tail) else {
        return None;
    };
    step.body = branch(program, id, input.subject, state, step)?;
    let arms = program.terms.store_arms(&arms);
    let tail = program
        .terms
        .push(Expr::Match(Atom(Local::at(input.subject)), arms));
    Some(program.terms.store_body(&[], tail))
}

fn branch(program: &mut Program, id: FnId, input: usize, state: Atom, step: &Arm) -> Option<Body> {
    let params = program.params(id).len();
    let level = params + program.fields(step.ctor).len();
    let Expr::Call(callee, args) = program.expr(step.body.tail) else {
        return None;
    };
    let args = program.atoms(args);
    if callee != id
        || !(params..level).contains(&args[input].0.index())
        || args[state.0.index()].0.index() != level
    {
        return None;
    }
    let &[update] = program.bindings(step.body.bindings) else {
        return None;
    };
    let Expr::Match(on, choices) = program.expr(update) else {
        return None;
    };
    if on != state {
        return None;
    }
    let mut choices = program.arms(choices).to_vec();
    if !choices
        .iter()
        .any(|arm| unchanged(program, state, level, arm))
    {
        return None;
    }
    let args = args.to_vec();
    for arm in &mut choices {
        if !unchanged(program, state, level, arm) {
            arm.body = recur(program, id, &args, level, arm);
        }
    }
    let choices = program.terms.store_arms(&choices);
    let tail = program.terms.push(Expr::Match(state, choices));
    Some(program.terms.store_body(&[], tail))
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

fn recur(program: &mut Program, id: FnId, args: &[Atom], level: usize, arm: &Arm) -> Body {
    let mut bindings = program.bindings(arm.body.bindings).to_vec();
    let next = Atom(Local::at(
        level + program.fields(arm.ctor).len() + bindings.len(),
    ));
    bindings.push(arm.body.tail);
    let args = program.terms.store_atoms(
        args.iter()
            .map(|&a| if a.0.index() == level { next } else { a }),
    );
    let tail = program.terms.push(Expr::Call(id, args));
    program.terms.store_body(&bindings, tail)
}
