//! What a loop does for the requests that no task of the program makes.
//!
//! A target's loop has a case for every request. Those for the ones that the program never
//! makes are never reached, and left in place they would keep what they call.

use rustc_hash::FxHashMap as HashMap;

use super::{Routines, constructors, only, stored};
use crate::{Arm, Atom, Body, CtorId, Expr, FnId, Program, TypeId};

/// Puts a call that is never made in each of those cases that gives a function's result.
pub(super) fn leave_out(program: &mut Program, routines: &mut Routines) {
    let is_asked = |ctor| routines.requests.iter().any(|(_, each)| each.ctor == ctor);
    let unasked: Vec<CtorId> = constructors(program, routines.step)
        .filter(|&ctor| program.fields(ctor).last() == Some(&routines.task) && !is_asked(ctor))
        .collect();
    if unasked.is_empty() {
        return;
    }
    let mut leaving = Leaving {
        step: routines.step,
        unasked,
        never: HashMap::default(),
    };
    for id in program.function_ids() {
        if let Some(body) = program.function(id).body() {
            let result = program.function(id).result;
            leaving.leave(program, body, result);
        }
    }
    routines.waits.resize(program.functions().len(), false);
}

struct Leaving {
    step: TypeId,
    unasked: Vec<CtorId>,
    /// For each result, a function that calls itself.
    never: HashMap<TypeId, FnId>,
}

impl Leaving {
    fn leave(&mut self, program: &mut Program, body: Body, result: TypeId) {
        let Expr::Match(on, range) = program.expr(body.tail) else {
            return;
        };
        let mut arms: Vec<Arm> = program.arms(range).to_vec();
        let mut is_changed = false;
        for arm in &mut arms {
            if self.unasked.contains(&arm.ctor) {
                arm.body = self.never(program, on, result);
                is_changed = true;
            } else {
                self.leave(program, arm.body, result);
            }
        }
        if is_changed {
            let arms = program.terms.store_arms(&arms);
            program.write(body.tail, Expr::Match(on, arms));
        }
    }

    fn never(&mut self, program: &mut Program, step: Atom, result: TypeId) -> Body {
        let id = *self.never.entry(result).or_insert_with(|| {
            let id = program.declare("never", &[self.step], result);
            let args = stored(program, &[Atom::at(0)]);
            let body = only(program, Expr::Call(id, args));
            program.replace_body(id, body);
            id
        });
        let args = stored(program, &[step]);
        only(program, Expr::Call(id, args))
    }
}
