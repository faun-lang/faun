//! What a pause is outside every task.

use rustc_hash::FxHashMap as HashMap;

use super::calls_of;
use crate::{ConstId, Expr, FnId, Program};

/// Puts `alone` in place of each pause outside a task, and what a function that waited
/// is then known to return in place of its calls. Done before recognition, which a branch
/// on either would hide a loop from.
pub(super) fn leave(program: &mut Program, pause: FnId, waited: &[bool]) {
    for (_, call, args) in calls_of(program, &[pause]) {
        let alone = program.atoms(args)[1];
        program.terms.write(call, Expr::Atom(alone));
    }
    loop {
        crate::canonical(program);
        let known: HashMap<FnId, ConstId> = program
            .function_ids()
            .filter(|id| waited.get(id.index()).copied().unwrap_or(false))
            .filter_map(|id| Some((id, constant_result(program, id)?)))
            .collect();
        let callees: Vec<FnId> = known.keys().copied().collect();
        let calls = calls_of(program, &callees);
        if calls.is_empty() {
            return;
        }
        for (_, call, _) in calls {
            let Expr::Call(callee, _) = program.expr(call) else {
                unreachable!("found as a call")
            };
            program.terms.write(call, Expr::Static(known[&callee]));
        }
    }
}

/// What the function returns, where it does nothing else.
fn constant_result(program: &Program, id: FnId) -> Option<ConstId> {
    let body = program.function(id).body()?;
    match (program.bindings(body.bindings), program.expr(body.tail)) {
        ([], Expr::Static(value)) => Some(value),
        (&[only], Expr::Atom(atom)) if atom.0.index() == program.params(id).len() => {
            match program.expr(only) {
                Expr::Static(value) => Some(value),
                _ => None,
            }
        }
        _ => None,
    }
}
