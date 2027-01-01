//! What a pause is outside every task.

use rustc_hash::FxHashMap as HashMap;

use super::{calls_of, constant_result};
use crate::{ConstId, Expr, FnId, Program};

/// Puts what a function that waited is then known to return in place of its calls. Done
/// before recognition, which a branch on it would hide a loop from.
pub(super) fn leave(program: &mut Program, waited: &[bool]) {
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
