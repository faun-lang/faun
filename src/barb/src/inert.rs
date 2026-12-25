//! Find expressions that can be removed when their result is unused.

use rustc_hash::FxHashMap as HashMap;

use super::recognised::Recognised;
use super::{Expr, ExprId, FnId, Program};

/// Finds inert expressions, which can be removed if nothing uses their result.
///
/// `length(list)` is inert. A call that prints is not, and neither is a match
/// with such a call in any arm. [`super::calls::Graph::pure`] decides which
/// calls qualify.
pub(super) struct Inert<'a> {
    program: &'a Program,
    /// Indexed by function.
    pure: Vec<bool>,
    known: HashMap<ExprId, bool>,
}

impl<'a> Inert<'a> {
    pub(super) fn of(program: &'a Program, recognised: &Recognised) -> Self {
        Self {
            program,
            pure: program.graph().pure(program, recognised),
            known: HashMap::default(),
        }
    }

    pub(super) fn is_pure(&self, called: FnId) -> bool {
        self.pure[called.index()]
    }

    pub(super) fn is(&mut self, id: ExprId) -> bool {
        if let Some(&known) = self.known.get(&id) {
            return known;
        }
        let program = self.program;
        let inert = match program.expr(id) {
            Expr::Call(called, _) => self.is_pure(called),
            Expr::Match(_, arms) => program.arms(arms).iter().all(|arm| {
                program
                    .bindings(arm.body.bindings)
                    .iter()
                    .chain([&arm.body.tail])
                    .all(|&inner| self.is(inner))
            }),
            Expr::Atom(..) | Expr::Static(..) | Expr::Con(..) => true,
        };
        self.known.insert(id, inert);
        inert
    }
}
