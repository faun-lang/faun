//! Which expressions may go unevaluated where nothing reads them.

use rustc_hash::FxHashMap as HashMap;

use super::facts::Recognised;
use super::{Expr, ExprId, FnId, Program};

/// An expression is inert where returning is all it does: it reaches no
/// observable routine, in any arm.
pub(super) struct Inert<'a> {
    program: &'a Program,
    /// Indexed by definition: see [`super::calls::Graph::pure`].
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
