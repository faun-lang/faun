//! Which expressions may go unevaluated where nothing reads them.

use rustc_hash::FxHashMap as HashMap;

use super::facts::Recognised;
use super::{Expr, ExprId, FnId, Program, SequenceOperation};

/// Which expressions may go unevaluated where nothing reads them.
pub(super) struct Inert {
    /// Indexed by definition: see [`super::calls::Graph::pure`].
    pure: Vec<bool>,
    sequences: Vec<Option<SequenceOperation>>,
    known: HashMap<ExprId, bool>,
}

impl Inert {
    pub(super) fn of(program: &Program, recognised: &Recognised) -> Self {
        Self {
            pure: program.graph().pure(program, recognised),
            sequences: recognised.sequences.clone(),
            known: HashMap::default(),
        }
    }

    pub(super) fn is_pure(&self, called: FnId) -> bool {
        self.pure[called.index()]
    }

    pub(super) fn writes(&self, called: FnId) -> bool {
        matches!(
            self.sequences[called.index()],
            Some(
                SequenceOperation::Replace
                    | SequenceOperation::Append
                    | SequenceOperation::Prepend
                    | SequenceOperation::ReverseOnto
            )
        )
    }

    pub(super) fn views(&self, called: FnId) -> bool {
        matches!(
            self.sequences[called.index()],
            Some(SequenceOperation::Drop | SequenceOperation::Take)
        )
    }

    pub(super) fn is(&mut self, program: &Program, id: ExprId) -> bool {
        if let Some(&known) = self.known.get(&id) {
            return known;
        }
        let inert = match program.expr(id) {
            Expr::Call(called, _) => self.is_pure(called),
            Expr::Match(_, arms) => program.arms(arms).iter().all(|arm| {
                program
                    .bindings(arm.body.bindings)
                    .iter()
                    .chain([&arm.body.tail])
                    .all(|&inner| self.is(program, inner))
            }),
            Expr::Atom(..) | Expr::Static(..) | Expr::Con(..) => true,
        };
        self.known.insert(id, inert);
        inert
    }
}
