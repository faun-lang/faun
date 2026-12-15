use barb::{CtorId, Expr, ExprId, FnId, Range};

use super::{Fact, Lowering};

impl Lowering<'_> {
    pub(super) fn ascii_built(&self, expr: ExprId, statics: &[Option<Fact>]) -> bool {
        if self.word_bytes < 4 {
            return false;
        }
        let Expr::Call(function, _) = self.barb.expr(expr) else {
            return false;
        };
        let ty = self.barb.function(function).result;
        if !self.is_byte_sequence(ty) {
            return false;
        }
        self.facts.writes_ascii(self.barb, expr, |seed, empty| {
            matches!(statics[seed.0.index()], Some(Fact::Ascii))
                || statics[seed.0.index()]
                    .as_ref()
                    .and_then(Fact::bytes)
                    .is_some_and(|known| self.barb.constant(known.value).constructor() == empty)
        })
    }

    pub(super) fn ascii_test(
        &self,
        expr: ExprId,
        function: FnId,
        args: Range,
        statics: &[Option<Fact>],
    ) -> Option<CtorId> {
        let &[arg] = self.barb.atoms(args) else {
            return None;
        };
        self.facts.all_below_result(
            self.barb,
            function,
            expr,
            matches!(statics[arg.0.index()], Some(Fact::Ascii)),
        )
    }
}
