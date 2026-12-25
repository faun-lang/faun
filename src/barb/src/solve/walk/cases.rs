//! What an arm proves of the fields it binds, said of the value it
//! matched, so that it still holds where the arm has been left.
//!
//! ```text
//! small = match n            # Pos holds up to 9, and NegSucc up to 4
//!   Pos(p) => p < 10
//!   NegSucc(p) => p < 5
//! ```

use super::{Arm, Constraint, Field, FunctionWalk, Said, Test, Var, bounds_of};
use crate::Bounds;
use crate::domain::Bound;
use crate::solve::state::CaseField;

impl FunctionWalk<'_> {
    /// `said` within `arm` of `on`, whose fields begin at `level`, of what
    /// stays in scope after it.
    pub(super) fn outlasting(&self, said: Said, on: Var, arm: &Arm, level: Var) -> Option<Said> {
        let is_field = |at: Var| (level..level + arm.fields.len()).contains(&at);
        match said {
            Said::Within(at, bounds) if is_field(at) => case_field(on, arm, at - level, bounds),
            Said::Holds(Constraint { x, y, bound }) if is_field(x) && self.known(y).is_some() => {
                let most = self.known(y)?.checked_add(bound)?;
                case_field(on, arm, x - level, bounds_of(None, Some(most)))
            }
            Said::Holds(Constraint { x, y, bound }) if is_field(y) && self.known(x).is_some() => {
                let least = self.known(x)?.checked_sub(bound)?;
                case_field(on, arm, y - level, bounds_of(Some(least), None))
            }
            Said::Holds(Constraint { x, y, .. }) | Said::Shift(Constraint { x, y, .. }) => {
                (x < level && y < level).then_some(said)
            }
            Said::Within(at, _) => (at < level).then_some(said),
            Said::Case(field) => (field.value < level).then_some(said),
            Said::Differ(a, b) => (a < level && b < level).then_some(said),
        }
    }

    /// The number `value` is, where it is a constant still in scope.
    fn known(&self, value: Var) -> Option<Bound> {
        let exact = self.exact.get(value).copied().flatten()?;
        Bound::try_from(exact).ok()
    }
}

fn case_field(on: Var, arm: &Arm, at: usize, bounds: Bounds) -> Option<Said> {
    let tag = match arm.test {
        Test::Tag(tag) => Some(tag),
        Test::Wrapper => None,
        Test::Empty | Test::Step(_) => return None,
    };
    matches!(arm.fields[at].field, Field::Slot { .. }).then_some(Said::Case(CaseField {
        value: on,
        ctor: arm.ctor,
        tag,
        at,
        bounds,
    }))
}
