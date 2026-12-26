//! A binding is closed if every value it reads is fixed and every call is
//! pure. For a loop the fixed inputs are parameters passed back unchanged.
//! For a helper they are the arguments supplied by specialization.

use super::{Arm, Branch, Call, ConstId, CtorId, Domain, Evaluation, ExprId, FnId, Program};
use crate::{TypeShape, pure::Pure, type_shape};

#[derive(Clone, Copy)]
pub(crate) enum Level {
    Open,
    Given,
    Closed {
        expr: ExprId,
        work: bool,
        given: bool,
    },
}

impl Level {
    pub(crate) fn parameters(count: usize, fixed: impl Fn(usize) -> bool) -> Vec<Self> {
        (0..count)
            .map(|i| if fixed(i) { Self::Given } else { Self::Open })
            .collect()
    }
}

struct Dependencies<'a> {
    program: &'a Program,
    pure: &'a Pure,
    expr: ExprId,
    work: bool,
    given: bool,
}

impl Dependencies<'_> {
    const fn value(&self) -> Level {
        Level::Closed {
            expr: self.expr,
            work: self.work,
            given: self.given,
        }
    }

    const fn include(&mut self, value: Level) -> Option<()> {
        match value {
            Level::Open => return None,
            Level::Given => self.given = true,
            Level::Closed { work, given, .. } => {
                self.work |= work;
                self.given |= given;
            }
        }
        Some(())
    }
}

pub(crate) fn closed(
    program: &Program,
    pure: &Pure,
    expr: ExprId,
    scope: &mut Vec<Level>,
) -> Level {
    let mark = scope.len();
    let mut deps = Dependencies {
        program,
        pure,
        expr,
        work: false,
        given: false,
    };
    let result = Evaluation::new(program, &mut deps, super::STEP_WORK, 0).expr(expr, scope);
    // A failing arm can leave its locals in scope.
    scope.truncate(mark);
    result.map_or(Level::Open, |_| deps.value())
}

impl Domain for Dependencies<'_> {
    type Value = Level;

    fn read(&mut self, value: &Level, remaining: &mut usize) -> Option<Level> {
        *remaining = remaining.checked_sub(1)?;
        self.include(*value)?;
        Some(*value)
    }

    fn constant(&mut self, _: ConstId) -> Option<Level> {
        Some(self.value())
    }

    fn construct(&mut self, _: CtorId, _: Vec<Level>) -> Option<Level> {
        Some(self.value())
    }

    fn call(&mut self, f: FnId, args: Vec<Level>, _: usize) -> Option<Call<Level>> {
        if !self.pure.contains(f)
            || type_shape(self.program, self.program.function(f).result) == TypeShape::Uninhabited
        {
            return None;
        }
        self.work |= !args.is_empty();
        Some(Call::Return(self.value()))
    }

    fn branch(&mut self, value: &Level, _: &[Arm]) -> Option<Branch<Level>> {
        self.include(*value)?;
        // Whichever arm runs, its fields are fixed. Check all arms, including
        // unused bindings, for effects and reads of changing inputs.
        Some(Branch::Visit(None, self.value()))
    }
}
