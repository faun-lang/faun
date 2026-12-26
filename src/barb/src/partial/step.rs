//! Plan one arm before unfolding a walk. A symbol is just the index of
//! an outer field. Look up its tag only if the body matches on it.

use super::{Arm, Branch, Call, ConstId, CtorId, Domain, FnId, Program};

type Field = Option<usize>;

pub(crate) enum Input<'a> {
    Fold(usize),
    Tree(&'a dyn Fn(usize) -> Option<CtorId>),
}

struct Step<'a> {
    walk: FnId,
    subject: usize,
    input: Input<'a>,
    reads: usize,
    children: Vec<usize>,
    helper: &'a mut dyn FnMut(FnId) -> Option<()>,
}

/// A tree can descend into any direct child. A fold must use its tail
/// exclusively as the subject of recursive calls.
pub(crate) fn step(
    program: &Program,
    walk: FnId,
    subject: usize,
    arm: Arm,
    input: Input<'_>,
    mut helper: impl FnMut(FnId) -> Option<()>,
) -> Option<Vec<usize>> {
    let params = program.params(walk).len();
    let fields = program.fields(arm.ctor).len();
    let remaining = 1024usize.checked_sub(params + fields)?;
    let mut args = vec![None; params];
    args.extend((0..fields).map(Some));
    let mut step = Step {
        walk,
        subject,
        input,
        reads: 0,
        children: vec![],
        helper: &mut helper,
    };
    super::run(program, &mut step, arm.body, args, remaining, 0)?;
    if matches!(step.input, Input::Fold(_))
        && (step.reads == 0 || step.reads != step.children.len())
    {
        return None;
    }
    Some(step.children)
}

impl Domain for Step<'_> {
    type Value = Field;

    fn read(&mut self, value: &Field, remaining: &mut usize) -> Option<Field> {
        *remaining = remaining.checked_sub(1)?;
        if let Input::Fold(tail) = self.input {
            self.reads += usize::from(*value == Some(tail));
        }
        Some(*value)
    }

    fn constant(&mut self, _: ConstId) -> Option<Field> {
        Some(None)
    }

    fn construct(&mut self, _: CtorId, _: Vec<Field>) -> Option<Field> {
        Some(None)
    }

    fn call(&mut self, called: FnId, args: Vec<Field>, _: usize) -> Option<Call<Field>> {
        if called == self.walk {
            let field = args[self.subject]?;
            if matches!(self.input, Input::Fold(tail) if field != tail) {
                return None;
            }
            self.children.push(field);
        } else {
            (self.helper)(called)?;
        }
        Some(Call::Return(None))
    }

    fn branch(&mut self, value: &Field, _: &[Arm]) -> Option<Branch<Field>> {
        match self.input {
            Input::Fold(tail) if *value == Some(tail) => None,
            Input::Tree(tag) => Some(
                value
                    .and_then(tag)
                    .map_or(Branch::Visit(None), |ctor| Branch::Take(ctor, vec![])),
            ),
            Input::Fold(_) => Some(Branch::Visit(None)),
        }
    }
}
