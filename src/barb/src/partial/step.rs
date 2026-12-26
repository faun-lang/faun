//! Plan one step before unfolding a walk. The only values that matter are
//! the fields bound by the outer match. A recursive call must descend to
//! one of them. Other calls stay in the program, including effects.

use super::{Arm, Branch, Call, ConstId, CtorId, Domain, FnId, Program};

pub(crate) struct Step {
    walk: FnId,
    subject: usize,
    tail: Option<usize>,
    reads: usize,
    pub(crate) children: Vec<usize>,
    pub(crate) helpers: Vec<FnId>,
}

impl Step {
    pub(crate) fn tree(program: &Program, walk: FnId, arm: Arm, subject: usize) -> Option<Self> {
        Self::plan(program, walk, arm, subject, None)
    }

    /// A fold may only pass its tail as the subject of a recursive call.
    /// Any other use would duplicate work or observe the wrong suffix
    /// when reading from the end of a list.
    pub(crate) fn fold(
        program: &Program,
        walk: FnId,
        arm: Arm,
        subject: usize,
        tail: usize,
    ) -> Option<Self> {
        let step = Self::plan(program, walk, arm, subject, Some(tail))?;
        (step.reads > 0 && step.reads == step.children.len()).then_some(step)
    }

    fn plan(
        program: &Program,
        walk: FnId,
        arm: Arm,
        subject: usize,
        tail: Option<usize>,
    ) -> Option<Self> {
        let params = program.params(walk).len();
        let fields = program.fields(arm.ctor).len();
        let remaining = 1024usize.checked_sub(params + fields)?;
        let mut args = vec![None; params];
        args.extend((0..fields).map(Some));
        let mut step = Self {
            walk,
            subject,
            tail,
            reads: 0,
            children: vec![],
            helpers: vec![],
        };
        super::run(program, &mut step, arm.body, args, remaining, 0)?;
        Some(step)
    }
}

impl Domain for Step {
    type Value = Option<usize>;

    fn read(&mut self, value: &Self::Value, _: &mut usize) -> Option<Self::Value> {
        self.reads += usize::from(value.is_some() && *value == self.tail);
        Some(*value)
    }

    fn constant(&mut self, _: ConstId) -> Option<Self::Value> {
        Some(None)
    }

    fn construct(&mut self, _: CtorId, _: Vec<Self::Value>) -> Option<Self::Value> {
        Some(None)
    }

    fn call(
        &mut self,
        called: FnId,
        args: Vec<Self::Value>,
        _: usize,
    ) -> Option<Call<Self::Value>> {
        if called == self.walk {
            let field = args[self.subject]?;
            if self.tail.is_some_and(|tail| field != tail) {
                return None;
            }
            self.children.push(field);
        } else {
            self.helpers.push(called);
        }
        Some(Call::Return(None))
    }

    fn branch(&mut self, value: &Self::Value, _: &[Arm]) -> Option<Branch<Self::Value>> {
        if value.is_some() && *value == self.tail {
            return None;
        }
        Some(Branch::Visit(None))
    }
}
