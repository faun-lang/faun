//! Bounded partial evaluation of Barb bodies. Each proof supplies the values
//! it can represent and decides which calls and matches can be reduced.
//! Failure anywhere, including an unused binding, abandons the proof.

use super::{Arm, Atom, Body, ConstId, CtorId, Expr, ExprId, FnId, Program, Range};

pub(super) enum Call<V> {
    Return(V),
    Expand(Vec<V>),
}

pub(super) enum Branch<V> {
    Take(CtorId, Vec<V>),
    /// Keep a match on an unknown enum, with a result for every arm.
    Cases(fn(Box<V>, Vec<(CtorId, V)>) -> V),
}

pub(super) trait Domain {
    type Value: Clone;

    /// Trees charge for copying their nodes. Shared values copy a reference.
    fn read(value: &Self::Value, _remaining: &mut usize) -> Option<Self::Value> {
        Some(value.clone())
    }

    fn constant(&mut self, id: ConstId) -> Option<Self::Value>;
    fn construct(&mut self, ctor: CtorId, fields: Vec<Self::Value>) -> Option<Self::Value>;
    fn call(
        &mut self,
        callee: FnId,
        args: Vec<Self::Value>,
        depth: usize,
    ) -> Option<Call<Self::Value>>;
    fn branch(&mut self, value: &Self::Value, arms: &[Arm]) -> Option<Branch<Self::Value>>;
}

pub(super) fn run<D: Domain>(
    program: &Program,
    domain: &mut D,
    body: Body,
    mut args: Vec<D::Value>,
    remaining: usize,
    depth: usize,
) -> Option<D::Value> {
    Evaluation {
        program,
        domain,
        remaining,
        depth,
        nesting: 64,
    }
    .body(body, &mut args)
}

struct Evaluation<'a, D> {
    program: &'a Program,
    domain: &'a mut D,
    remaining: usize,
    depth: usize,
    nesting: usize,
}

impl<D: Domain> Evaluation<'_, D> {
    fn body(&mut self, body: Body, scope: &mut Vec<D::Value>) -> Option<D::Value> {
        for &id in self.program.bindings(body.bindings) {
            let value = self.expr(id, scope)?;
            scope.push(value);
        }
        self.expr(body.tail, scope)
    }

    fn expr(&mut self, id: ExprId, scope: &mut Vec<D::Value>) -> Option<D::Value> {
        self.remaining = self.remaining.checked_sub(1)?;
        let mut args = |range| {
            self.program
                .atoms(range)
                .iter()
                .map(|a| D::read(&scope[a.0.index()], &mut self.remaining))
                .collect::<Option<Vec<_>>>()
        };
        match self.program.expr(id) {
            Expr::Atom(a) => D::read(&scope[a.0.index()], &mut self.remaining),
            Expr::Static(id) => self.domain.constant(id),
            Expr::Con(ctor, fields) => self.domain.construct(ctor, args(fields)?),
            Expr::Call(callee, fields) => {
                match self.domain.call(callee, args(fields)?, self.depth)? {
                    Call::Return(value) => Some(value),
                    Call::Expand(mut values) => {
                        self.depth = self.depth.checked_sub(1)?;
                        let result =
                            self.body(self.program.function(callee).body()?, &mut values)?;
                        self.depth += 1;
                        Some(result)
                    }
                }
            }
            Expr::Match(on, arms) => self.matched(on, arms, scope),
        }
    }

    fn matched(&mut self, on: Atom, arms: Range, scope: &mut Vec<D::Value>) -> Option<D::Value> {
        self.nesting = self.nesting.checked_sub(1)?;
        let mark = scope.len();
        let value = &scope[on.0.index()];
        let arms = self.program.arms(arms);
        let result = match self.domain.branch(value, arms)? {
            Branch::Take(ctor, fields) => {
                let arm = arms.iter().find(|a| a.ctor == ctor)?;
                scope.extend(fields);
                self.body(arm.body, scope)?
            }
            Branch::Cases(build) => {
                let subject = Box::new(D::read(value, &mut self.remaining)?);
                let mut cases = Vec::new();
                for arm in arms {
                    if !self.program.fields(arm.ctor).is_empty() {
                        return None;
                    }
                    cases.push((arm.ctor, self.body(arm.body, scope)?));
                    scope.truncate(mark);
                }
                build(subject, cases)
            }
        };
        scope.truncate(mark);
        self.nesting += 1;
        Some(result)
    }
}
