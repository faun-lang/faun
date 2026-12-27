//! Bounded partial evaluation of Barb bodies. Each proof supplies the values
//! it can represent and decides which calls and matches can be reduced.
//! Failure anywhere, including an unused binding, abandons the proof.

mod closed;
mod step;
mod sum;
pub(super) use sum::sum;

pub(super) use closed::{Level, closed};
pub(super) use step::{Input, step};

use super::{
    Arm, Atom, Body, ConstId, Constant, ConstantView, CtorId, Expr, ExprId, FnId, Program, Range,
    TypeId,
};

/// Eight steps and a final case, as for a fold over eight elements.
pub(super) const MAX_CALLS: usize = 9;
pub(super) const STEP_WORK: usize = 1024;

/// A packed tail must be small enough for normalization to open.
pub(super) const LONG_REST: usize = 1024;

pub(super) fn packed_length(value: Constant<'_>) -> Option<u64> {
    let ConstantView::Spine(spine) = value.view() else {
        return None;
    };
    u64::try_from(spine.length()).ok()
}

/// Visit the existing head and tail bindings of each constructed cell.
/// A packed suffix contributes to the length without decoding any elements.
/// Only use the result if the entire list, including its final case, fits.
pub(super) fn list(
    p: &Program,
    seq: crate::sequence::SequenceConstructors,
    mut list: Atom,
    limit: usize,
    binding: impl Fn(Atom) -> Option<ExprId>,
    mut visit: impl FnMut(Atom, Atom) -> Option<()>,
) -> Option<usize> {
    let limit = limit.min(MAX_CALLS);
    for length in 0..limit {
        match p.expr(binding(list)?) {
            Expr::Con(ctor, _) if ctor == seq.empty => return Some(length),
            Expr::Con(ctor, fields) if ctor == seq.push => {
                let fields = p.atoms(fields);
                list = fields[seq.recursive];
                visit(fields[1 - seq.recursive], list)?;
            }
            Expr::Static(value) => {
                let constant = p.constant(value);
                if constant.encoded_len() > LONG_REST {
                    return None;
                }
                let tail = usize::try_from(packed_length(constant)?).ok()?;
                let length = length.checked_add(tail)?;
                return (length < limit).then_some(length);
            }
            _ => return None,
        }
    }
    None
}

pub(super) enum Call<V> {
    Return(V),
    Expand(Vec<V>),
}

pub(super) enum Branch<V> {
    Take(CtorId, Vec<V>),
    /// Keep a match on an unknown enum, with a result for every arm.
    Cases(fn(Box<V>, Vec<(CtorId, V)>) -> V),
    /// Inspect reachable arms for calls. The tag can be known even
    /// when the fields bound by its arm are all unknown.
    Visit(Option<CtorId>, V),
    /// Combine the results of reachable arms. A missing set of fields
    /// means that this constructor cannot reach the match.
    Join(V, fn(&Program, &V, CtorId) -> Option<Vec<V>>, fn(&mut V, V)),
    /// Keep a fact about a match only if every arm returns it.
    Agree {
        field: fn(TypeId) -> V,
        same: fn(&V, &V) -> bool,
    },
}

impl<V: PartialEq> Branch<V> {
    pub(super) fn agree(field: fn(TypeId) -> V) -> Self {
        Self::Agree { field, same: V::eq }
    }
}

pub(super) trait Domain {
    type Value: Clone;

    /// A domain can distinguish a local binding from a tail result.
    fn bind(&mut self, _: ExprId, value: Self::Value) -> Option<Self::Value> {
        Some(value)
    }

    /// A nonreturning binding ends its arm. Other arms can still return.
    fn stops(_: &Self::Value) -> bool {
        false
    }

    /// Trees charge for copying their nodes. Shared values copy a reference.
    fn read(&mut self, value: &Self::Value, remaining: &mut usize) -> Option<Self::Value> {
        *remaining = remaining.checked_sub(1)?;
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

/// Check a single body without expanding callees. Charge its inputs
/// before building the scope, even when the body never reads them.
pub(super) fn inspect<D: Domain>(
    program: &Program,
    domain: &mut D,
    body: Body,
    args: impl ExactSizeIterator<Item = D::Value>,
) -> Option<D::Value> {
    let remaining = STEP_WORK.checked_sub(args.len())?;
    run(program, domain, body, args.collect(), remaining, 0)
}

pub(super) fn run<D: Domain>(
    program: &Program,
    domain: &mut D,
    body: Body,
    mut args: Vec<D::Value>,
    remaining: usize,
    depth: usize,
) -> Option<D::Value> {
    Evaluation::new(program, domain, remaining, depth).body(body, &mut args)
}

struct Evaluation<'a, D> {
    program: &'a Program,
    domain: &'a mut D,
    remaining: usize,
    depth: usize,
    nesting: usize,
}

impl<'a, D: Domain> Evaluation<'a, D> {
    const fn new(program: &'a Program, domain: &'a mut D, remaining: usize, depth: usize) -> Self {
        Self {
            program,
            domain,
            remaining,
            depth,
            nesting: 64,
        }
    }

    fn body(&mut self, body: Body, scope: &mut Vec<D::Value>) -> Option<D::Value> {
        for &id in self.program.bindings(body.bindings) {
            let value = self.expr(id, scope)?;
            if D::stops(&value) {
                return Some(value);
            }
            scope.push(self.domain.bind(id, value)?);
        }
        self.expr(body.tail, scope)
    }

    fn expr(&mut self, id: ExprId, scope: &mut Vec<D::Value>) -> Option<D::Value> {
        self.remaining = self.remaining.checked_sub(1)?;
        let mut args = |range| {
            self.program
                .atoms(range)
                .iter()
                .map(|a| self.domain.read(&scope[a.0.index()], &mut self.remaining))
                .collect::<Option<Vec<_>>>()
        };
        match self.program.expr(id) {
            Expr::Atom(a) => self.domain.read(&scope[a.0.index()], &mut self.remaining),
            Expr::Static(id) => self.domain.constant(id),
            Expr::Con(ctor, fields) => {
                let fields = args(fields)?;
                self.domain.construct(ctor, fields)
            }
            Expr::Call(callee, fields) => {
                let args = args(fields)?;
                match self.domain.call(callee, args, self.depth)? {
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
            Expr::Match(on, arms) => {
                self.nesting = self.nesting.checked_sub(1)?;
                let result = self.matched(on, arms, scope)?;
                self.nesting += 1;
                Some(result)
            }
        }
    }

    /// Each arm sees the same outer bindings. In particular a field cannot
    /// inherit a fact about a binding at the same level in an earlier arm.
    fn arm(
        &mut self,
        arm: &Arm,
        scope: &mut Vec<D::Value>,
        fields: impl ExactSizeIterator<Item = D::Value>,
    ) -> Option<D::Value> {
        let mark = scope.len();
        self.remaining = self.remaining.checked_sub(fields.len())?;
        scope.extend(fields);
        let result = self.body(arm.body, scope);
        scope.truncate(mark);
        result
    }

    fn cases(
        &mut self,
        arms: &[Arm],
        scope: &mut Vec<D::Value>,
    ) -> Option<Vec<(CtorId, D::Value)>> {
        let mut cases = Vec::new();
        for arm in arms {
            self.program.fields(arm.ctor).is_empty().then_some(())?;
            let body = self.arm(arm, scope, std::iter::empty())?;
            cases.push((arm.ctor, body));
        }
        Some(cases)
    }

    fn matched(&mut self, on: Atom, arms: Range, scope: &mut Vec<D::Value>) -> Option<D::Value> {
        let value = &scope[on.0.index()];
        let p = self.program;
        let fields = |arm: &Arm| p.fields(arm.ctor).iter().copied();
        let cases = p.arms(arms);
        match self.domain.branch(value, cases)? {
            Branch::Take(ctor, values) => self.arm(p.arm(arms, ctor)?, scope, values.into_iter()),
            Branch::Visit(Some(tag), unknown) => {
                let arm = p.arm(arms, tag)?;
                self.arm(arm, scope, fields(arm).map(|_| unknown.clone()))
            }
            Branch::Visit(None, unknown) => {
                for arm in cases {
                    self.arm(arm, scope, fields(arm).map(|_| unknown.clone()))?;
                }
                Some(unknown)
            }
            Branch::Agree { field, same } => {
                let (first, rest) = cases.split_first()?;
                let value = self.arm(first, scope, fields(first).map(field))?;
                for arm in rest {
                    same(&value, &self.arm(arm, scope, fields(arm).map(field))?).then_some(())?;
                }
                Some(value)
            }
            Branch::Join(mut initial, fields, join) => {
                let source = value.clone();
                for arm in cases {
                    self.remaining = self.remaining.checked_sub(1)?;
                    (p.fields(arm.ctor).len() <= self.remaining).then_some(())?;
                    if let Some(args) = fields(p, &source, arm.ctor) {
                        join(&mut initial, self.arm(arm, scope, args.into_iter())?);
                    }
                }
                Some(initial)
            }
            Branch::Cases(build) => {
                let subject = Box::new(self.domain.read(value, &mut self.remaining)?);
                Some(build(subject, self.cases(cases, scope)?))
            }
        }
    }
}
