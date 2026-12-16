//! Bound an additive accumulator by what starts it and the number of steps
//! left in a list or a countdown. The numeric projection carries the proof
//! to the existing solver, so calls and storage can use the same bound.
//! The solver joins bounds on incoming counts, initial totals and increments
//! as it walks the reduction.

use crate::facts::Operation;
use crate::numeric::{
    Arm, Block, Call, Evaluation, Field, Kind, Numeric, Site, Statement, Test, Var,
};
use crate::{Bounds, FnId, Program, TypeShape, type_shape};

#[derive(Clone, Copy)]
enum Origin<'a> {
    Parameter(Var),
    Rest,
    Binding(&'a Statement),
    Unknown,
}

#[derive(Clone, Copy, Debug)]
struct Step {
    add: Site,
    increment: usize,
}

#[derive(Debug)]
pub(crate) struct Reduction {
    pub(crate) count: Var,
    pub(crate) count_limit: Bounds,
    pub(crate) total: Var,
    steps: Vec<Step>,
    returns: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Initial {
    count: Option<u64>,
    total: Option<u64>,
}

impl Reduction {
    pub(crate) fn increment(&self, statement: &Statement) -> Option<Var> {
        let step = self.steps.iter().find(|step| step.add == statement.site)?;
        let Kind::Call(call) = &statement.term.kind else {
            return None;
        };
        Some(call.args[step.increment])
    }
}

impl Initial {
    pub(crate) const fn new(count: Bounds, total: Bounds) -> Self {
        Self {
            count: count.high,
            total: total.high,
        }
    }

    pub(crate) fn join(&mut self, other: &Self) -> bool {
        let next = Self {
            count: larger(self.count, other.count),
            total: larger(self.total, other.total),
        };
        let grew = *self != next;
        *self = next;
        grew
    }

    pub(crate) fn limit(&self, term: Bounds) -> Option<Bounds> {
        if term.is_nothing() {
            return None;
        }
        let terms = self.count?.checked_mul(term.high?)?;
        let high = self.total?.checked_add(terms)?;
        Some(Bounds {
            low: 0,
            high: Some(high),
        })
    }
}

fn larger(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    Some(a?.max(b?))
}

pub(super) fn recognize(program: &Program, numeric: &Numeric) -> Vec<Option<Reduction>> {
    (0..numeric.functions.len())
        .map(|id| reduction(program, numeric, id))
        .collect()
}

fn reduction(program: &Program, numeric: &Numeric, id: usize) -> Option<Reduction> {
    let function = &numeric.functions[id];
    let Evaluation::Body(body) = &function.evaluation else {
        return None;
    };
    if function.entry_inputs.is_some() {
        return None;
    }
    let mut sum = Reduction::of(id, body, &function.counts)?;
    let ty = program.params(FnId::at(id))[sum.count];
    if matches!(type_shape(program, ty), TypeShape::Sequence { .. }) {
        sum.count_limit = numeric.length.unwrap_or(Bounds::ANY);
    }
    let mut recursive = 0;
    calls(body, &mut |call| {
        recursive += usize::from(call.callee == id);
    });
    (recursive == sum.returns).then_some(sum)
}

fn counted_arms(arms: &[Arm]) -> Option<(&Arm, &Arm)> {
    let [first, second] = arms else {
        return None;
    };
    let (empty, nonempty) = if matches!(first.test, Test::Empty) {
        (first, second)
    } else {
        (second, first)
    };
    (matches!(empty.test, Test::Empty) && matches!(nonempty.test, Test::Step(_)))
        .then_some((empty, nonempty))
}

impl Reduction {
    fn of(id: usize, body: &Block, counts: &[bool]) -> Option<Self> {
        let Kind::Match {
            on: count, arms, ..
        } = &body.tail.kind
        else {
            return None;
        };
        if !counts.get(*count).copied()? {
            return None;
        }
        let (empty, nonempty) = counted_arms(arms)?;
        // Fusion can return the total beside another accumulator. Only
        // the candidate's own updates and the decreasing count matter.
        let outputs = match &empty.body.tail.kind {
            Kind::Copy(total) => std::slice::from_ref(total),
            Kind::Build { args, .. } => args.as_slice(),
            _ => return None,
        };
        outputs
            .iter()
            .find_map(|&total| Self::candidate(id, body, counts, nonempty, *count, total))
    }

    fn candidate(
        id: usize,
        body: &Block,
        counts: &[bool],
        nonempty: &Arm,
        count: Var,
        total: Var,
    ) -> Option<Self> {
        if total == count || !counts.get(total).copied()? {
            return None;
        }
        let mut sum = Self {
            count,
            count_limit: Bounds::ANY,
            total,
            steps: Vec::new(),
            returns: 0,
        };
        let mut locals: Vec<_> = (0..counts.len()).map(Origin::Parameter).collect();
        // Prefix bindings run on the empty arm as well, so their additions
        // cannot consume one of the nonempty arm's steps.
        locals.extend(body.statements.iter().map(|_| Origin::Unknown));
        locals.extend(nonempty.fields.iter().map(|field| match field.field {
            Field::Rest => Origin::Rest,
            _ => Origin::Unknown,
        }));
        sum.walk(id, &nonempty.body, &mut locals)?;
        (!sum.steps.is_empty()).then_some(sum)
    }

    fn walk<'a>(
        &mut self,
        id: usize,
        block: &'a Block,
        locals: &mut Vec<Origin<'a>>,
    ) -> Option<()> {
        let level = locals.len();
        for statement in &block.statements {
            let value = match statement.term.kind {
                Kind::Copy(from) => locals[from],
                _ => Origin::Binding(statement),
            };
            locals.push(value);
        }
        let result = match &block.tail.kind {
            Kind::Match { on, arms, .. } => arms
                .iter()
                .try_for_each(|arm| self.arm(id, arm, locals, *on)),
            Kind::Call(call) if call.callee == id => self.back_edge(call, locals),
            Kind::Copy(from) if is_parameter(locals[*from], self.total) => Some(()),
            _ => None,
        };
        locals.truncate(level);
        result
    }

    fn arm<'a>(
        &mut self,
        id: usize,
        arm: &'a Arm,
        locals: &mut Vec<Origin<'a>>,
        on: Var,
    ) -> Option<()> {
        let level = locals.len();
        for field in &arm.fields {
            locals.push(match field.field {
                Field::Whole => locals[on],
                _ => Origin::Unknown,
            });
        }
        let result = self.walk(id, &arm.body, locals);
        locals.truncate(level);
        result
    }

    fn back_edge(&mut self, call: &Call, locals: &[Origin<'_>]) -> Option<()> {
        if !matches!(locals[call.args[self.count]], Origin::Rest) {
            return None;
        }
        self.returns += 1;
        let total = locals[call.args[self.total]];
        if is_parameter(total, self.total) {
            return Some(());
        }
        let Origin::Binding(add) = total else {
            return None;
        };
        let Kind::Call(call) = &add.term.kind else {
            return None;
        };
        if !call
            .recognition
            .arithmetic
            .is_some_and(|op| op.operation == Operation::Add)
        {
            return None;
        }
        let [left, right] = call.args.as_slice() else {
            return None;
        };
        let (left, right) = (locals[*left], locals[*right]);
        let increment = if is_parameter(left, self.total) {
            1
        } else if is_parameter(right, self.total) {
            0
        } else {
            return None;
        };
        self.steps.push(Step {
            add: add.site,
            increment,
        });
        Some(())
    }
}

const fn is_parameter(origin: Origin<'_>, wanted: Var) -> bool {
    matches!(origin, Origin::Parameter(param) if param == wanted)
}

fn calls(block: &Block, visit: &mut impl FnMut(&Call)) {
    for term in block
        .statements
        .iter()
        .map(|s| &s.term)
        .chain([&block.tail])
    {
        match &term.kind {
            Kind::Call(call) => visit(call),
            Kind::Match { arms, .. } => {
                for arm in arms {
                    calls(&arm.body, visit);
                }
            }
            _ => {}
        }
    }
}
