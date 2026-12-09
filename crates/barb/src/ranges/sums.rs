//! Bound an additive accumulator by what starts it and the number of steps
//! left in a list or a countdown. The numeric projection carries the proof
//! to the existing solver, so calls and storage can use the same bound.

use crate::facts::Operation;
use crate::numeric::{
    Arm, Block, Call, Evaluation, Field, Kind, Numeric, Site, Statement, Term, Test, Var,
};
use crate::solve::Solution;
use crate::{Bounds, FnId, Program, TypeShape, type_shape};

#[derive(Clone, Copy)]
enum Origin<'a> {
    Parameter(Var),
    Rest,
    Binding(&'a Statement),
    Field(Field),
}

struct Step<'a> {
    add: &'a Statement,
    increment: Origin<'a>,
}

struct Limit {
    sites: Vec<Site>,
    high: u64,
}

struct Reduction<'a> {
    count: Var,
    count_limit: Bounds,
    total: Var,
    steps: Vec<Step<'a>>,
    returns: usize,
}

struct Entries {
    initial: Option<Initial>,
    recursive_calls: usize,
    outside_calls: usize,
}

#[derive(Clone, Copy, Default)]
struct Initial {
    count: u64,
    total: u64,
}

pub(super) fn bound(program: &Program, numeric: &mut Numeric, solved: &Solution) -> bool {
    let limits = prove(program, numeric, solved);
    for (function, limits) in numeric.functions.iter_mut().zip(limits.iter()) {
        if let (Evaluation::Body(body), Some(limit)) = (&mut function.evaluation, limits) {
            constrain(body, &limit.sites, limit.high);
        }
    }
    limits.iter().any(Option::is_some)
}

fn prove(program: &Program, numeric: &Numeric, solved: &Solution) -> Vec<Option<Limit>> {
    let candidates: Vec<_> = (0..numeric.functions.len())
        .map(|id| reduction(program, numeric, id))
        .collect();
    if candidates.iter().all(Option::is_none) {
        return (0..candidates.len()).map(|_| None).collect();
    }
    let entries = entries(numeric, solved, &candidates);
    let mut limits: Vec<Option<Limit>> = (0..candidates.len()).map(|_| None).collect();
    while candidates.iter().zip(&entries).enumerate().fold(
        false,
        |added, (id, (candidate, entry))| {
            if limits[id].is_some() {
                return added;
            }
            let Some(high) = candidate
                .as_ref()
                .and_then(|sum| sum.limit(solved, &limits, id, entry))
            else {
                return added;
            };
            let sum = candidate.as_ref().expect("a proved reduction");
            let sites = sum.steps.iter().map(|step| step.add.site).collect();
            limits[id] = Some(Limit { sites, high });
            true
        },
    ) {}
    limits
}

fn reduction<'a>(program: &Program, numeric: &'a Numeric, id: usize) -> Option<Reduction<'a>> {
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
    Some(sum)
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

impl<'a> Reduction<'a> {
    fn of(id: usize, body: &'a Block, counts: &[bool]) -> Option<Self> {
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
        let Kind::Copy(total) = empty.body.tail.kind else {
            return None;
        };
        if total == *count || !counts.get(total).copied()? {
            return None;
        }
        let mut sum = Self {
            count: *count,
            count_limit: Bounds::ANY,
            total,
            steps: Vec::new(),
            returns: 0,
        };
        let mut locals: Vec<_> = (0..counts.len()).map(Origin::Parameter).collect();
        // Prefix bindings run on the empty arm as well, so their additions
        // cannot consume one of the nonempty arm's steps.
        locals.extend(body.statements.iter().map(|_| Origin::Field(Field::Whole)));
        locals.extend(nonempty.fields.iter().map(|field| match field.field {
            Field::Rest => Origin::Rest,
            field => Origin::Field(field),
        }));
        sum.walk(id, &nonempty.body, &mut locals)?;
        (!sum.steps.is_empty()).then_some(sum)
    }

    fn walk(&mut self, id: usize, block: &'a Block, locals: &mut Vec<Origin<'a>>) -> Option<()> {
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

    fn arm(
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
                field => Origin::Field(field),
            });
        }
        let result = self.walk(id, &arm.body, locals);
        locals.truncate(level);
        result
    }

    fn back_edge(&mut self, call: &Call, locals: &[Origin<'a>]) -> Option<()> {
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
            right
        } else if is_parameter(right, self.total) {
            left
        } else {
            return None;
        };
        self.steps.push(Step { add, increment });
        Some(())
    }

    fn limit(
        &self,
        solved: &Solution,
        limits: &[Option<Limit>],
        id: usize,
        entry: &Entries,
    ) -> Option<u64> {
        if entry.recursive_calls != self.returns || entry.outside_calls == 0 {
            return None;
        }
        let initial = entry.initial?;
        let most = self.steps.iter().try_fold(0, |most, step| {
            Some(most.max(upper(solved, limits, id, step.increment)?))
        })?;
        let high = initial
            .total
            .checked_add(initial.count.checked_mul(most)?)?;
        if self
            .steps
            .iter()
            .all(|step| solved.terms[step.add.term.expr].high.is_some())
        {
            return None;
        }
        Some(high)
    }
}

const fn is_parameter(origin: Origin<'_>, wanted: Var) -> bool {
    matches!(origin, Origin::Parameter(param) if param == wanted)
}

fn upper(solved: &Solution, limits: &[Option<Limit>], id: usize, item: Origin<'_>) -> Option<u64> {
    let (bounds, proved) = match item {
        Origin::Parameter(at) => (solved.parameter_bounds[id].as_ref()?[at], None),
        Origin::Binding(statement) => {
            let term = &statement.term;
            let proved = match &term.kind {
                Kind::Call(call) => limits[call.callee].as_ref().map(|limit| limit.high),
                _ => None,
            };
            (solved.terms[term.expr], proved)
        }
        Origin::Field(Field::Slot { slot, within, .. }) => (
            solved.slots[slot]
                .unwrap_or(Bounds::ANY)
                .and(within.unwrap_or(Bounds::ANY)),
            None,
        ),
        Origin::Field(_) | Origin::Rest => return None,
    };
    if bounds.is_nothing() {
        return None;
    }
    match (bounds.high, proved) {
        (Some(old), Some(new)) => Some(old.min(new)),
        (old, new) => old.or(new),
    }
}

fn entries(
    numeric: &Numeric,
    solved: &Solution,
    candidates: &[Option<Reduction<'_>>],
) -> Vec<Entries> {
    let mut entries: Vec<_> = candidates
        .iter()
        .map(|_| Entries {
            initial: Some(Initial::default()),
            recursive_calls: 0,
            outside_calls: 0,
        })
        .collect();
    for (caller, function) in numeric.functions.iter().enumerate() {
        let Evaluation::Body(body) = &function.evaluation else {
            continue;
        };
        calls(body, &mut |term, call| {
            let Some(sum) = &candidates[call.callee] else {
                return;
            };
            let entry = &mut entries[call.callee];
            if caller == call.callee {
                entry.recursive_calls += 1;
            } else {
                entry.outside_calls += 1;
                let passed = &solved.arguments[term.expr];
                entry.initial = entry.initial.and_then(|old| {
                    Some(Initial {
                        count: old
                            .count
                            .max(passed.get(sum.count)?.and(sum.count_limit).high?),
                        total: old.total.max(passed.get(sum.total)?.high?),
                    })
                });
            }
        });
    }
    entries
}

fn calls(block: &Block, visit: &mut impl FnMut(&Term, &Call)) {
    for term in block
        .statements
        .iter()
        .map(|s| &s.term)
        .chain([&block.tail])
    {
        match &term.kind {
            Kind::Call(call) => visit(term, call),
            Kind::Match { arms, .. } => {
                for arm in arms {
                    calls(&arm.body, visit);
                }
            }
            _ => {}
        }
    }
}

fn constrain(block: &mut Block, sites: &[Site], high: u64) {
    for statement in &mut block.statements {
        if sites.contains(&statement.site) {
            statement.term.kind = Kind::Const {
                value: Bounds {
                    low: 0,
                    high: Some(high),
                },
                exact: None,
                stores: Vec::new(),
                resets: Vec::new(),
                record: None,
            };
        } else {
            constrain_arms(&mut statement.term, sites, high);
        }
    }
    constrain_arms(&mut block.tail, sites, high);
}

fn constrain_arms(term: &mut Term, sites: &[Site], high: u64) {
    if let Kind::Match { arms, .. } = &mut term.kind {
        for arm in arms {
            constrain(&mut arm.body, sites, high);
        }
    }
}
