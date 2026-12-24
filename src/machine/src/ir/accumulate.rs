//! A function combining its own answer with something more, as a loop.
//!
//! ```text
//! sum(rest) = if done then base           loop(rest, total = 0)
//!             else sum(less) + x            if done then return total + base
//!                                           else again(less, total + x)
//! ```
//!
//! Each call waits for the next only to add to what it returns, so it goes
//! as deep as there are steps. Where what is done to the answer is one
//! operation, whose order and grouping do not matter, it can be done first
//! to a running total, and the call is another time round.
//!
//! A total is held at the width of the answer and wraps there. Sums,
//! products and the bitwise operations all come out the same whether they
//! are wrapped as they go or at the end, so it makes no difference that a
//! total passes through numbers the answer never did. What bounds the
//! answer more closely than its width is not assumed of the total.
//!
//! A step handing on a cell it read out of another is left as it was: a
//! call borrows such a cell from its caller, and a loop would have to count
//! a claim to each.

use std::cell::Cell;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, Function, FunctionId, Op, Program, RegionId};
use super::{Effects, Termination, Terminator, ValueId};

/// `source` with each function of that shape written as a loop.
#[must_use]
pub fn accumulate(source: &Program) -> Program {
    accumulate_if_needed(source).unwrap_or_else(|| source.clone())
}

pub(crate) fn accumulate_if_needed(source: &Program) -> Option<Program> {
    let uses = source.use_counts();
    let plans: Vec<_> = source
        .functions
        .iter_enumerated()
        .map(|(id, function)| Plan::of(source, &uses, id, function))
        .collect();
    if plans.iter().all(Option::is_none) {
        return None;
    }
    let numbers = numbers(source);
    let mut output = rewrite::skeleton(source, rewrite::Declarations::of(source));
    rewrite::reserve_body_storage(source, &mut output);
    let rebuild = Rebuild::new(source);
    for ((id, function), plan) in source.functions.iter_enumerated().zip(plans) {
        let Some(body) = function.body() else {
            continue;
        };
        output.define(id, |b, params| match &plan {
            Some(plan) => Writer::new(&rebuild, &uses, &numbers, plan).function(b, params),
            None => rebuild.region(b, body, params, &mut Copied),
        });
    }
    Some(output)
}

struct Copied;

impl Pass for Copied {
    fn op(&mut self, _: &Rebuild<'_>, _: &mut Builder, _: Op, _: &[ValueId]) -> bool {
        false
    }
}

/// What a function combines its answers with, and how the total is held.
struct Plan {
    function: FunctionId,
    body: RegionId,
    /// The loop the function already is, where it is one.
    looped: Option<RegionId>,
    operation: Binary,
    result: Class,
    total: Class,
}

/// One way out of the function.
enum Tail {
    /// A branch each arm of which is a way out.
    Branch,
    /// A call of itself, and what is combined with its answer.
    Step { call: usize, with: Vec<ValueId> },
    /// Anything else.
    Base,
}

impl Plan {
    fn of(source: &Program, uses: &[usize], id: FunctionId, function: &Function) -> Option<Self> {
        let body = function.body()?;
        let &[result] = source.signature(function.returns.classes()) else {
            return None;
        };
        let total = match result {
            Class::Bounded(_) => Class::fixed(result.width().filter(|&bits| bits > 0)?),
            Class::Natural => result,
            _ => return None,
        };
        let looped = looped(source, body);
        let mut plan = Self {
            function: id,
            body,
            looped,
            operation: Binary::Add,
            result,
            total,
        };
        let mut found = None;
        plan.read(source, uses, looped.unwrap_or(body), &mut found)
            .then_some(())?;
        plan.operation = found?;
        (plan.operation != Binary::And || result != Class::Natural).then_some(plan)
    }

    /// Whether every step `region` leaves by can be taken in a loop, all
    /// with the one operation `found`.
    fn read(
        &self,
        source: &Program,
        uses: &[usize],
        region: RegionId,
        found: &mut Option<Binary>,
    ) -> bool {
        match self.tail(source, uses, region) {
            Tail::Branch => arms(source, region)
                .into_iter()
                .all(|arm| self.read(source, uses, arm, found)),
            Tail::Step { call, .. } => {
                self.keeps_cells(source, region, call)
                    && operations(source, region, call)
                        .into_iter()
                        .all(|operation| *found.get_or_insert(operation) == operation)
            }
            Tail::Base => true,
        }
    }

    /// The way out `region` is, where it leaves the function or the branch
    /// the function leaves by.
    fn tail(&self, source: &Program, uses: &[usize], region: RegionId) -> Tail {
        let &[value] = source.outgoing(region) else {
            return Tail::Base;
        };
        let leaves = source.region(region).terminator.map(|leaving| leaving.exit);
        if !matches!(leaves, Some(Exit::Return | Exit::Yield)) {
            return Tail::Base;
        }
        let ops: Vec<_> = source.walk(region).collect();
        if uses[value.index()] == 1
            && let Some(&(Op::If { .. }, results)) = ops.last()
            && results == [value]
        {
            return Tail::Branch;
        }
        let last = ops
            .iter()
            .rposition(|(op, _)| matches!(op, Op::Call { .. }));
        let Some(call) = last.filter(
            |&at| matches!(*ops[at].0, Op::Call { function, .. } if function == self.function),
        ) else {
            return Tail::Base;
        };
        self.combined(source, uses, &ops[call..], value)
            .map_or(Tail::Base, |with| Tail::Step { call, with })
    }

    /// What is combined with the answer of the call `ops` begins with to
    /// make `value`, where nothing else is made of it.
    fn combined(
        &self,
        source: &Program,
        uses: &[usize],
        ops: &[(&Op, &[ValueId])],
        value: ValueId,
    ) -> Option<Vec<ValueId>> {
        let mut answer = *ops[0].1.first()?;
        let mut with = Vec::new();
        for &(op, results) in &ops[1..] {
            let mut read = Vec::new();
            super::ownership::deep_uses(source, op, &mut read);
            if !read.contains(&answer) {
                is_pure(source, op).then_some(())?;
                continue;
            }
            let &next = results.first()?;
            (uses[answer.index()] == 1 && self.holds(source.class(next))).then_some(())?;
            match *op {
                Op::Convert { .. } => {}
                Op::Binary { op, left, right } if is_unordered(op) => {
                    with.push(if left == answer { right } else { left });
                }
                _ => return None,
            }
            answer = next;
        }
        (answer == value && uses[answer.index()] == 1).then_some(with)
    }

    /// What combined with a total leaves it as it was.
    fn nothing(&self) -> u64 {
        let nothing = match self.operation {
            Binary::Mul => 1,
            Binary::And => u64::MAX,
            _ => 0,
        };
        super::model::wrap(self.total, nothing)
    }

    /// Whether a number of `class` keeps every bit a total does.
    fn holds(&self, class: Class) -> bool {
        match (class, self.total.width()) {
            (Class::Natural, _) => true,
            (Class::Bounded(_), Some(bits)) => class.width().is_some_and(|kept| kept >= bits),
            _ => false,
        }
    }

    /// Whether a step hands each cell on as the function was passed it.
    fn keeps_cells(&self, source: &Program, region: RegionId, call: usize) -> bool {
        let Op::Call { args, .. } = source.ops(region)[call] else {
            unreachable!("a step is a call");
        };
        let params = source.region(self.looped.unwrap_or(self.body)).params;
        let mut passed = source.values(args).iter().zip(source.values(params));
        passed.all(|(&arg, &param)| !source.class(param).is_cell() || arg == param)
    }
}

/// The body of the loop a function is, where it is nothing but one over its
/// own parameters, and what is known before it.
fn looped(source: &Program, body: RegionId) -> Option<RegionId> {
    let (last, before) = source.ops(body).split_last()?;
    let Op::Loop {
        initial,
        body: round,
    } = *last
    else {
        return None;
    };
    let constant = |op: &Op| {
        matches!(
            op,
            Op::Constant { .. } | Op::NaturalConstant(_) | Op::Known(_) | Op::BufferEmpty { .. }
        )
    };
    (source.region(body).terminator.is_none()
        && source.values(initial) == source.values(source.region(body).params)
        && before.iter().all(constant))
    .then_some(round)
}

fn arms(source: &Program, region: RegionId) -> [RegionId; 2] {
    let Some(&Op::If {
        then_region,
        else_region,
        ..
    }) = source.ops(region).last()
    else {
        unreachable!("a way out that branches ends in a branch");
    };
    [then_region, else_region]
}

/// The operations combining the answer of the call at `call` with anything.
fn operations(source: &Program, region: RegionId, call: usize) -> Vec<Binary> {
    let mut ops = source.walk(region).skip(call);
    let mut answer = ops.next().expect("a step's call").1[0];
    let mut used = Vec::new();
    for (op, results) in ops {
        if !source.operands(op).any(|value| value == answer) {
            continue;
        }
        if let Op::Binary { op, .. } = *op {
            used.push(op);
        }
        answer = results[0];
    }
    used
}

/// Each value known to be a number, however it is held.
fn numbers(source: &Program) -> Vec<Option<u64>> {
    let mut numbers = vec![None; source.values_count()];
    for body in source.functions().iter().filter_map(Function::body) {
        for (op, results) in source.walk_within(body) {
            match *op {
                Op::Constant { value } => numbers[results[0].index()] = Some(value),
                Op::Convert { value } => {
                    let class = source.class(results[0]);
                    let kept = |&number: &u64| super::model::wrap(class, number) == number;
                    numbers[results[0].index()] = numbers[value.index()].filter(kept);
                }
                _ => {}
            }
        }
    }
    numbers
}

/// Whether the order and grouping of a run of `operation` do not matter.
const fn is_unordered(operation: Binary) -> bool {
    matches!(
        operation,
        Binary::Add | Binary::Mul | Binary::And | Binary::Or | Binary::Xor
    )
}

/// One function written as a loop.
struct Writer<'a> {
    rebuild: &'a Rebuild<'a>,
    uses: &'a [usize],
    numbers: &'a [Option<u64>],
    plan: &'a Plan,
    total: Cell<Option<ValueId>>,
}

impl<'a> Writer<'a> {
    const fn new(
        rebuild: &'a Rebuild<'a>,
        uses: &'a [usize],
        numbers: &'a [Option<u64>],
        plan: &'a Plan,
    ) -> Self {
        Self {
            rebuild,
            uses,
            numbers,
            plan,
            total: Cell::new(None),
        }
    }

    fn function(mut self, b: &mut Builder, params: &[ValueId]) {
        let source = self.rebuild.source();
        let mut round = self.plan.body;
        if let Some(looped) = self.plan.looped {
            round = looped;
            let before = source.ops(self.plan.body).len() - 1;
            for (op, results) in source.walk(self.plan.body).take(before) {
                self.rebuild.copy(b, *op, results, &mut Copied);
            }
        }
        let mut initial = params.to_vec();
        initial.push(b.constant(self.plan.total, self.plan.nothing()));
        let effects = source.function(self.plan.function).contract.effects;
        b.loop_(&initial, &[], |b, state| {
            b.ends(if effects == Effects::Inert {
                Termination::Ends
            } else {
                Termination::MayHang
            });
            let (&total, params) = state.split_last().expect("a loop carries its total");
            self.total.set(Some(total));
            for (&was, &now) in source
                .values(source.region(round).params)
                .iter()
                .zip(params)
            {
                self.rebuild.stands_for(was, now);
            }
            self.leave(b, round);
        });
    }

    /// The total with `value` combined with it.
    fn add(&self, b: &mut Builder, total: ValueId, value: ValueId) -> ValueId {
        let class = self.plan.total;
        let value = held(b, value, class);
        let room = match (class.width(), self.plan.operation) {
            (Some(bits), Binary::Add) => Class::fixed((bits + 1).min(64)),
            (Some(bits), Binary::Mul) => Class::fixed((bits * 2).min(64)),
            _ => class,
        };
        let combined = b.binary_at(room, self.plan.operation, total, value);
        held(b, combined, class)
    }

    const fn total(&self) -> ValueId {
        self.total.get().expect("a total is carried in its loop")
    }

    /// Write `region`, which leaves the function.
    fn leave(&mut self, b: &mut Builder, region: RegionId) {
        let source = self.rebuild.source();
        match self.plan.tail(source, self.uses, region) {
            Tail::Branch => {
                let before = source.ops(region).len() - 1;
                self.copy(b, region, 0..before);
                let Op::If { condition, .. } = source.ops(region)[before] else {
                    unreachable!("a way out that branches ends in a branch");
                };
                let [then, other] = arms(source, region);
                let condition = self.rebuild.value(condition);
                let writer = std::cell::RefCell::new(self);
                b.if_(
                    condition,
                    &[],
                    |b| writer.borrow_mut().leave(b, then),
                    |b| writer.borrow_mut().leave(b, other),
                );
            }
            Tail::Step { call, with } => self.step(b, region, call, &with),
            Tail::Base => {
                let unread = self.unread_answer(region);
                for (at, (op, results)) in source.walk(region).enumerate() {
                    if !unread[at] && !self.op(self.rebuild, b, *op, results) {
                        self.rebuild.copy(b, *op, results, self);
                    }
                }
                let Some(leaving) = source.region(region).terminator else {
                    return;
                };
                let as_return = Terminator {
                    exit: match leaving.exit {
                        Exit::Yield => Exit::Return,
                        other => other,
                    },
                    ..leaving
                };
                self.exit(self.rebuild, b, as_return);
            }
        }
    }

    /// Which instructions of `region` only compute an answer that leaves
    /// the total as it was, which [`Self::exit`] therefore never reads.
    fn unread_answer(&self, region: RegionId) -> Vec<bool> {
        let source = self.rebuild.source();
        let mut unread = vec![false; source.ops(region).len()];
        let Some(&answer) = source.outgoing(region).first() else {
            return unread;
        };
        if self.numbers[answer.index()] != Some(self.plan.nothing()) {
            return unread;
        }
        let mut read_once_here = vec![answer];
        for (at, (op, results)) in (0..unread.len()).rev().zip(source.walk(region).rev()) {
            if pure(op) && matches!(results, [result] if read_once_here.contains(result)) {
                unread[at] = self.uses[results[0].index()] == 1;
            }
            if unread[at] {
                read_once_here.extend(source.operands(op));
            }
        }
        unread
    }

    /// Another time round: what the call was passed, and the total with
    /// what was to be combined with its answer.
    fn step(&mut self, b: &mut Builder, region: RegionId, call: usize, with: &[ValueId]) {
        let source = self.rebuild.source();
        self.copy(b, region, 0..call);
        let ops: Vec<_> = source.walk(region).collect();
        let mut answer = ops[call].1[0];
        for &(op, results) in &ops[call + 1..] {
            if source.operands(op).any(|value| value == answer) {
                answer = results[0];
            } else {
                self.rebuild.copy(b, *op, results, self);
            }
        }
        let mut total = self.total();
        for &value in with {
            total = self.add(b, total, self.rebuild.value(value));
        }
        let Op::Call { args, .. } = *ops[call].0 else {
            unreachable!("a step is a call");
        };
        let round = self.plan.looped.unwrap_or(self.plan.body);
        let params = source.values(source.region(round).params);
        let mut next: Vec<_> = self
            .rebuild
            .args(args)
            .into_iter()
            .zip(params)
            .map(|(value, &param)| held(b, value, source.class(param)))
            .collect();
        next.push(total);
        b.continue_(&next);
    }

    fn copy(&mut self, b: &mut Builder, region: RegionId, ops: std::ops::Range<usize>) {
        let source = self.rebuild.source();
        for (op, results) in source.walk(region).take(ops.end).skip(ops.start) {
            if !self.op(self.rebuild, b, *op, results) {
                self.rebuild.copy(b, *op, results, self);
            }
        }
    }
}

/// `value` at `class`, keeping its low bits where it is wider.
fn held(b: &mut Builder, value: ValueId, class: Class) -> ValueId {
    if b.class(value) == class {
        value
    } else {
        b.convert(class, value)
    }
}

impl Pass for Writer<'_> {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if !matches!(op, Op::Loop { .. }) {
            return false;
        }
        rebuild.copy(b, op, results, &mut Within(self));
        true
    }

    /// The function's answer takes in the total, and another time round of
    /// its own loop carries it.
    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        match terminator.exit {
            Exit::Return => {
                let answer = rebuild.source().values(terminator.values)[0];
                let mut total = self.total();
                if self.numbers[answer.index()] != Some(self.plan.nothing()) {
                    total = self.add(b, total, rebuild.value(answer));
                }
                let total = held(b, total, self.plan.result);
                b.ret(&[total]);
                true
            }
            Exit::Continue => {
                let mut next = rebuild.args(terminator.values);
                next.push(self.total());
                b.continue_(&next);
                true
            }
            _ => false,
        }
    }
}

/// What lies in a loop of the function's, whose own rounds carry no total.
struct Within<'w, 'a>(&'w mut Writer<'a>);

impl Pass for Within<'_, '_> {
    fn op(&mut self, _: &Rebuild<'_>, _: &mut Builder, _: Op, _: &[ValueId]) -> bool {
        false
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        terminator.exit == Exit::Return && self.0.exit(rebuild, b, terminator)
    }
}

/// Whether an instruction neither reads nor writes anything outside the
/// values it is passed, and cannot fail: what may be evaluated anywhere
/// its operands are. Room in a buffer is not: it is made for something
/// outside to write into, so each is its own, wherever it is asked for.
const fn pure(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::NaturalConstant(_)
            | Op::AddressOf(_)
            | Op::Cell { .. }
            | Op::CellTag { .. }
            | Op::CellField { .. }
            | Op::BufferEmpty { .. }
            | Op::Known(_)
            | Op::BufferPush { .. }
            | Op::BufferAppend { .. }
            | Op::BufferReplace { .. }
            | Op::BufferMove { .. }
            | Op::BufferPrepend { .. }
            | Op::BufferExtend { .. }
            | Op::BufferField { .. }
            | Op::BufferDifference { .. }
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Shift { .. }
            | Op::Convert { .. }
            | Op::Float { .. }
            | Op::Count { .. }
            | Op::Truncate { .. }
    )
}

/// Whether an instruction, with everything in the regions it holds, is such
/// work, and leaves only to what follows it.
fn is_pure(source: &Program, op: &Op) -> bool {
    let answers = |region: RegionId| {
        source.yielded(region).is_some() && source.ops(region).iter().all(|op| is_pure(source, op))
    };
    match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => answers(then_region) && answers(else_region),
        _ => pure(op),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skips_self_call_with_no_results() {
        let (mut program, _) = Program::new("main");
        let recurse = program.declare("recurse", &[Class::Natural], &[]);
        program.define(recurse, |b, params| {
            b.call(recurse, params);
            b.ret(&[]);
        });
        let body = program.function(recurse).body().unwrap();
        let plan = Plan {
            function: recurse,
            body,
            looped: None,
            operation: Binary::Add,
            result: Class::Natural,
            total: Class::Natural,
        };
        let ops: Vec<_> = program.walk(body).collect();
        let param = program.values(program.region(body).params)[0];

        assert_eq!(
            plan.combined(&program, &program.use_counts(), &ops, param),
            None
        );
    }

    #[test]
    fn skips_recursive_result_read_by_resultless_branch() {
        let (mut program, entry) = Program::new("main");
        program.define(entry, |b, _| {
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        let class = Class::fixed(1);
        let recurse = program.declare("recurse", &[Class::Word], &[class]);
        program.define(recurse, |b, params| {
            let result = b.call_one(recurse, params);
            b.if_(
                params[0],
                &[],
                |b| {
                    b.keep(result);
                    b.yield_(&[]);
                },
                |b| b.yield_(&[]),
            );
            let zero = b.constant(class, 0);
            b.ret(&[zero]);
        });

        super::super::validate(&program).unwrap();
        assert_eq!(accumulate(&program).render(), program.render());
    }
}
