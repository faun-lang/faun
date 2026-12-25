//! Deletes unused computations and results from the lowered IR.
//!
//! Calls and observable stores stay even if their results are unused. The
//! entry and external functions keep their signatures.
//!
//! A pure call or loop is only deleted if nothing reads its results and it is
//! known to end. A result may be unread because it was replaced by a range,
//! and that range only holds if the call or loop ends.

use barb::index::append_range;

use super::contract::Effects;
use super::rewrite::Replacements;
use super::{
    DataId, Definition, Exit, FunctionId, Op, Origin, Program, Range, Region, RegionId, Returns,
    Span, Termination, Terminator, ValueId,
};

/// Deletes everything in `program` that nothing reads. The deleted values stay
/// in its pools until [`super::drop_unwritten`].
#[must_use]
pub(crate) fn prune(mut program: Program) -> Program {
    undefine_uncalled(&mut program);
    let read = Read::of(&program);
    let mut cut = Cut {
        dropped: vec![false; program.ops.len()],
        forwarded: Replacements::default(),
        read,
    };
    for id in program.functions.ids() {
        if let Some(body) = program.functions[id].body() {
            let kept = Kept {
                returned: cut.read.usage.returned[id.index()].clone(),
                ..Kept::default()
            };
            cut.region(&mut program, body, &kept);
        }
    }
    let Cut {
        read,
        mut dropped,
        forwarded,
    } = cut;
    for (region, &reached) in program.regions.iter_mut().zip(&read.regions) {
        if !reached {
            dropped[region.ops.range()].fill(true);
            *region = Region {
                params: Range::EMPTY,
                ops: Range::EMPTY,
                terminator: None,
                termination: Termination::Unsaid,
            };
        }
    }
    sign_again(&mut program, &read.usage.returned);
    forwarded.apply_without(&mut program, &dropped);
    pack(&mut program);
    program
}

/// Replaces each function that can't be reached from the entry by an empty
/// external declaration, so that no pass works on its body. Function IDs don't
/// change.
pub(crate) fn undefine_uncalled(program: &mut Program) {
    let mut called = vec![false; program.functions.len()];
    let mut regions = Vec::new();
    let mut call = |id: FunctionId, regions: &mut Vec<RegionId>| {
        if !std::mem::replace(&mut called[id.index()], true) {
            regions.extend(program.functions[id].body());
        }
    };
    call(program.entry(), &mut regions);
    if let Some(census) = program.census {
        call(census, &mut regions);
    }
    while let Some(region) = regions.pop() {
        if let Some(Exit::TailCall(function)) =
            program.region(region).terminator.map(|end| end.exit)
        {
            call(function, &mut regions);
        }
        for op in program.ops(region) {
            match *op {
                Op::Call { function, .. } => call(function, &mut regions),
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => regions.extend([then_region, else_region]),
                Op::Loop { body, .. } => regions.push(body),
                _ => {}
            }
        }
    }
    for (function, called) in program.functions.iter_mut().zip(called) {
        if !called && function.body().is_some() {
            function.definition = Definition::External;
            function.params = Range::EMPTY;
            function.parameters = Range::EMPTY;
            function.returns = Returns::Values(Range::EMPTY);
        }
    }
}

const ALIGNED: u32 = 16;

/// Removes unused data and moves the rest together. IDs stay valid, and each
/// datum keeps its alignment, up to `ALIGNED` bytes.
///
/// Globals that are all zeros are moved to the end. The image can leave them
/// out, because the loader fills that part with zeros.
fn pack(program: &mut Program) {
    let named = named(program);
    let within_table = within_table(program);
    let zeroed = zeroed(program);
    let (mut data, mut globals) = (Vec::new(), Vec::new());
    let mut spans: Vec<Span> = program.spans.iter().copied().collect();
    for pass in [false, true] {
        for (at, span) in spans.iter_mut().enumerate() {
            if zeroed[at] != pass {
                continue;
            }
            if !named[at] {
                *span = Span {
                    origin: span.origin,
                    start: 0,
                    len: 0,
                };
                continue;
            }
            let (from, to) = match span.origin {
                Origin::Data => (&program.data, &mut data),
                Origin::Globals => (&program.globals, &mut globals),
            };
            if !within_table.contains(&at) {
                let alignment = 1 << span.start.trailing_zeros().min(ALIGNED.trailing_zeros());
                to.resize(to.len().next_multiple_of(alignment), 0);
            }
            let (start, len) = range(span);
            span.start = u32::try_from(to.len()).expect("no longer than it was");
            to.extend_from_slice(&from[start..start + len]);
        }
    }
    for (slot, span) in program.spans.iter_mut().zip(spans) {
        *slot = span;
    }
    program.data = data;
    program.globals = globals;
}

/// Returns the slots of the table of cell sizes, apart from the first.
/// `cell.sweep` steps through the table by a fixed stride, so there can't be
/// padding between the slots.
fn within_table(program: &Program) -> std::ops::Range<usize> {
    program
        .kept_heap
        .and_then(|heap| heap.runs)
        .map_or(0..0, |runs| {
            let first = runs.slots.index();
            first + 1..first + runs.count
        })
}

/// Returns which data are used by an instruction.
fn named(program: &Program) -> Vec<bool> {
    let mut named = vec![false; program.spans.len()];
    for op in &program.ops {
        if let Op::AddressOf(data) | Op::NaturalConstant(data) = *op {
            named[data.index()] = true;
        }
    }
    // `cell.sweep` uses every slot, even if no `cell.take` names it.
    let rest = within_table(program);
    if !rest.is_empty() && named[rest.start - 1] {
        named[rest].fill(true);
    }
    named
}

fn zeroed(program: &Program) -> Vec<bool> {
    let zero = |span: &Span| {
        let (start, len) = range(span);
        span.origin == Origin::Globals
            && program.globals[start..start + len]
                .iter()
                .all(|&byte| byte == 0)
    };
    program.spans.iter().map(zero).collect()
}

fn range(span: &Span) -> (usize, usize) {
    let start = usize::try_from(span.start).expect("a validated datum offset");
    let len = usize::try_from(span.len).expect("a validated datum length");
    (start, len)
}

/// Rebuilds the signature pool without the classes of deleted results.
fn sign_again(program: &mut Program, returned: &[Vec<bool>]) {
    let source = std::mem::take(&mut program.signature);
    let signature = &mut program.signature;
    for (function, kept) in program.functions.iter_mut().zip(returned) {
        function.params = append_range(signature, &source[function.params.range()]);
        let Returns::Values(returns) = function.returns else {
            continue;
        };
        let start = signature.len();
        let classes = source[returns.range()].iter().zip(kept);
        signature.extend(classes.filter(|&(_, &kept)| kept).map(|(&class, _)| class));
        function.returns = Returns::Values(Range::of(start, signature.len() - start));
    }
}

/// Which of the values that leave a region by each exit are kept.
#[derive(Clone, Default)]
struct Kept {
    returned: Vec<bool>,
    yielded: Vec<bool>,
    broken: Vec<bool>,
}

struct Cut {
    read: Read,
    dropped: Vec<bool>,
    forwarded: Replacements,
}

impl Cut {
    fn region(&mut self, program: &mut Program, region: RegionId, kept: &Kept) {
        for at in program.regions[region].ops.range() {
            self.op(program, at, kept);
        }
        if let Some(Terminator { exit, values, at }) = program.regions[region].terminator {
            let kept = match exit {
                Exit::Return => &kept.returned,
                Exit::Yield => &kept.yielded,
                Exit::Break => &kept.broken,
                Exit::Continue | Exit::TailCall(_) => return,
            };
            let values = keep(program, values, kept);
            program.regions[region].terminator = Some(Terminator { exit, values, at });
        }
    }

    fn op(&mut self, program: &mut Program, at: usize, kept: &Kept) {
        let (op, run) = (program.ops[at], program.results[at]);
        if !self.read.is_needed(program, &op, program.values(run)) {
            self.dropped[at] = true;
            return;
        }
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                let mut mask = self.read.read_of(program.values(run));
                self.forward_shared(program, [then_region, else_region], run, &mut mask);
                let kept = Kept {
                    yielded: mask,
                    ..kept.clone()
                };
                self.region(program, then_region, &kept);
                self.region(program, else_region, &kept);
                program.results[at] = keep(program, run, &kept.yielded);
            }
            Op::Loop { body, .. } => {
                let kept = Kept {
                    returned: kept.returned.clone(),
                    yielded: Vec::new(),
                    broken: self.read.read_of(program.values(run)),
                };
                self.region(program, body, &kept);
                program.results[at] = keep(program, run, &kept.broken);
            }
            Op::Call { function, args, .. } => {
                if self.forward(program, function, args, run).is_some() {
                    self.dropped[at] = true;
                } else {
                    let kept = &self.read.usage.returned[function.index()];
                    program.results[at] = keep(program, run, kept);
                }
            }
            _ => {}
        }
    }

    /// If both arms of a branch yield the same value, uses that value in place
    /// of the branch's result.
    ///
    /// The branch stays. Addresses are left alone, because claims are placed
    /// later, on the values that are still read. If only the address of an
    /// object were read after the branch, nothing would show that the object
    /// is still in use.
    fn forward_shared(
        &mut self,
        source: &Program,
        [then_region, else_region]: [RegionId; 2],
        results: Range,
        mask: &mut [bool],
    ) {
        let (Some(left), Some(right)) = (source.yielded(then_region), source.yielded(else_region))
        else {
            return;
        };
        for (at, &result) in source.values(results).iter().enumerate() {
            let value = left[at];
            if mask[at]
                && value == right[at]
                && source.class(value) == source.class(result)
                && !matches!(
                    source.class(value),
                    super::Class::Address | super::Class::Frame(_)
                )
            {
                self.forwarded.record(result, value);
                mask[at] = false;
            }
        }
    }

    // If bounds show that a function's loop never continues and only returns
    // its initial parameters, the call can be replaced by its arguments.
    fn forward(
        &mut self,
        p: &Program,
        function: FunctionId,
        args: Range,
        results: Range,
    ) -> Option<()> {
        let f = p.function(function);
        if p.layout.is_some() || f.contract.effects == Effects::Observable {
            return None;
        }
        let entry = f.body()?;
        let [Op::Loop { initial, body }] = p.ops(entry) else {
            return None;
        };
        if p.values(*initial) != p.values(p.region(entry).params)
            || p.region(*body).terminator?.exit != Exit::Return
            || p.walk(*body)
                .any(|(op, out)| self.read.is_needed(p, op, out))
        {
            return None;
        }
        let params = p.values(p.region(*body).params);
        let mut pairs = vec![];
        let (results, returned) = (p.values(results), p.outgoing(*body));
        // A function that was already cut only returns the results that are
        // read.
        let is_cut = returned.len() < results.len();
        let kept = &self.read.usage.returned[function.index()];
        let results = (results.iter().zip(kept)).filter(|&(_, &kept)| kept || !is_cut);
        for ((&result, _), returned) in results.zip(returned) {
            if !self.read.values[result.index()] {
                continue;
            }
            let arg = p.values(args)[params.iter().position(|x| x == returned)?];
            if p.class(result) != p.class(arg) {
                return None;
            }
            pairs.push((result, arg));
        }
        for (result, arg) in pairs {
            self.forwarded.record(result, arg);
        }
        Some(())
    }
}

/// Returns the values of `run` that `kept` marks, as a new range.
fn keep(program: &mut Program, run: Range, kept: &[bool]) -> Range {
    if kept.iter().all(|&kept| kept) {
        return run;
    }
    let values: Vec<_> = (program.values(run).iter().zip(kept))
        .filter(|&(_, &kept)| kept)
        .map(|(&value, _)| value)
        .collect();
    program.store_operands(&values)
}

#[derive(Clone, Copy, Default)]
struct RegionResults<'a> {
    yields: &'a [ValueId],
    breaks: &'a [ValueId],
}

pub(super) struct Read {
    values: Vec<bool>,
    regions: Vec<bool>,
    address_of: Vec<Option<DataId>>,
    usage: Usage,
}

/// What is known about globals and functions in the whole program. Each round
/// reads the facts of the previous round and collects new ones.
#[derive(Clone, PartialEq, Eq)]
struct Usage {
    globals: Vec<bool>,
    returned: Vec<Vec<bool>>,
}

impl Usage {
    fn reset(&mut self, source: &Program) {
        self.globals.fill(false);
        for (id, function) in source.functions.iter_enumerated() {
            self.returned[id.index()].fill(id == source.entry() || function.body().is_none());
        }
    }
}

impl Read {
    /// Starts with every result and every addressed global in use, and repeats
    /// until nothing changes. Each round can only find fewer uses, so this
    /// ends.
    pub(super) fn of(source: &Program) -> Self {
        let mut address_of = vec![None; source.values_count()];
        let mut globals = vec![false; source.spans.len()];
        for (op, &results) in source.ops.iter().zip(&source.results) {
            if let Op::AddressOf(data) = *op {
                address_of[source.values(results)[0].index()] = Some(data);
                globals[data.index()] = true;
            }
        }
        let returned = source
            .functions()
            .iter()
            .map(|function| vec![true; source.signature(function.returns.classes()).len()])
            .collect();
        let mut read = Self {
            values: vec![false; source.values_count()],
            regions: vec![false; source.regions.len()],
            address_of,
            usage: Usage { globals, returned },
        };
        let mut next = read.usage.clone();
        loop {
            next.reset(source);
            for (id, function) in source.functions.iter_enumerated() {
                if let Some(body) = function.body() {
                    read.region(source, id, body, RegionResults::default(), &mut next);
                }
            }
            if next == read.usage {
                return read;
            }
            std::mem::swap(&mut read.usage, &mut next);
            read.values.fill(false);
            read.regions.fill(false);
        }
    }

    pub(super) fn reaches(&self, region: RegionId) -> bool {
        self.regions[region.index()]
    }

    pub(super) fn is_needed(&self, source: &Program, op: &Op, results: &[ValueId]) -> bool {
        match *op {
            Op::Call { function, .. }
                if source.function(function).contract.effects == Effects::Inert =>
            {
                results.iter().any(|value| self.values[value.index()])
            }
            Op::Store { address, .. } => !self.unread(address),
            Op::Call { .. } | Op::Keep { .. } | Op::Claim { .. } | Op::Release { .. } => true,
            Op::Block { block, .. } if block.writes() => true,
            Op::If { then_region, .. } => self.regions[then_region.index()],
            Op::Loop { body, .. } => self.regions[body.index()],
            _ => results.iter().any(|value| self.values[value.index()]),
        }
    }

    /// Marks the values that a region reads. It goes through the instructions
    /// backwards, so that all uses of a value are seen before its definition.
    fn region(
        &mut self,
        source: &Program,
        function: FunctionId,
        region: RegionId,
        region_results: RegionResults<'_>,
        next: &mut Usage,
    ) {
        self.regions[region.index()] = true;
        if let Some(terminator) = source.region(region).terminator {
            self.leaves(source, function, terminator, region_results, next);
        }
        for (op, results) in source.walk(region).rev() {
            if !self.needed(source, op, results) {
                continue;
            }
            match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.read(condition, next);
                    let arms = RegionResults {
                        yields: results,
                        breaks: region_results.breaks,
                    };
                    self.region(source, function, then_region, arms, next);
                    self.region(source, function, else_region, arms, next);
                }
                Op::Loop { initial, body } => {
                    for &value in source.values(initial) {
                        self.read(value, next);
                    }
                    let state = RegionResults {
                        yields: &[],
                        breaks: results,
                    };
                    self.region(source, function, body, state, next);
                }
                Op::Store { address, value, .. } => {
                    // A store to a global uses its address, but doesn't count
                    // as reading the global.
                    self.values[address.index()] = true;
                    self.read(value, next);
                }
                _ => self.instruction(source, op, results, next),
            }
        }
    }

    fn instruction(&mut self, source: &Program, op: &Op, results: &[ValueId], next: &mut Usage) {
        if let Op::Call { function, .. } = *op {
            for (kept, result) in next.returned[function.index()].iter_mut().zip(results) {
                *kept |= self.values[result.index()];
            }
        }
        for value in source.operands(op) {
            self.read(value, next);
        }
    }

    fn leaves(
        &mut self,
        source: &Program,
        function: FunctionId,
        terminator: Terminator,
        region_results: RegionResults<'_>,
        next: &mut Usage,
    ) {
        // A function and the one it tail-calls must return the same results.
        if let Exit::TailCall(callee) = terminator.exit {
            for at in 0..next.returned[callee.index()].len() {
                next.returned[callee.index()][at] |= self.usage.returned[function.index()][at];
                next.returned[function.index()][at] |= self.usage.returned[callee.index()][at];
            }
        }
        for (at, &value) in source.values(terminator.values).iter().enumerate() {
            let kept = match terminator.exit {
                Exit::Return => self.usage.returned[function.index()][at],
                Exit::Yield => self.values[region_results.yields[at].index()],
                Exit::Break => self.values[region_results.breaks[at].index()],
                Exit::Continue | Exit::TailCall(_) => true,
            };
            self.values[value.index()] |= kept;
            self.escape(value, next);
        }
    }

    fn read_of(&self, values: &[ValueId]) -> Vec<bool> {
        values
            .iter()
            .map(|value| self.values[value.index()])
            .collect()
    }

    /// Returns whether an instruction has to stay, before its regions have
    /// been marked. A branch or loop stays if something in it has an effect,
    /// may run forever or leaves the surrounding region, even if its results
    /// are unused.
    fn needed(&self, source: &Program, op: &Op, results: &[ValueId]) -> bool {
        let returned = || results.iter().any(|value| self.values[value.index()]);
        match *op {
            Op::Call { function, .. }
                if source.function(function).contract.effects == Effects::Inert =>
            {
                returned()
            }
            Op::Store { address, .. } => !self.unread(address),
            Op::Call { .. } | Op::Keep { .. } | Op::Claim { .. } | Op::Release { .. } => true,
            Op::Block { block, .. } if block.writes() => true,
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                returned()
                    || self.acts(source, then_region)
                    || self.acts(source, else_region)
                    || leaves(source, then_region)
                    || leaves(source, else_region)
                    || stops_here(source, then_region)
                    || stops_here(source, else_region)
            }
            Op::Loop { body, .. } => {
                returned()
                    || self.acts(source, body)
                    || may_hang(source, body)
                    || returns(source, body)
                    || source.exits(body, Exit::Break).is_empty()
            }
            _ => returned(),
        }
    }

    fn acts(&self, source: &Program, region: RegionId) -> bool {
        source.every(region).any(|op| match *op {
            Op::Store { address, .. } => !self.unread(address),
            Op::Call { .. } | Op::Keep { .. } | Op::Claim { .. } | Op::Release { .. } => true,
            Op::Block { block, .. } if block.writes() => true,
            Op::Loop { body, .. } => may_hang(source, body),
            _ => false,
        })
    }

    fn read(&mut self, value: ValueId, next: &mut Usage) {
        self.values[value.index()] = true;
        self.escape(value, next);
    }

    /// Marks a global as read if its address is used by anything other than a
    /// direct store.
    fn escape(&self, value: ValueId, next: &mut Usage) {
        if let Some(data) = self.address_of[value.index()] {
            next.globals[data.index()] = true;
        }
    }

    fn unread(&self, address: ValueId) -> bool {
        self.address_of[address.index()].is_some_and(|data| !self.usage.globals[data.index()])
    }
}

/// Returns whether the loop may run forever. A loop without a `Continue` exit
/// ends, even if that wasn't known before.
fn may_hang(source: &Program, body: RegionId) -> bool {
    source.region(body).termination != Termination::Ends
        && !source.exits(body, Exit::Continue).is_empty()
}

fn leaves(source: &Program, region: RegionId) -> bool {
    let live = source.region(region);
    if live
        .terminator
        .is_some_and(|terminator| terminator.exit != Exit::Yield)
    {
        return true;
    }
    source.walk(region).any(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => leaves(source, then_region) || leaves(source, else_region),
        // A `break` or `continue` in a loop doesn't leave the region around
        // the loop.
        Op::Loop { body, .. } => returns(source, body),
        _ => false,
    })
}

fn stops_here(source: &Program, region: RegionId) -> bool {
    source.region(region).terminator.is_none()
}

fn returns(source: &Program, region: RegionId) -> bool {
    let live = source.region(region);
    if live
        .terminator
        .is_some_and(|terminator| terminator.exit == Exit::Return)
    {
        return true;
    }
    source.walk(region).any(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => returns(source, then_region) || returns(source, else_region),
        Op::Loop { body, .. } => returns(source, body),
        _ => false,
    })
}
