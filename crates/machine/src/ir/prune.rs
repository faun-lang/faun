//! Delete unused computations and results from the lowered IR.
//!
//! Calls and observable stores remain even when their results are unused. Entry
//! and external signatures follow their interface contracts. A pure loop may be
//! elided when its result is unused and divergence is unobservable.

use barb::index::append_range;

use super::contract::Effects;
use super::rewrite::Declarations;
use super::{
    Builder, DataId, Exit, FunctionId, Op, Origin, Program, RegionId, Returns, Span, Terminator,
    ValueId, rewrite,
};

#[must_use]
pub(crate) fn prune(source: &Program) -> Program {
    let (declared, mut pass) = plan(source);
    let mut pruned = rewrite::rebuild_declared(source, declared, &mut pass);
    pack(&mut pruned);
    pruned
}

pub(super) fn plan(source: &Program) -> (Declarations, impl rewrite::Pass) {
    let read = Read::of(source);
    let declared = declarations(source, &read.returned);
    let pass = Prune {
        read,
        function: FunctionId::at(0),
        yields: Vec::new(),
        breaks: Vec::new(),
    };
    (declared, pass)
}

const ALIGNED: u32 = 16;

/// Preserve data IDs and existing alignment up to `ALIGNED` so surviving
/// references stay valid. Globals whose bytes are all zero follow the
/// others, so an image need hold only the first part: the rest is zeros the
/// loader supplies.
pub(super) fn pack(program: &mut Program) {
    let named = named(program);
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
            let alignment = 1 << span.start.trailing_zeros().min(ALIGNED.trailing_zeros());
            to.resize(to.len().next_multiple_of(alignment), 0);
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

/// Which data an instruction addresses.
fn named(program: &Program) -> Vec<bool> {
    let mut named = vec![false; program.spans.len()];
    for function in program.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for op in program.every(body) {
            if let Op::AddressOf(data) | Op::NaturalConstant(data) = *op {
                named[data.index()] = true;
            }
        }
    }
    // cell.sweep walks the whole table by stride from its first slot.
    // A slot without a direct cell.take can still be read and written.
    if let Some(runs) = program.kept_heap.and_then(|heap| heap.runs) {
        let first = runs.slots.index();
        if named[first] {
            named[first..first + runs.count].fill(true);
        }
    }
    named
}

/// Which data are globals of nothing but zeros.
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

/// Rebuild the signature pool so unused classes do not survive through old
/// signatures.
fn declarations(source: &Program, returned: &[Vec<bool>]) -> Declarations {
    let mut declared = Declarations::of(source);
    declared.signature.clear();
    for (id, kept) in returned.iter().enumerate() {
        let function = &mut declared.functions[FunctionId::at(id)];
        let params = source.signature(function.params);
        function.params = append_range(&mut declared.signature, params);
        let Returns::Values(returns) = function.returns else {
            continue;
        };
        let classes: Vec<_> = source
            .signature(returns)
            .iter()
            .zip(kept)
            .filter(|&(_, &kept)| kept)
            .map(|(&class, _)| class)
            .collect();
        function.returns = Returns::Values(append_range(&mut declared.signature, &classes));
    }
    declared
}

struct Prune {
    read: Read,
    function: FunctionId,
    /// Result masks are in nesting order, with the innermost last.
    yields: Vec<Vec<bool>>,
    breaks: Vec<Vec<bool>>,
}

impl rewrite::Pass for Prune {
    fn op(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        if !self.read.is_needed(rebuild.source(), &op, results) {
            return true;
        }
        match op {
            Op::If { .. } | Op::Loop { .. } => {
                self.container(rebuild, b, op, results);
                true
            }
            _ => self.call(rebuild, b, op, results),
        }
    }

    fn enter(
        &mut self,
        _: &rewrite::Rebuild<'_>,
        _: &mut Builder,
        function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        self.function = function;
        params.to_vec()
    }

    fn exit(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        terminator: Terminator,
    ) -> bool {
        let kept = match terminator.exit {
            Exit::Return => &self.read.returned[self.function.index()],
            Exit::Yield => self.yields.last().expect("a yield within an if"),
            Exit::Break => self.breaks.last().expect("a break within a loop"),
            Exit::Continue | Exit::TailCall(_) => return false,
        };
        let values: Vec<_> = rebuild
            .source()
            .values(terminator.values)
            .iter()
            .zip(kept)
            .filter(|&(_, &kept)| kept)
            .map(|(&value, _)| rebuild.value(value))
            .collect();
        match terminator.exit {
            Exit::Return => b.ret(&values),
            Exit::Yield => b.yield_(&values),
            Exit::Break => b.break_(&values),
            Exit::Continue | Exit::TailCall(_) => unreachable!("copied as it is"),
        }
        true
    }
}

impl Prune {
    fn container(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) {
        let kept: Vec<_> = results
            .iter()
            .filter(|value| self.read.values[value.index()])
            .copied()
            .collect();
        let mask = self.read.read_of(results);
        let fresh = match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.yields.push(mask);
                let fresh = rebuild.if_(
                    b,
                    rebuild.value(condition),
                    &kept,
                    then_region,
                    else_region,
                    self,
                );
                self.yields.pop();
                fresh
            }
            Op::Loop { initial, body } => {
                self.breaks.push(mask);
                let classes = rebuild.classes(&kept);
                let fresh = b.loop_(&rebuild.args(initial), &classes, |b, params| {
                    rebuild.region(b, body, params, self);
                });
                self.breaks.pop();
                fresh
            }
            _ => unreachable!("only an if or a loop can contain regions"),
        };
        for (&was, now) in kept.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
    }

    fn call(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        let Op::Call { function, args } = op else {
            return false;
        };
        let kept = &self.read.returned[function.index()];
        if kept.iter().all(|&kept| kept) {
            return false;
        }
        let returned = b.call(function, &rebuild.args(args));
        let old = results.iter().zip(kept).filter(|&(_, &kept)| kept);
        for ((&was, _), now) in old.zip(returned) {
            rebuild.stands_for(was, now);
        }
        true
    }
}

#[derive(Clone, Copy, Default)]
struct RegionResults<'a> {
    yields: &'a [ValueId],
    breaks: &'a [ValueId],
}

struct Read {
    values: Vec<bool>,
    regions: Vec<bool>,
    unread: Unread,
    /// Entry and external results remain live regardless of internal uses.
    returned: Vec<Vec<bool>>,
}

impl Read {
    /// Deleting a read or result can make more instructions dead. The set of
    /// reads only shrinks, so iteration terminates.
    fn of(source: &Program) -> Self {
        let every = source
            .functions()
            .iter()
            .map(|function| vec![true; source.signature(function.returns.classes()).len()])
            .collect();
        let mut read = Self::with(source, Unread::of(source, None), every);
        loop {
            let unread = Unread::of(source, Some(&read));
            let returned = read.called(source);
            if unread.read == read.unread.read && returned == read.returned {
                return read;
            }
            read = Self::with(source, unread, returned);
        }
    }

    fn with(source: &Program, unread: Unread, returned: Vec<Vec<bool>>) -> Self {
        let mut live = Self {
            values: vec![false; source.values_count()],
            regions: vec![false; source.regions.len()],
            unread,
            returned,
        };
        for (id, function) in source.functions().iter().enumerate() {
            if let Some(body) = function.body() {
                live.region(source, FunctionId::at(id), body, RegionResults::default());
            }
        }
        live
    }

    fn called(&self, source: &Program) -> Vec<Vec<bool>> {
        let mut returned: Vec<Vec<bool>> = source
            .functions()
            .iter()
            .enumerate()
            .map(|(id, function)| {
                let kept = id == 0 || function.body().is_none();
                vec![kept; self.returned[id].len()]
            })
            .collect();
        for (id, function) in source.functions.iter_enumerated() {
            if let Some(body) = function.body() {
                self.calls(source, id, body, &mut returned);
            }
        }
        returned
    }

    /// A tail call's callee returns what its caller does, so the two keep
    /// the same results.
    fn calls(
        &self,
        source: &Program,
        caller: FunctionId,
        region: RegionId,
        returned: &mut [Vec<bool>],
    ) {
        if let Some(Terminator {
            exit: Exit::TailCall(callee),
            ..
        }) = source.region(region).terminator
        {
            for at in 0..returned[callee.index()].len() {
                returned[callee.index()][at] |= self.returned[caller.index()][at];
                returned[caller.index()][at] |= self.returned[callee.index()][at];
            }
        }
        for (op, results) in source.walk(region) {
            if !self.is_needed(source, op, results) {
                continue;
            }
            match *op {
                Op::Call { function, .. } => {
                    let kept = &mut returned[function.index()];
                    for (at, value) in results.iter().enumerate() {
                        kept[at] |= self.values[value.index()];
                    }
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.calls(source, caller, then_region, returned);
                    self.calls(source, caller, else_region, returned);
                }
                Op::Loop { body, .. } => self.calls(source, caller, body, returned),
                _ => {}
            }
        }
    }

    fn is_needed(&self, source: &Program, op: &Op, results: &[ValueId]) -> bool {
        match *op {
            Op::Call { function, .. }
                if source.function(function).contract.effects == Effects::Inert =>
            {
                results.iter().any(|value| self.values[value.index()])
            }
            Op::Store { address, .. } => !self.unread.written_through(address),
            Op::Call { .. } | Op::Keep { .. } | Op::Claim { .. } | Op::Release { .. } => true,
            Op::Block { block, .. } if block.writes() => true,
            Op::If { then_region, .. } => self.regions[then_region.index()],
            Op::Loop { body, .. } => self.regions[body.index()],
            _ => results.iter().any(|value| self.values[value.index()]),
        }
    }

    /// Every use follows its definition, so a backward scan sees all uses of a
    /// definition first.
    fn region(
        &mut self,
        source: &Program,
        function: FunctionId,
        region: RegionId,
        region_results: RegionResults<'_>,
    ) {
        self.regions[region.index()] = true;
        if let Some(terminator) = source.region(region).terminator {
            self.leaves(source, function, terminator, region_results);
        }
        for (op, results) in source
            .walk(region)
            .map(|(op, results)| (*op, results))
            .rev()
        {
            if !self.needed(source, &op, results) {
                continue;
            }
            match op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.reads(&[condition]);
                    let arms = RegionResults {
                        yields: results,
                        breaks: region_results.breaks,
                    };
                    self.region(source, function, then_region, arms);
                    self.region(source, function, else_region, arms);
                }
                Op::Loop { initial, body } => {
                    self.reads(source.values(initial));
                    let loop_results = RegionResults {
                        yields: &[],
                        breaks: results,
                    };
                    self.region(source, function, body, loop_results);
                }
                _ => source.operands(&op).for_each(|value| self.reads(&[value])),
            }
        }
    }

    fn leaves(
        &mut self,
        source: &Program,
        function: FunctionId,
        terminator: Terminator,
        region_results: RegionResults<'_>,
    ) {
        let values = source.values(terminator.values);
        let kept: Vec<_> = match terminator.exit {
            Exit::Return => self.returned[function.index()].clone(),
            Exit::Yield => self.read_of(region_results.yields),
            Exit::Break => self.read_of(region_results.breaks),
            Exit::Continue | Exit::TailCall(_) => vec![true; values.len()],
        };
        for (&value, kept) in values.iter().zip(kept) {
            self.values[value.index()] |= kept;
        }
    }

    fn read_of(&self, values: &[ValueId]) -> Vec<bool> {
        values
            .iter()
            .map(|value| self.values[value.index()])
            .collect()
    }

    /// An effectful branch can require a container even when its result is
    /// unused.
    fn needed(&self, source: &Program, op: &Op, results: &[ValueId]) -> bool {
        let returned = || results.iter().any(|value| self.values[value.index()]);
        match *op {
            Op::Call { function, .. }
                if source.function(function).contract.effects == Effects::Inert =>
            {
                returned()
            }
            Op::Store { address, .. } => !self.unread.written_through(address),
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
                    || returns(source, body)
                    || !breaks(source, body)
            }
            _ => returned(),
        }
    }

    fn acts(&self, source: &Program, region: RegionId) -> bool {
        source.every(region).any(|op| match *op {
            Op::Store { address, .. } => !self.unread.written_through(address),
            Op::Call { .. } | Op::Keep { .. } | Op::Claim { .. } | Op::Release { .. } => true,
            Op::Block { block, .. } if block.writes() => true,
            _ => false,
        })
    }

    fn reads(&mut self, values: &[ValueId]) {
        for value in values {
            self.values[value.index()] = true;
        }
    }
}

/// Treat a global as read whenever its address escapes a direct store, since it
/// could be dereferenced later.
struct Unread {
    address_of: Vec<Option<DataId>>,
    read: Vec<bool>,
}

impl Unread {
    fn of(source: &Program, kept: Option<&Read>) -> Self {
        let mut unread = Self {
            address_of: vec![None; source.values_count()],
            read: Vec::new(),
        };
        let bodies = || source.functions().iter().filter_map(super::Function::body);
        for body in bodies() {
            for (op, results) in source.walk_within(body) {
                if let Op::AddressOf(data) = *op {
                    unread.address_of[results[0].index()] = Some(data);
                    if unread.read.len() <= data.index() {
                        unread.read.resize(data.index() + 1, false);
                    }
                }
            }
        }
        for body in bodies() {
            unread.uses(source, body, kept);
        }
        unread
    }

    fn uses(&mut self, source: &Program, region: RegionId, kept: Option<&Read>) {
        self.reads(source.outgoing(region));
        for (op, results) in source.walk(region) {
            if kept.is_some_and(|read| !read.is_needed(source, op, results)) {
                continue;
            }
            match *op {
                Op::Store { value, .. } => self.reads(&[value]),
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.reads(&[condition]);
                    self.uses(source, then_region, kept);
                    self.uses(source, else_region, kept);
                }
                Op::Loop { initial, body } => {
                    self.reads(source.values(initial));
                    self.uses(source, body, kept);
                }
                _ => source.operands(op).for_each(|value| self.reads(&[value])),
            }
        }
    }

    fn reads(&mut self, values: &[ValueId]) {
        for value in values {
            if let Some(data) = self.address_of[value.index()] {
                self.read[data.index()] = true;
            }
        }
    }

    fn written_through(&self, address: ValueId) -> bool {
        self.address_of[address.index()].is_some_and(|data| !self.read[data.index()])
    }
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
        // A loop's own `break` and `continue` stay within it.
        Op::Loop { body, .. } => returns(source, body),
        _ => false,
    })
}

fn stops_here(source: &Program, region: RegionId) -> bool {
    source.region(region).terminator.is_none()
}

fn breaks(source: &Program, region: RegionId) -> bool {
    let live = source.region(region);
    if live
        .terminator
        .is_some_and(|terminator| terminator.exit == Exit::Break)
    {
        return true;
    }
    source.walk(region).any(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => breaks(source, then_region) || breaks(source, else_region),
        _ => false,
    })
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
