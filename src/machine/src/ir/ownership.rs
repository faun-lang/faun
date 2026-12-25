//! Where managed values are used last, and which parameters a function owns.
//!
//! Legalization places reference-count operations from these facts. A claim
//! is released right after its value's last use in the region holding it,
//! and a use that takes a claim -- an exit, a cell field, a loop's initial
//! state, an owned parameter -- takes the value's own claim when that use
//! is its last. That is what lets a count of one mean that nothing else can
//! see a value, which is what updating one in place will ask.
//!
//! A parameter is owned when its function takes a claim to it somewhere:
//! the caller then hands over a claim, moving its own where the call is the
//! argument's last use. A parameter nothing consumes is borrowed, so reading
//! one costs its caller nothing, except where the function never returns.
//! Passing a parameter on to an owned one consumes it, so each function is
//! inferred after those it calls, and functions that call each other are
//! inferred together, to a fixed point. A call in a cycle of tail calls
//! consumes what it passes unless the caller's caller holds the claim:
//! nothing runs after the call to give up the caller's own, so the call can
//! become a jump.

use rustc_hash::FxHashMap as HashMap;

use super::natural::ReferenceCounts;
use super::tail::{Lent, Site};
use super::{Class, Function, FunctionId, Op, Program, RegionId, Returns, ValueId};

/// Whether a value's class carries a reference count.
pub(super) const fn managed(class: Class) -> bool {
    matches!(class, Class::Cell(_) | Class::Buffer(_) | Class::Natural)
}

/// Every value an instruction reads, including everything read inside the
/// regions it holds and what they leave with, once per reading.
pub(super) fn deep_uses(source: &Program, op: &Op, out: &mut Vec<ValueId>) {
    out.extend(source.operands(op));
    match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => {
            region_uses(source, then_region, out);
            region_uses(source, else_region, out);
        }
        Op::Loop { body, .. } => region_uses(source, body, out),
        _ => {}
    }
}

fn region_uses(source: &Program, region: RegionId, out: &mut Vec<ValueId>) {
    for (op, _) in source.walk(region) {
        deep_uses(source, op, out);
    }
    out.extend_from_slice(source.outgoing(region));
}

/// The buffer each address taken in a buffer points into, by the address.
/// Reading the address reads the buffer: a call given only the address,
/// such as one that writes a message and never returns, still needs it.
pub(super) struct Addresses(HashMap<ValueId, ValueId>);

impl Addresses {
    pub(super) fn of(source: &Program) -> Self {
        let mut buffers = HashMap::default();
        let stored = !source.stored_lists.is_empty();
        for body in source.functions().iter().filter_map(Function::body) {
            for (op, results) in source.walk_within(body) {
                let [result] = results else { continue };
                let holder = match *op {
                    Op::BufferAt { buffer, .. } => Some(buffer),
                    Op::BufferField { buffer, .. } | Op::CellField { cell: buffer, .. }
                        if stored && source.class(*result) == Class::Address =>
                    {
                        Some(buffer)
                    }
                    Op::Convert { value, .. } if stored => buffers.get(&value).copied(),
                    Op::Binary {
                        op: super::Binary::Add,
                        left,
                        right,
                    } if stored => buffers.get(&left).or_else(|| buffers.get(&right)).copied(),
                    _ => None,
                };
                if let Some(holder) = holder {
                    buffers.insert(*result, holder);
                }
            }
        }
        Self(buffers)
    }

    /// Whether `value` is an address taken in a buffer.
    pub(super) fn is_in_buffer(&self, value: ValueId) -> bool {
        self.0.contains_key(&value)
    }

    pub(super) fn holder(&self, value: ValueId) -> Option<ValueId> {
        self.0.get(&value).copied()
    }
}

/// Where each value is read in one region: by which instruction last, with
/// the region's exit counted as the position after its last instruction,
/// and what each instruction reads.
pub(super) struct Liveness {
    last: HashMap<ValueId, usize>,
    uses: Vec<Vec<ValueId>>,
}

impl Liveness {
    pub(super) fn of(source: &Program, region: RegionId, addresses: &Addresses) -> Self {
        let mut last = HashMap::default();
        let mut uses = Vec::new();
        for (at, (op, _)) in source.walk(region).enumerate() {
            let mut read = Vec::new();
            deep_uses(source, op, &mut read);
            for &value in &read {
                last.insert(value, at);
                if let Some(&buffer) = addresses.0.get(&value) {
                    last.insert(buffer, at);
                }
            }
            uses.push(read);
        }
        let exit = uses.len();
        for &value in source.outgoing(region) {
            last.insert(value, exit);
        }
        Self { last, uses }
    }

    /// Whether nothing at or after position `at` reads `value`; `None` asks
    /// about the region's entry, before its first instruction.
    pub(super) fn dead(&self, value: ValueId, at: Option<usize>) -> bool {
        match (self.last.get(&value), at) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(&last), Some(at)) => last <= at,
        }
    }

    /// The place of the last reading of `value`: the region's exit where it
    /// leaves with it, and none where nothing reads it.
    pub(super) fn last(&self, value: ValueId) -> Option<usize> {
        self.last.get(&value).copied()
    }

    /// The instruction reading `value` last and nowhere else in itself, where
    /// that is not the region's exit.
    pub(super) fn last_single_use(&self, value: ValueId) -> Option<usize> {
        let &last = self.last.get(&value)?;
        let reads = self.uses.get(last)?.iter().filter(|&&read| read == value);
        (reads.count() == 1).then_some(last)
    }

    /// Whether instruction `at` is the last use of `value` and reads it
    /// exactly `times` times, each a use that takes a claim: one of them may
    /// then take its own, and the rest new ones, leaving nothing else in
    /// that instruction reading a released value.
    pub(super) fn last_times(&self, value: ValueId, at: usize, times: usize) -> bool {
        self.last.get(&value) == Some(&at)
            && self.uses[at].iter().filter(|&&read| read == value).count() == times
    }
}

/// Which parameters each function owns. `owned[function][at]` is whether
/// `function` owns its parameter at `at`. An external function owns none.
#[derive(Clone)]
pub(super) struct OwnedParameters {
    by_function: Vec<Vec<bool>>,
    counts: ReferenceCounts,
}

impl std::ops::Index<FunctionId> for OwnedParameters {
    type Output = [bool];

    fn index(&self, function: FunctionId) -> &[bool] {
        &self.by_function[function.index()]
    }
}

impl std::ops::IndexMut<FunctionId> for OwnedParameters {
    fn index_mut(&mut self, function: FunctionId) -> &mut [bool] {
        &mut self.by_function[function.index()]
    }
}

impl OwnedParameters {
    /// Finds them for a target that counts references by `counts`.
    pub(super) fn of(source: &Program, counts: ReferenceCounts) -> Self {
        Self::with_maps(source, &super::reuse::maps(source), counts)
    }

    /// [`Self::of`], where `maps` is already known to be the functions that
    /// rewrite a list in place.
    pub(super) fn with_maps(
        source: &Program,
        maps: &super::reuse::Maps,
        counts: ReferenceCounts,
    ) -> Self {
        let mut inference = Inference {
            source,
            wanted: super::reuse::wanted(source),
            cycles: super::tail::cycles(source),
            owned: Self {
                by_function: initial_passing(source, maps),
                counts,
            },
            borrows: Borrows::none(source),
            lent: Lent::none(source),
        };
        let calls: Vec<_> = source
            .functions()
            .iter()
            .map(|function| callees(source, function))
            .collect();
        for round in barb::rounds(&calls) {
            let recursive = round.len() > 1 || calls[round[0].index()].contains(&round[0]);
            inference.round(&round, recursive);
        }
        inference.owned
    }

    /// Reads them from the parameters of `program`, where
    /// [`super::contract::decide_passing`] stored them.
    ///
    /// # Panics
    /// If they were not stored for a function.
    pub(super) fn stored(program: &Program, counts: ReferenceCounts) -> Self {
        let ids = program.functions.ids();
        Self {
            by_function: ids
                .map(|id| super::contract::owned_by(program, id))
                .collect(),
            counts,
        }
    }

    /// The `values` that `function` owns, where they are its parameters or
    /// the arguments of a call to it.
    pub(super) fn among<'a>(
        &'a self,
        function: FunctionId,
        values: &'a [ValueId],
    ) -> impl Iterator<Item = ValueId> + 'a {
        values
            .iter()
            .zip(&self[function])
            .filter(|&(_, &owned)| owned)
            .map(|(&value, _)| value)
    }

    /// Whether a loop over a chain of cells, such as a list, can read them
    /// without counting references.
    ///
    /// No cell is then freed until the loop ends, and the whole chain may be
    /// freed at once. Only a runtime that counts inline does that without a
    /// stack that grows with the chain.
    fn loops_over_uncounted(&self) -> bool {
        self.counts == ReferenceCounts::Inline
    }
}

/// The functions `function` calls, in tail position or not, as often as it
/// calls them.
fn callees(source: &Program, function: &Function) -> Vec<FunctionId> {
    let Some(body) = function.body() else {
        return Vec::new();
    };
    source
        .every(body)
        .filter_map(|op| match *op {
            Op::Call { function, .. } => Some(function),
            _ => None,
        })
        .chain(source.tail_calls_within(body))
        .collect()
}

/// Which parameters are owned, as far as the functions inferred so far show.
///
/// A parameter only ever becomes owned, and one owned makes no other
/// borrowed, so the order functions are inferred in changes the work and
/// never the result.
struct Inference<'a> {
    source: &'a Program,
    /// The values worth owning to build a cell in their block.
    wanted: Vec<bool>,
    /// The calls in cycles of tail calls, by caller.
    cycles: HashMap<FunctionId, Vec<Site>>,
    owned: OwnedParameters,
    borrows: Borrows,
    lent: Lent,
}

impl Inference<'_> {
    /// Infer functions that call each other, given all else they call. One
    /// that is not `recursive` reads nothing it changes, so once is enough.
    fn round(&mut self, round: &[FunctionId], recursive: bool) {
        loop {
            let mut changed = false;
            for &id in round {
                changed |= self.function(id);
            }
            if !(recursive && changed) {
                return;
            }
        }
    }

    /// Whether any parameter became owned: of this function, or of one it
    /// calls in a cycle of tail calls.
    fn function(&mut self, id: FunctionId) -> bool {
        let source = self.source;
        let Some(body) = source.function(id).body() else {
            return false;
        };
        self.borrows.visit(source, body, &self.owned);
        let mut changed = self.pass_claims_on(id, body);
        let mut consumed = Vec::new();
        let ownership = Ownership {
            owned: &self.owned,
            borrows: &self.borrows,
        };
        consumed_in(source, body, ownership, &mut consumed);
        let params = source.values(source.region(body).params);
        for (&param, owns) in params.iter().zip(&mut self.owned[id]) {
            if managed(source.class(param))
                && !*owns
                && (self.wanted[param.index()] || consumed.contains(&param))
            {
                *owns = true;
                changed = true;
            }
        }
        changed
    }

    /// Give each parameter that a call in a cycle of tail calls passes a
    /// value its caller holds a claim to, a claim of its own: the caller has
    /// nothing left to do after the call to give its claim up, so it passes
    /// it on. Whether any parameter became owned.
    fn pass_claims_on(&mut self, caller: FunctionId, body: RegionId) -> bool {
        let source = self.source;
        let Some(sites) = self.cycles.get(&caller) else {
            return false;
        };
        self.lent
            .infer(source, body, &self.owned[caller], &self.borrows);
        let mut changed = false;
        for site in sites {
            let args = source.values(site.args);
            for (&arg, owns) in args.iter().zip(&mut self.owned[site.function]) {
                if !*owns && managed(source.class(arg)) && !self.lent.is(arg) {
                    *owns = true;
                    changed = true;
                }
            }
        }
        changed
    }
}

fn initial_passing(source: &Program, maps: &super::reuse::Maps) -> Vec<Vec<bool>> {
    let mut owned: Vec<Vec<bool>> = source
        .functions()
        .iter()
        .map(|function| owned_at_first(source, function))
        .collect();
    for id in maps.keys() {
        owned[id.index()][0] = true;
    }
    owned
}

/// A function that never returns owns every managed parameter: its
/// caller's release after the call would never run.
fn owned_at_first(source: &Program, function: &Function) -> Vec<bool> {
    let never = function.body().is_some() && matches!(function.returns, Returns::Never);
    let params = source.signature(function.params);
    params
        .iter()
        .map(|&class| never && managed(class))
        .collect()
}

/// Values that need no claim of their own.
///
/// A borrowed value is one whose holder stays alive and unchanged wherever
/// the value can be read: a parameter the function borrows for its
/// activation, a parameter a loop borrows for all of its rounds, a managed
/// field read from either, and the result of a branch whose arms yield
/// such values or immortal ones. A use taking a claim to one takes a new
/// claim. An immortal value is laid out before the program runs, and so is
/// the result of a branch whose arms all yield one: its claims count
/// nothing.
pub(super) struct Unclaimed {
    borrowed: Vec<bool>,
    immortal: Vec<bool>,
    /// Arms yielding a borrowed result, with which of their values those are.
    yields: HashMap<RegionId, Vec<bool>>,
}

impl Unclaimed {
    /// `immortal` is the values laid out before the program runs.
    pub(super) fn of(
        source: &Program,
        owned: &OwnedParameters,
        borrows: &Borrows,
        immortal: Vec<bool>,
    ) -> Self {
        let mut unclaimed = Self {
            borrowed: vec![false; source.values_count()],
            immortal,
            yields: HashMap::default(),
        };
        for (id, function) in source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            for (&param, &owns) in source
                .values(source.region(body).params)
                .iter()
                .zip(&owned[id])
            {
                unclaimed.borrowed[param.index()] = held_by_address(source.class(param)) && !owns;
            }
            unclaimed.region(source, borrows, body);
        }
        unclaimed
    }

    pub(super) fn is_borrowed(&self, value: ValueId) -> bool {
        self.borrowed[value.index()]
    }

    pub(super) fn is_immortal(&self, value: ValueId) -> bool {
        self.immortal[value.index()]
    }

    /// Whether the value `region` yields at `place` is borrowed by the
    /// branch's result, so that yielding it takes no claim.
    pub(super) fn is_yielded(&self, region: RegionId, place: usize) -> bool {
        self.yields
            .get(&region)
            .is_some_and(|yields| yields.get(place) == Some(&true))
    }

    pub(super) fn into_borrowed(self) -> Vec<bool> {
        self.borrowed
    }

    fn region(&mut self, source: &Program, borrows: &Borrows, region: RegionId) {
        for (op, results) in source.walk(region) {
            match *op {
                Op::CellField { cell, .. } => {
                    // The owner's claim keeps the cell alive through the borrow.
                    // Reuse needs the last claim, so it cannot overwrite these fields.
                    self.borrowed[results[0].index()] =
                        managed(source.class(results[0])) && self.is_borrowed(cell);
                }
                Op::BufferField { buffer: holder, .. } => {
                    self.borrowed[results[0].index()] =
                        managed(source.class(results[0])) && self.borrowed[holder.index()];
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(source, borrows, then_region);
                    self.region(source, borrows, else_region);
                    self.branch(source, [then_region, else_region], results);
                }
                Op::Loop { body, .. } => {
                    let params = source.values(source.region(body).params);
                    for (&param, lent) in params.iter().zip(borrows.of_loop(body)) {
                        self.borrowed[param.index()] = lent && held_by_address(source.class(param));
                    }
                    self.region(source, borrows, body);
                }
                _ => {}
            }
        }
    }

    fn branch(&mut self, source: &Program, arms: [RegionId; 2], results: &[ValueId]) {
        let yielded = |arm: RegionId| {
            let terminator = source.region(arm).terminator?;
            (terminator.exit == super::Exit::Yield).then(|| source.values(terminator.values))
        };
        let yields: Vec<&[ValueId]> = arms.into_iter().filter_map(yielded).collect();
        if yields.is_empty() {
            return;
        }
        let mut lent = vec![false; results.len()];
        for (place, &result) in results.iter().enumerate() {
            if !managed(source.class(result)) {
                continue;
            }
            let immortal = |values: &&[ValueId]| self.immortal[values[place].index()];
            let unclaimed =
                |values: &&[ValueId]| immortal(values) || self.borrowed[values[place].index()];
            if yields.iter().all(immortal) {
                self.immortal[result.index()] = true;
            } else if yields.iter().all(unclaimed) {
                self.borrowed[result.index()] = true;
                lent[place] = true;
            }
        }
        if lent.contains(&true) {
            for arm in arms {
                self.yields.insert(arm, lent.clone());
            }
        }
    }
}

/// Whether a value of `class` is the address of a counted block, which a
/// natural only sometimes is.
pub(super) const fn held_by_address(class: Class) -> bool {
    matches!(class, Class::Cell(_) | Class::Buffer(_))
}

/// What an instruction building a sequence from `operands` takes a claim
/// to. A push takes its buffer and its fields, past the start and length,
/// and a replacement past its index too; and a prepend or a join both
/// buffers, either of which may become the result: a prepend onto nothing
/// of a buffer nothing else holds turns it round where it lies.
pub(super) fn sequence_taken(op: &Op, operands: &[ValueId], out: &mut Vec<ValueId>) {
    match op {
        Op::BufferPush { .. } | Op::BufferAppend { .. } => {
            out.push(operands[0]);
            out.extend_from_slice(&operands[3..]);
        }
        Op::BufferReplace { .. } => {
            out.push(operands[0]);
            out.extend_from_slice(&operands[4..]);
        }
        Op::BufferMove { .. } | Op::BufferReserve { .. } => out.push(operands[0]),
        Op::BufferPrepend { .. } | Op::BufferExtend { .. } => {
            out.extend([operands[0], operands[3]]);
        }
        _ => unreachable!("only a sequence's instructions build one from operands"),
    }
}

#[derive(Clone, Copy)]
pub(super) struct Ownership<'a> {
    pub(super) owned: &'a OwnedParameters,
    pub(super) borrows: &'a Borrows,
}

struct Reads<'a> {
    passed: &'a mut [bool],
    consumed: &'a mut Vec<ValueId>,
    /// Cells and buffers read from a loop parameter's fields, or from
    /// theirs, by the parameter's place.
    walked: HashMap<ValueId, usize>,
    crossed: Vec<Crossing>,
}

/// A value a loop's `continue` passes on in place `into` that is the
/// parameter in place `from`, or was read from its fields.
#[derive(Clone, Copy)]
struct Crossing {
    into: usize,
    from: usize,
    value: ValueId,
}

/// Which parameters a loop borrows, and from which of them each is lent
/// what it goes round with: its place, then the other's.
#[derive(Clone, Default)]
struct Loan {
    borrowed: Vec<bool>,
    crossed: Vec<(usize, usize)>,
}

/// The values some instruction in a region, or its exit, takes a claim to.
fn consumed_in(
    source: &Program,
    region: RegionId,
    ownership: Ownership<'_>,
    out: &mut Vec<ValueId>,
) {
    for (op, results) in source.walk(region) {
        taken_by(source, op, results, ownership, out);
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                consumed_in(source, then_region, ownership, out);
                consumed_in(source, else_region, ownership, out);
            }
            Op::Loop { body, .. } => consumed_in(source, body, ownership, out),
            _ => {}
        }
    }
    if let Some(terminator) = source.region(region).terminator {
        leaving_taken(source, terminator, ownership.owned, out);
    }
}

/// What an exit takes a claim to: everything it leaves with, but what a
/// tail call passes to a borrowed parameter, which the caller's caller
/// keeps alive.
pub(super) fn leaving_taken(
    source: &Program,
    terminator: super::Terminator,
    owned: &OwnedParameters,
    out: &mut Vec<ValueId>,
) {
    let leaving = source.values(terminator.values);
    match terminator.exit {
        super::Exit::TailCall(function) => out.extend(owned.among(function, leaving)),
        _ => out.extend_from_slice(leaving),
    }
}

/// The values one instruction takes a claim to itself, not counting what
/// the regions it holds take: a cell its fields, a sequence's instruction
/// what [`sequence_taken`] says, a conversion within one class its value,
/// a call what it hands an owned parameter, and a loop its initial state.
pub(super) fn taken_by(
    source: &Program,
    op: &Op,
    results: &[ValueId],
    ownership: Ownership<'_>,
    out: &mut Vec<ValueId>,
) {
    let Ownership { owned, borrows } = ownership;
    match *op {
        Op::Cell { fields, .. } => out.extend_from_slice(source.values(fields)),
        Op::BufferPush { operands, .. }
        | Op::BufferAppend { operands, .. }
        | Op::BufferReplace { operands, .. }
        | Op::BufferMove { operands, .. }
        | Op::BufferReserve { operands, .. }
        | Op::BufferPrepend { operands, .. }
        | Op::BufferExtend { operands, .. } => {
            sequence_taken(op, source.values(operands), out);
        }
        Op::Convert { value } if source.class(value) == source.class(results[0]) => {
            out.push(value);
        }
        Op::Call { function, args, .. } => {
            out.extend(owned.among(function, source.values(args)));
        }
        Op::Loop { initial, body } => out.extend(
            source
                .values(initial)
                .iter()
                .zip(borrows.of_loop(body))
                .filter(|&(_, borrowed)| !borrowed)
                .map(|(&value, _)| value),
        ),
        _ => {}
    }
}

/// Which parameters of a loop of body `body` it borrows rather than owns:
/// each a managed value every way round forwards as it came, or a cell or
/// buffer read from the fields of one the loop borrows, and nothing in the
/// loop takes, hands elsewhere or leaves with. The value it started from
/// lives past the loop, and everything reached from it lives as long, so
/// no claim of the loop's own is needed to keep it: none is taken on the
/// way in, none carried round, and none given up on the way out. A walk
/// down a tree borrows the tree as a read of one field does, and a walk
/// that goes on from an element of a list it borrows borrows that.
fn borrowed_loop(source: &Program, body: RegionId, ownership: Ownership<'_>) -> Loan {
    let params = source.values(source.region(body).params);
    let mut passed = vec![true; params.len()];
    let mut consumed = Vec::new();
    let mut reads = Reads {
        passed: &mut passed,
        consumed: &mut consumed,
        walked: HashMap::default(),
        crossed: Vec::new(),
    };
    let continuation = Continuation::Tracked;
    loop_reads(source, body, params, continuation, ownership, &mut reads);
    let crossed = reads.crossed;
    let mut borrowed: Vec<bool> = params
        .iter()
        .zip(passed)
        .map(|(&param, passed)| {
            passed && managed(source.class(param)) && !consumed.contains(&param)
        })
        .collect();
    settle_crossings(params, &crossed, &mut borrowed);
    let lent = |crossing: &&Crossing| borrowed[crossing.into];
    let crossed = crossed.iter().filter(lent);
    Loan {
        crossed: crossed
            .map(|crossing| (crossing.into, crossing.from))
            .collect(),
        borrowed,
    }
}

/// Stop borrowing each place that goes round with a value from a place
/// the loop does not borrow: nothing keeps that value past the loop. Such
/// a place owns what it is passed, so a parameter passed on to it is taken.
fn settle_crossings(params: &[ValueId], crossed: &[Crossing], borrowed: &mut [bool]) {
    loop {
        let mut changed = false;
        for &Crossing { into, from, value } in crossed {
            if borrowed[into] && !borrowed[from] {
                borrowed[into] = false;
                changed = true;
            }
            if !borrowed[into] && borrowed[from] && params[from] == value {
                borrowed[from] = false;
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
}

#[derive(Clone, Copy)]
enum Continuation {
    Tracked,
    Nested,
}

/// What `region` takes or leaves with, but for the loop's own parameters
/// forwarded in their own places. Nested loops have their own continuations.
fn loop_reads(
    source: &Program,
    region: RegionId,
    params: &[ValueId],
    continuation: Continuation,
    ownership: Ownership<'_>,
    reads: &mut Reads<'_>,
) {
    for (op, results) in source.walk(region) {
        taken_by(source, op, results, ownership, reads.consumed);
        match *op {
            Op::CellField { cell: holder, .. } | Op::BufferField { buffer: holder, .. }
                if ownership.owned.loops_over_uncounted()
                    && matches!(continuation, Continuation::Tracked)
                    && held_by_address(source.class(results[0])) =>
            {
                let place = params
                    .iter()
                    .position(|&param| param == holder)
                    .or_else(|| reads.walked.get(&holder).copied());
                if let Some(place) = place {
                    reads.walked.insert(results[0], place);
                }
            }
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                loop_reads(source, then_region, params, continuation, ownership, reads);
                loop_reads(source, else_region, params, continuation, ownership, reads);
            }
            Op::Loop { body, .. } => {
                loop_reads(source, body, params, Continuation::Nested, ownership, reads);
            }
            _ => {}
        }
    }
    if let Some(terminator) = source.region(region).terminator {
        leaving_reads(source, terminator, params, continuation, ownership, reads);
    }
}

/// What a region's exit leaves with: a parameter of the loop forwarded in
/// its own place by the loop's `continue`, which `passed` keeps, or else
/// something the loop gives away.
fn leaving_reads(
    source: &Program,
    terminator: super::Terminator,
    params: &[ValueId],
    continuation: Continuation,
    ownership: Ownership<'_>,
    reads: &mut Reads<'_>,
) {
    let leaving = source.values(terminator.values);
    if matches!(continuation, Continuation::Nested) || terminator.exit != super::Exit::Continue {
        leaving_taken(source, terminator, ownership.owned, reads.consumed);
        return;
    }
    for (at, &value) in leaving.iter().enumerate() {
        let from = params
            .iter()
            .position(|&param| param == value)
            .or_else(|| reads.walked.get(&value).copied());
        match from {
            Some(from) if from == at => {}
            Some(from) if ownership.owned.loops_over_uncounted() && at < params.len() => {
                reads.crossed.push(Crossing {
                    into: at,
                    from,
                    value,
                });
            }
            _ => {
                if let Some(passed) = reads.passed.get_mut(at) {
                    *passed = false;
                }
                reads.consumed.push(value);
            }
        }
    }
}

/// Which parameters each loop borrows, by its body, evaluated once for
/// the whole program: a loop's after every loop within it, which reading
/// it asks of.
pub(super) struct Borrows(Vec<Option<Loan>>);

impl Borrows {
    pub(super) fn of(source: &Program, owned: &OwnedParameters) -> Self {
        let mut borrows = Self::none(source);
        for function in source.functions() {
            if let Some(body) = function.body() {
                borrows.visit(source, body, owned);
            }
        }
        borrows
    }

    /// No loop of `source` inferred yet.
    fn none(source: &Program) -> Self {
        Self(vec![None; source.regions.len()])
    }

    /// Infer the loops within `region`.
    fn visit(&mut self, source: &Program, region: RegionId, owned: &OwnedParameters) {
        for (op, _) in source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.visit(source, then_region, owned);
                    self.visit(source, else_region, owned);
                }
                Op::Loop { body, .. } => {
                    self.visit(source, body, owned);
                    let borrowed = borrowed_loop(
                        source,
                        body,
                        Ownership {
                            owned,
                            borrows: self,
                        },
                    );
                    self.0[body.index()] = Some(borrowed);
                }
                _ => {}
            }
        }
    }

    /// Which parameters the loop of body `body` borrows, in order.
    pub(super) fn of_loop(&self, body: RegionId) -> impl Iterator<Item = bool> + '_ {
        let loan = self.0[body.index()].iter();
        loan.flat_map(|loan| loan.borrowed.iter().copied())
            .chain(std::iter::repeat(false))
    }

    /// The places of the loop of body `body` it borrows that go round with
    /// what another of them lends, each with that other place.
    pub(super) fn crossed(&self, body: RegionId) -> &[(usize, usize)] {
        self.0[body.index()]
            .as_ref()
            .map_or(&[], |loan| &loan.crossed)
    }
}
