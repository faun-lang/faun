//! Insert ownership operations for managed machine values.
//! Each owned value must be transferred or released on every reachable path.

use std::cell::{Cell, RefCell};

use rustc_hash::FxHashSet as HashSet;

use super::Builder;
use super::contract;
use super::data_layout::{packed, regions};
use super::inactive::Inactive;
use super::legalize::immortal;
use super::ownership::{self, Liveness, managed};
use super::region::{Candidates, Plan};
use super::rewrite::{Declarations, Rebuild, skeleton};
use super::{Binary, Class, Exit, FunctionId, Op, Program, RegionId, Terminator, ValueId};

mod lent;
use lent::Lent;

/// Insert claims, then remove those that need no runtime work.
/// `walks_borrow` says whether the target gives up a chain of cells in no
/// stack, which a loop walking down cells it borrows relies on.
pub(crate) fn insert(
    source: &Program,
    word_bits: u16,
    heap: super::natural::Heap,
    walks_borrow: bool,
    watch: super::Watch<'_>,
) -> Program {
    let mut source = source.clone();
    source.walks_borrow = walks_borrow;
    let source = &source;
    let placed = place(source, word_bits, heap);
    watch("place", &placed);
    let elided = elide(&placed, word_bits);
    watch("elide", &elided);
    elided
}

/// Make ownership transfers explicit before legalizing managed values.
#[must_use]
pub fn place(source: &Program, word_bits: u16, heap: super::natural::Heap) -> Program {
    let maps = super::reuse::maps(source);
    let owned = ownership::owned_with_maps(source, &maps);
    let packed = packed(source, word_bits, &maps);
    let source = &contract::decide_passing(source, &owned);
    let mut allowed: Option<HashSet<FunctionId>> = None;
    // A claim placed on a root turns its region off, which the plan only
    // sees afterwards: place again with what is left of it.
    loop {
        let candidates = Candidates {
            packed: &packed,
            owned: &owned,
            allowed: allowed.as_ref(),
        };
        let plan = regions(source, candidates, word_bits, heap);
        let tailed = super::tail::made_exits(source, &owned, &plan);
        let (placed, planned) = place_planned(&tailed, &owned, plan, &maps, word_bits);
        if planned.is_empty() {
            return placed;
        }
        let after = regions(&placed, candidates, word_bits, heap);
        if after.constructors == planned {
            return placed;
        }
        allowed = Some(planned.intersection(&after.constructors).copied().collect());
    }
}

/// `source` with its claims placed for `plan`, and the plan's constructors.
fn place_planned(
    source: &Program,
    owned: &[Vec<bool>],
    plan: Plan,
    maps: &super::reuse::Maps,
    word_bits: u16,
) -> (Program, HashSet<FunctionId>) {
    let owned = owned.to_vec();
    let borrows = ownership::Borrows::of(source, &owned);
    let numbers = numbers(source, word_bits);
    let immortal = immortal(source).into_iter().zip(numbers);
    let immortal = immortal.map(|(laid_out, number)| laid_out || number);
    let unclaimed = ownership::Unclaimed::of(source, &owned, &borrows, immortal.collect());
    let placing = Placing {
        inactive: Inactive::of(source, &unclaimed),
        unclaimed,
        addresses: ownership::Addresses::of(source),
        borrows,
        rebuild: Rebuild::new(source),
        moved: RefCell::default(),
        constructing: Cell::new(false),
        lends: Cell::new(false),
        plan,
        owned,
    };
    let mut output = skeleton(source, Declarations::of(source));
    super::rewrite::reserve_body_storage(source, &mut output);
    for (id, function) in source.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        placing
            .constructing
            .set(placing.plan.constructors.contains(&id) || placing.plan.readers.contains(&id));
        placing
            .lends
            .set(!placing.constructing.get() && !maps.contains_key(&id));
        let claim = placing.owned_parameters(id, body);
        output.define(id, |b, params| {
            placing.region(b, body, &mut Vec::new(), ScopeKind::Ordinary, params, claim);
        });
    }
    (output, placing.plan.constructors)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    Ordinary,
    /// Each iteration owns the claims on its carried parameters.
    Loop,
}

#[derive(Clone, Copy)]
enum JoinKind {
    Prepend,
    Extend,
}

impl JoinKind {
    const fn from_op(op: Op) -> Self {
        if matches!(op, Op::BufferPrepend { .. }) {
            Self::Prepend
        } else {
            Self::Extend
        }
    }
}

#[derive(Clone)]
struct Scope {
    region: RegionId,
    claim: Vec<ValueId>,
    kind: ScopeKind,
    /// Borrowed parameters carry no ownership between iterations.
    borrowed: Vec<(usize, ValueId)>,
    /// The values met in this region that something the function holds
    /// lends them.
    lent: Vec<Lent>,
}

const fn top(scopes: &mut [Scope]) -> &mut Scope {
    scopes.last_mut().expect("a region being walked")
}

#[derive(Clone, Copy)]
struct Site<'a> {
    live: &'a Liveness,
    index: usize,
}

impl<'a> Site<'a> {
    const fn new(live: &'a Liveness, index: usize) -> Self {
        Self { live, index }
    }
}

struct Branch {
    condition: ValueId,
    then_region: RegionId,
    else_region: RegionId,
}

struct Loop {
    initial: super::Range,
    body: RegionId,
}

struct Placing<'a> {
    rebuild: Rebuild<'a>,
    borrows: ownership::Borrows,
    plan: Plan,
    owned: Vec<Vec<bool>>,
    unclaimed: ownership::Unclaimed,
    /// Slots of a tagged union holding a filler where a branch knows its tag.
    inactive: Inactive,
    addresses: ownership::Addresses,
    /// Borrowed values claimed where read, for a use that moves the claim.
    moved: RefCell<HashSet<ValueId>>,
    constructing: Cell<bool>,
    /// Whether the function being placed lends what it holds: not one whose
    /// cells a region or a map in place accounts for by its own rules.
    lends: Cell<bool>,
}

impl Placing<'_> {
    const fn source(&self) -> &Program {
        self.rebuild.source()
    }

    fn owned_parameters(&self, id: FunctionId, body: RegionId) -> Vec<ValueId> {
        self.source()
            .values(self.source().region(body).params)
            .iter()
            .zip(ownership::taken(&self.owned, id))
            .filter(|&(&param, &owned)| owned && !self.region_cell(param))
            .map(|(&param, _)| param)
            .collect()
    }

    fn region_cell(&self, old: ValueId) -> bool {
        self.constructing.get() && self.source().class(old).is_cell()
    }

    fn is_borrowed(&self, old: ValueId) -> bool {
        self.unclaimed.is_borrowed(old) && !self.moved.borrow().contains(&old)
    }

    fn contains(&self, old: ValueId) -> bool {
        managed(self.source().class(old))
            && !self.is_borrowed(old)
            && !self.unclaimed.is_immortal(old)
            && !self.region_cell(old)
    }

    fn claim(&self, b: &mut Builder, old: ValueId) {
        if managed(self.source().class(old))
            && !self.region_cell(old)
            && !self.unclaimed.is_immortal(old)
        {
            b.claim(self.rebuild.value(old));
        }
    }

    fn release(&self, b: &mut Builder, old: ValueId) {
        b.release(self.rebuild.value(old));
    }

    /// Each arm has its own ownership state for values passed down.
    fn region(
        &self,
        b: &mut Builder,
        region: RegionId,
        scopes: &mut Vec<Scope>,
        kind: ScopeKind,
        params: &[ValueId],
        claim: Vec<ValueId>,
    ) {
        let source = self.source();
        let old = source.region(region);
        for (&was, &now) in source.values(old.params).iter().zip(params) {
            self.rebuild.stands_for(was, now);
        }
        let live = Liveness::of(source, region, &self.addresses);
        let borrowed = self.borrowed_in_place(region, kind);
        scopes.push(Scope {
            region,
            claim,
            kind,
            borrowed,
            lent: Vec::new(),
        });
        self.claim_outlasting(b, scopes, &live);
        self.claim_moved(region, &live);
        self.release_dead(b, scopes, &live, None);
        let len = source.ops(region).len();
        for (at, (op, results)) in source.walk(region).enumerate() {
            self.op(b, *op, results, scopes, Site::new(&live, at));
            for &result in results {
                let scope = top(scopes);
                if self.contains(result) && !scope.lends(result) {
                    scope.claim.push(result);
                }
            }
            // A terminal loop, branch, or call has no continuation.
            if old.terminator.is_some() || at + 1 < len {
                self.release_dead(b, scopes, &live, Some(at));
            }
        }
        if let Some(terminator) = old.terminator {
            self.exit(b, scopes, terminator);
        }
        scopes.pop();
    }

    /// The parameters a loop of body `region` borrows, each with its place.
    fn borrowed_in_place(&self, region: RegionId, kind: ScopeKind) -> Vec<(usize, ValueId)> {
        if kind == ScopeKind::Ordinary {
            return Vec::new();
        }
        let params = self.source().values(self.source().region(region).params);
        let borrowed = params.iter().zip(self.borrows.of_loop(region)).enumerate();
        borrowed
            .filter(|&(_, (_, borrowed))| borrowed)
            .map(|(at, (&param, _))| (at, param))
            .collect()
    }

    /// Note each borrowed value read in `region` whose last use there takes
    /// a claim to it: it is claimed where it is read, and that use moves
    /// the claim, so the claim sits beside the read and not between what
    /// is worked out after.
    fn claim_moved(&self, region: RegionId, live: &Liveness) {
        let source = self.source();
        let ownership = ownership::Ownership {
            owned: &self.owned,
            borrows: &self.borrows,
        };
        let ops = source.ops(region);
        let mut taken = Vec::new();
        for (op, results) in source.walk(region) {
            if !matches!(op, Op::BufferField { .. } | Op::CellField { .. })
                || !self.unclaimed.is_borrowed(results[0])
            {
                continue;
            }
            let Some(last) = live.last_single_use(results[0]) else {
                continue;
            };
            taken.clear();
            let read = source.walk(region).nth(last).expect("a use in the region");
            ownership::taken_by(source, &ops[last], read.1, ownership, &mut taken);
            if taken.contains(&results[0]) {
                self.moved.borrow_mut().insert(results[0]);
            }
        }
    }

    /// Release values with no more uses in the innermost scope.
    fn release_dead(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        live: &Liveness,
        at: Option<usize>,
    ) {
        let scope = top(scopes);
        let (dead, kept): (Vec<_>, Vec<_>) =
            scope.claim.iter().partition(|&&value| live.dead(value, at));
        scope.claim = kept;
        for &value in dead.iter().rev() {
            self.release(b, value);
        }
    }

    /// The last consuming use can transfer the existing claim.
    fn take(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        live: &Liveness,
        at: usize,
        old: ValueId,
    ) {
        self.take_times(b, scopes, live, at, 1, old);
    }

    /// Repeated operands require separate claims even at their last use.
    fn take_all(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        live: &Liveness,
        at: usize,
        olds: &[ValueId],
    ) {
        for (place, &old) in olds.iter().enumerate() {
            let times = olds.iter().filter(|&&other| other == old).count();
            if olds.iter().position(|&other| other == old) == Some(place) {
                self.take_times(b, scopes, live, at, times, old);
            } else {
                self.claim(b, old);
            }
        }
    }

    /// Two slices of the same buffer can share one claim.
    fn take_joined(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        live: &Liveness,
        at: usize,
        join: JoinKind,
        buffers: [ValueId; 2],
    ) {
        if matches!(join, JoinKind::Prepend) && buffers[0] == buffers[1] {
            self.take_times(b, scopes, live, at, 2, buffers[0]);
        } else {
            self.take_all(b, scopes, live, at, &buffers);
        }
    }

    fn take_times(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        live: &Liveness,
        at: usize,
        times: usize,
        old: ValueId,
    ) {
        let scope = top(scopes);
        if managed(self.source().class(old))
            && live.last_times(old, at, times)
            && let Some(claim) = scope.claim.iter().position(|&value| value == old)
        {
            scope.claim.remove(claim);
            return;
        }
        self.claim(b, old);
    }

    fn exit(&self, b: &mut Builder, scopes: &mut [Scope], terminator: Terminator) {
        let start = match terminator.exit {
            Exit::Return | Exit::TailCall(_) => 0,
            Exit::Yield => scopes.len() - 1,
            Exit::Break | Exit::Continue => scopes
                .iter()
                .rposition(|s| s.kind == ScopeKind::Loop)
                .expect("validated loop exit"),
        };
        let leaving = self.source().values(terminator.values);
        for (at, &old) in leaving.iter().enumerate() {
            if self.leaves_unclaimed(&scopes[start], terminator.exit, at, old) {
                debug_assert!(
                    !matches!(terminator.exit, Exit::TailCall(_))
                        || scopes.iter().all(|scope| !scope.claim.contains(&old)),
                    "a tail call passes a claimed value to a borrowed parameter"
                );
                continue;
            }
            // Transfer the existing claim to the first owning occurrence.
            // Further occurrences find it gone and acquire their own.
            let claim = scopes[start..].iter_mut().find_map(|scope| {
                let at = scope.claim.iter().position(|&value| value == old)?;
                Some((scope, at))
            });
            match claim {
                Some((scope, at)) => {
                    scope.claim.remove(at);
                }
                None => self.claim(b, old),
            }
        }
        for scope in scopes[start..].iter().rev() {
            for &value in scope.claim.iter().rev() {
                self.release(b, value);
            }
        }
        b.leave(terminator.exit, &self.rebuild.args(terminator.values));
    }

    /// Whether `old`, leaving a region of scope `left` in place `at`, goes
    /// where it is borrowed: back round a loop borrowing it in that place,
    /// or to a branch's result borrowing what its arms yield.
    fn leaves_unclaimed(&self, left: &Scope, exit: Exit, at: usize, old: ValueId) -> bool {
        match exit {
            // A loop borrowing a place is handed back its parameter there,
            // or a cell read from it, which the parameter's holder keeps.
            Exit::Continue => left
                .borrowed
                .iter()
                .any(|&(place, param)| place == at && (param == old || self.is_borrowed(old))),
            Exit::Yield => self.unclaimed.is_yielded(left.region, at),
            Exit::Return | Exit::Break => false,
            Exit::TailCall(function) => !ownership::taken(&self.owned, function)[at],
        }
    }

    fn op(
        &self,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
        scopes: &mut [Scope],
        site: Site<'_>,
    ) {
        let source = self.source();
        let fresh = match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => self.branch(
                b,
                Branch {
                    condition,
                    then_region,
                    else_region,
                },
                results,
                scopes,
                site,
            ),
            Op::Loop { initial, body } => {
                self.looped(b, Loop { initial, body }, results, scopes, site)
            }
            _ => {
                self.takes(b, op, results, scopes, site);
                self.rebuild.plain(b, op, results);
                // A managed field read can outlive its source object.
                // A borrowed read needs a claim only when a use takes ownership.
                if let Op::BufferField { buffer: holder, .. } | Op::CellField { cell: holder, .. } =
                    op
                    && managed(source.class(results[0]))
                    && !self.is_borrowed(results[0])
                    && !self.region_cell(results[0])
                {
                    self.claim_read(b, scopes, site.live, holder, results[0]);
                }
                return;
            }
        };
        self.rebuild.stand(results, &fresh);
    }

    fn takes(
        &self,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
        scopes: &mut [Scope],
        Site { live, index: at }: Site<'_>,
    ) {
        let source = self.source();
        let taken: Vec<ValueId> = match op {
            Op::Cell { fields, .. } => {
                let site = Site::new(live, at);
                self.take_fields(b, scopes, site, results[0], source.values(fields));
                return;
            }
            Op::BufferPush { operands, .. }
            | Op::BufferAppend { operands, .. }
            | Op::BufferReplace { operands, .. }
            | Op::BufferMove { operands, .. }
            | Op::BufferReserve { operands, .. } => {
                let mut taken = Vec::new();
                ownership::sequence_taken(&op, source.values(operands), &mut taken);
                taken
            }
            Op::BufferPrepend { operands, .. } | Op::BufferExtend { operands, .. } => {
                let operands = source.values(operands);
                let join = JoinKind::from_op(op);
                self.take_joined(b, scopes, live, at, join, [operands[0], operands[3]]);
                return;
            }
            Op::Convert { value }
                if matches!(
                    (source.class(value), source.class(results[0])),
                    (Class::Natural, Class::Natural) | (Class::Cell(_), Class::Cell(_))
                ) =>
            {
                vec![value]
            }
            Op::Call { function, args, .. } => self.owned_arguments(function, source.values(args)),
            _ => Vec::new(),
        };
        for old in taken {
            self.take(b, scopes, live, at, old);
        }
    }

    /// The `args` of a call to `function` that it owns.
    fn owned_arguments(&self, function: FunctionId, args: &[ValueId]) -> Vec<ValueId> {
        let owned = ownership::taken(&self.owned, function);
        let owned = args.iter().zip(owned).filter(|&(_, &owns)| owns);
        owned.map(|(&old, _)| old).collect()
    }

    /// Each arm takes ownership of values whose last use is the branch.
    fn branch(
        &self,
        b: &mut Builder,
        Branch {
            condition,
            then_region,
            else_region,
        }: Branch,
        results: &[ValueId],
        scopes: &mut [Scope],
        Site { live, index: at }: Site<'_>,
    ) -> Vec<ValueId> {
        let scope = top(scopes);
        let (passed, kept): (Vec<_>, Vec<_>) = scope
            .claim
            .iter()
            .partition(|&&value| live.dead(value, Some(at)));
        scope.claim = kept;
        let arms: &[Scope] = scopes;
        let arm = |b: &mut Builder, region, then| {
            let mut scopes = arms.to_vec();
            let claim = self.unused_dropped(&passed, condition, region, then);
            self.region(b, region, &mut scopes, ScopeKind::Ordinary, &[], claim);
        };
        b.if_(
            self.rebuild.value(condition),
            &self.rebuild.classes(results),
            |b| arm(b, then_region, true),
            |b| arm(b, else_region, false),
        )
    }

    /// The claims an arm is handed, but for slots of a tagged union the arm
    /// leaves alone that hold a filler there, so that releasing them would
    /// count nothing: what the other constructors would have put there.
    fn unused_dropped(
        &self,
        passed: &[ValueId],
        condition: ValueId,
        region: RegionId,
        then: bool,
    ) -> Vec<ValueId> {
        let source = self.source();
        let unused = |value: ValueId| {
            self.inactive
                .unused(source, &self.unclaimed, condition, then, value)
        };
        if !passed.iter().any(|&value| unused(value)) {
            return passed.to_vec();
        }
        let live = Liveness::of(source, region, &self.addresses);
        passed
            .iter()
            .copied()
            .filter(|&value| !(live.dead(value, None) && unused(value)))
            .collect()
    }

    fn looped(
        &self,
        b: &mut Builder,
        Loop { initial, body }: Loop,
        results: &[ValueId],
        scopes: &mut [Scope],
        Site { live, index: at }: Site<'_>,
    ) -> Vec<ValueId> {
        let source = self.source();
        let params = source.values(source.region(body).params);
        let borrowed: Vec<bool> = self.borrows.of_loop(body).take(params.len()).collect();
        let carried: Vec<_> = params
            .iter()
            .zip(&borrowed)
            .filter(|&(&param, &borrowed)| {
                managed(source.class(param)) && !borrowed && !self.region_cell(param)
            })
            .map(|(&param, _)| param)
            .collect();
        let mut start = Vec::new();
        for ((&old, &param), &borrowed) in source.values(initial).iter().zip(params).zip(&borrowed)
        {
            if !borrowed {
                self.take(b, scopes, live, at, old);
            }
            let value = self.rebuild.value(old);
            let class = source.class(param);
            start.push(if b.class(value) == class {
                value
            } else {
                b.convert(class, value)
            });
        }
        let outer: &[Scope] = scopes;
        b.loop_(&start, &self.rebuild.classes(results), |b, now| {
            let mut scopes = outer.to_vec();
            self.region(b, body, &mut scopes, ScopeKind::Loop, now, carried.clone());
        })
    }
}

/// Which naturals are always numbers held in a word or laid out before the
/// program runs, so that a claim to one counts nothing.
fn numbers(source: &Program, word_bits: u16) -> Vec<bool> {
    let bits = natural_bits(source);
    let mut laid_out = vec![false; source.values_count()];
    for (id, _) in source.regions.iter_enumerated() {
        for (op, results) in source.walk(id) {
            if matches!(op, Op::NaturalConstant(_)) {
                for &value in results {
                    laid_out[value.index()] = true;
                }
            }
        }
    }
    let inert = |value: ValueId| {
        bits[value.index()].is_some_and(|bits| bits < u32::from(word_bits))
            || laid_out[value.index()]
    };
    (0..source.values_count())
        .map(ValueId::at)
        .map(|value| source.class(value) == Class::Natural && inert(value))
        .collect()
}

/// Operations on immediate naturals do not need ownership changes.
#[must_use]
pub fn elide(source: &Program, word_bits: u16) -> Program {
    let mut pass = Elide {
        drop: numbers(source, word_bits),
    };
    super::rewrite::rebuild(source, &mut pass)
}

struct Elide {
    drop: Vec<bool>,
}

impl super::rewrite::Pass for Elide {
    fn op(&mut self, _: &Rebuild<'_>, _: &mut Builder, op: Op, _: &[ValueId]) -> bool {
        match op {
            Op::Claim { value } | Op::Release { value } => self.drop[value.index()],
            _ => false,
        }
    }
}

fn binary_bits(op: Binary, l: Option<u32>, r: Option<u32>) -> Option<u32> {
    match op {
        Binary::Add => l.zip(r).map(|(l, r)| l.max(r) + 1),
        Binary::Mul => l.zip(r).map(|(l, r)| l + r),
        Binary::MulHigh => l.zip(r).map(|(l, r)| (l + r).min(64)),
        Binary::Sub | Binary::Monus | Binary::Div | Binary::ShiftDown => l,
        Binary::Mod => l.zip(r).map(|(l, r)| l.min(r)).or(l),
        Binary::And => match (l, r) {
            (Some(l), Some(r)) => Some(l.min(r)),
            (l, r) => l.or(r),
        },
        Binary::Or | Binary::Xor => l.zip(r).map(|(l, r)| l.max(r)),
        Binary::ShiftUp => None,
    }
}

/// Use zero when the width is unknown.
fn yielded_bits(
    source: &Program,
    region: RegionId,
    bits: &[Option<u32>],
    at: usize,
) -> Option<u32> {
    let terminator = source.region(region).terminator?;
    if terminator.exit != Exit::Yield {
        return Some(0);
    }
    let value = source.values(terminator.values)[at];
    match source.class(value) {
        Class::Natural => bits[value.index()],
        class => class.width().map(u32::from),
    }
}

/// The inferred widths identify values that always fit as immediates.
fn natural_bits(source: &Program) -> Vec<Option<u32>> {
    let nonzero = nonzero(source);
    let mut bits: Vec<Option<u32>> = vec![None; source.values_count()];
    for function in source.functions() {
        if let Some(body) = function.body() {
            region_bits(source, body, &nonzero, &mut bits);
        }
    }
    bits
}

fn value_bits(source: &Program, bits: &[Option<u32>], value: ValueId) -> Option<u32> {
    match source.class(value) {
        Class::Natural => bits[value.index()],
        class => class.width().map(u32::from),
    }
}

/// The values no run makes zero: a constant above zero, one whose class
/// starts above zero, and one converted from either.
fn nonzero(source: &Program) -> Vec<bool> {
    let above_zero =
        |value: ValueId| matches!(source.class(value), Class::Bounded(bounds) if bounds.low > 0);
    let mut nonzero: Vec<bool> = (0..source.values_count())
        .map(|at| above_zero(ValueId::at(at)))
        .collect();
    let bodies = source.functions().iter().filter_map(super::Function::body);
    for (op, results) in bodies.flat_map(|body| source.walk_within(body)) {
        let made = match *op {
            Op::Constant { value } => value > 0,
            Op::Convert { value } => nonzero[value.index()],
            _ => false,
        };
        for &result in results {
            nonzero[result.index()] |= made;
        }
    }
    nonzero
}

fn region_bits(source: &Program, region: RegionId, nonzero: &[bool], bits: &mut Vec<Option<u32>>) {
    for (op, results) in source.walk(region) {
        let width = match *op {
            Op::Constant { value } => Some(value.bit_width()),
            Op::Convert { value } => value_bits(source, bits, value),
            Op::Count { count, .. } => Some(count.bits.bit_width()),
            Op::Truncate { .. } => Some(63),
            Op::Binary { op, left, right } => {
                // A remainder by zero is the dividend, however narrow the divisor.
                let divisor = if op == Binary::Mod && !nonzero[right.index()] {
                    None
                } else {
                    value_bits(source, bits, right)
                };
                binary_bits(op, value_bits(source, bits, left), divisor)
            }
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                region_bits(source, then_region, nonzero, bits);
                region_bits(source, else_region, nonzero, bits);
                for (at, &result) in results.iter().enumerate() {
                    bits[result.index()] = yielded_bits(source, then_region, bits, at)
                        .zip(yielded_bits(source, else_region, bits, at))
                        .map(|(a, b)| a.max(b));
                }
                continue;
            }
            Op::Loop { body, .. } => {
                region_bits(source, body, nonzero, bits);
                None
            }
            _ => None,
        };
        if let [result] = results {
            bits[result.index()] = width;
        }
    }
}
