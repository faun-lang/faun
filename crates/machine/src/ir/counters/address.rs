//! Carry addresses in place of counters used only to reach memory.
//! For several rows sharing an index, carry the index and hoist their bases.

use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

use super::Reading;
use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::steady::started;
use crate::ir::{
    Binary, Builder, Class, Direction, Exit, Offset, Op, Program, Range, RegionId, Relation,
    Terminator, ValueId,
};

/// `indexed` says whether a load reaches a base plus a scaled index in one
/// instruction, so that a single base needs no address carried.
pub(super) fn carry(source: &Program, indexed: bool) -> Option<Program> {
    plan(source, indexed).map(|mut pass| rewrite::rebuild(source, &mut pass))
}

pub(in crate::ir) fn plan(source: &Program, indexed: bool) -> Option<impl Pass> {
    let mut candidates = source
        .ops
        .iter()
        .filter_map(|op| candidate(source, *op))
        .peekable();
    candidates.peek()?;
    let definitions = source.definitions();
    let uses = source.use_counts();
    let mut cursors = Map::default();
    for (initial, body) in candidates {
        let reading = Reading {
            source,
            definitions: &definitions,
            uses: &uses,
            body,
            initial: source.values(initial),
            rounds: source.exits(body, Exit::Continue),
        };
        let found = LoopRead::of(&reading, indexed).cursors();
        if !found.is_empty() {
            cursors.insert(body, found);
        }
    }
    (!cursors.is_empty()).then_some(Carry {
        cursors,
        open: Vec::new(),
    })
}

fn candidate(source: &Program, op: Op) -> Option<(Range, RegionId)> {
    let Op::Loop { initial, body } = op else {
        return None;
    };
    let params = source.values(source.region(body).params);
    let counted = || {
        source.walk(body).any(|(op, _)| {
            matches!(op, Op::Compare { relation: Relation::Equal, left, right }
                if params.contains(left) || params.contains(right))
        })
    };
    (!params.is_empty()
        && params.len() <= 4
        && (counted() || (params.len() == 1 && repeated(source, body))))
    .then_some((initial, body))
}

// A bottom-tested loop compares the next index. Only pay to set up
// several bases when the loop actually reads them before branching.
fn repeated(source: &Program, body: RegionId) -> bool {
    source
        .ops(body)
        .iter()
        .take_while(|op| !matches!(op, Op::If { .. }))
        .filter(|op| matches!(op, Op::Load { .. }))
        .nth(1)
        .is_some()
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Base {
    terms: Vec<(ValueId, u64)>,
    stride: u64,
}

impl Base {
    fn add(&mut self, value: ValueId, times: u64) {
        match self.terms.binary_search_by_key(&value, |&(value, _)| value) {
            Ok(at) => self.terms[at].1 = self.terms[at].1.wrapping_add(times),
            Err(at) => self.terms.insert(at, (value, times)),
        }
    }

    fn invariant(&self, b: &mut Builder, entry: impl Fn(ValueId) -> ValueId) -> ValueId {
        let mut address = b.constant(Class::Word, 0);
        for &(value, times) in &self.terms {
            let value = scale(b, entry(value), times);
            address = if b.known_number(address) == Some(0) {
                value
            } else {
                b.binary_at(Class::Word, Binary::Add, address, value)
            };
        }
        address
    }

    fn address(&self, b: &mut Builder, base: ValueId, index: ValueId) -> ValueId {
        let offset = scale(b, index, self.stride);
        if b.known_number(offset) == Some(0) {
            base
        } else {
            b.binary(Binary::Add, base, offset)
        }
    }
}

#[derive(Default)]
struct Affine {
    base: Base,
    offset: u64,
}

/// A memory operand before applying the cursor.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Access {
    address: ValueId,
    offset: Offset,
}

#[derive(Default)]
struct Slots {
    loads: Map<Access, Slot>,
    stores: Map<Access, Slot>,
}

struct Slot {
    displacement: i32,
    address_offset: u64,
}

impl Slots {
    fn len(&self) -> usize {
        self.loads.len() + self.stores.len()
    }

    fn shares_slot(&self) -> bool {
        self.stores.values().any(|stored| {
            self.loads
                .values()
                .any(|loaded| loaded.displacement == stored.displacement)
        })
    }

    fn addresses(&self, b: &mut Builder, cursor: ValueId) -> Map<u64, ValueId> {
        // An address addition wraps; a memory displacement may trap on overflow.
        let mut offsets: Vec<_> = self
            .loads
            .values()
            .chain(self.stores.values())
            .map(|slot| slot.address_offset)
            .collect();
        offsets.sort_unstable();
        offsets.dedup();
        offsets
            .into_iter()
            .map(|offset| {
                let address = if offset == 0 {
                    cursor
                } else {
                    let bytes = word_constant(b, offset);
                    b.binary(Binary::Add, cursor, bytes)
                };
                (offset, b.convert(Class::Address, address))
            })
            .collect()
    }
}

struct Cursor {
    at: usize,
    base: Base,
    slots: Slots,
    dead: Set<ValueId>,
    step: Step,
}

enum Step {
    Counted(End),
    By(ValueId),
    Indexed,
    /// A step of a constant, which may be written inside the loop.
    Fixed(u64),
}

struct End {
    test: ValueId,
    limit: ValueId,
}

struct LoopRead<'a> {
    reading: &'a Reading<'a>,
    local: Set<ValueId>,
    loads: Vec<Access>,
    stores: Vec<Access>,
    tests: Vec<(ValueId, ValueId, ValueId)>,
    invariant: Set<ValueId>,
    has_call: bool,
    indexed: bool,
}

impl<'a> LoopRead<'a> {
    fn of(reading: &'a Reading<'a>, indexed: bool) -> Self {
        let source = reading.source;
        let mut found = Self {
            reading,
            local: source
                .values(source.region(reading.body).params)
                .iter()
                .copied()
                .collect(),
            loads: Vec::new(),
            stores: Vec::new(),
            tests: Vec::new(),
            invariant: Self::invariant(reading),
            has_call: false,
            indexed,
        };
        let mut regions = vec![reading.body];
        while let Some(region) = regions.pop() {
            for (op, results) in source.walk(region) {
                found.note(*op, results, region == reading.body, &mut regions);
            }
        }
        found
    }

    fn note(&mut self, op: Op, results: &[ValueId], header: bool, regions: &mut Vec<RegionId>) {
        self.local.extend(results);
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => regions.extend([then_region, else_region]),
            Op::Load {
                address, offset, ..
            } => self.loads.push(Access { address, offset }),
            Op::Store {
                address, offset, ..
            } => self.stores.push(Access { address, offset }),
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } if header => {
                self.tests.push((results[0], left, right));
            }
            Op::Call { .. } | Op::Loop { .. } => self.has_call = true,
            _ => {}
        }
    }

    fn invariant(reading: &Reading<'_>) -> Set<ValueId> {
        reading
            .source
            .values(reading.source.region(reading.body).params)
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(at, param)| {
                reading
                    .rounds
                    .iter()
                    .all(|round| round[at] == param)
                    .then_some(param)
            })
            .collect()
    }

    fn cursors(&self) -> Vec<Cursor> {
        if self.has_call || self.loads.is_empty() {
            return Vec::new();
        }
        let p = self.reading.source;
        let params = p.values(p.region(self.reading.body).params);
        let mut cursors = Vec::new();
        for (at, &index) in params.iter().enumerate() {
            let mut groups = Map::default();
            self.group(index, &mut groups);
            if params.len() == 1
                && repeated(p, self.reading.body)
                && groups
                    .keys()
                    .filter(|base| base.terms.len() > 1)
                    .nth(1)
                    .is_some()
                && self.reading.stepped(at, Binary::Add) == Some(1)
            {
                return self.indexed(groups);
            }
            if let Some((base, slots)) = self.shared_slots(groups)
                && let Some((dead, step)) = self.replaced(at, index, &base, &slots)
            {
                cursors.push(Cursor {
                    at,
                    base,
                    slots,
                    dead,
                    step,
                });
            }
        }
        cursors
    }

    // A second index need not control the loop. Its step can be zero or
    // variable because no exit test compares the resulting addresses.
    fn stride(&self, at: usize, index: ValueId) -> Option<Step> {
        let [round] = self.reading.rounds.as_slice() else {
            return None;
        };
        let next = self.through_fit(round[at]);
        let Op::Binary {
            op: Binary::Add,
            left,
            right,
        } = self.reading.definitions.op(next)?
        else {
            return None;
        };
        let by = if left == index {
            right
        } else if right == index {
            left
        } else {
            return None;
        };
        let p = self.reading.source;
        let fits = |v| p.class(v).fits(Class::Word, p.word());
        if !(fits(index) && fits(next) && fits(by)) {
            return None;
        }
        if let Some(number) = self.reading.source.constant_value(by) {
            return Some(Step::Fixed(number));
        }
        (!self.local.contains(&by)).then_some(Step::By(by))
    }

    fn shared_slots(&self, groups: Map<Base, Slots>) -> Option<(Base, Slots)> {
        // A single base plus a power-of-two scale may already fit a load.
        groups
            .into_iter()
            .filter(|(base, slots)| {
                !base.terms.is_empty()
                    && (slots.shares_slot()
                        || self.stores.is_empty()
                            && (!self.indexed
                                || base.terms.len() > 1
                                || !base.stride.is_power_of_two()
                                || base.stride > 8))
            })
            .max_by(|(base, slots), (other, more)| {
                (slots.len(), base.stride, &base.terms).cmp(&(
                    more.len(),
                    other.stride,
                    &other.terms,
                ))
            })
    }

    fn group(&self, index: ValueId, slots: &mut Map<Base, Slots>) {
        let mut record = |access: Access, store| {
            let mut affine = Affine::default();
            let word = self.reading.source.word().bits();
            if !self.affine(access.address, index, 1, &mut affine, 8)
                || affine.base.stride == 0
                || affine.base.stride > u64::from(i32::MAX.cast_unsigned())
            {
                return;
            }
            let offset = match access.offset {
                Offset::Bytes(bytes) => i64::from(bytes),
                Offset::Words(words) => i64::from(words) * i64::from(word / 8),
            };
            let Ok(offset) = i32::try_from(affine.offset.cast_signed().wrapping_add(offset)) else {
                return;
            };
            let group = slots.entry(affine.base).or_default();
            let matched = if store {
                &mut group.stores
            } else {
                &mut group.loads
            };
            matched.insert(
                access,
                Slot {
                    displacement: offset,
                    address_offset: affine.offset,
                },
            );
        };
        for &load in &self.loads {
            record(load, false);
        }
        for &store in &self.stores {
            record(store, true);
        }
    }

    fn affine(
        &self,
        value: ValueId,
        index: ValueId,
        times: u64,
        out: &mut Affine,
        depth: u8,
    ) -> bool {
        if value == index {
            out.base.stride = out.base.stride.wrapping_add(times);
            return true;
        }
        if let Some(number) = self.reading.source.constant_value(value) {
            out.offset = out.offset.wrapping_add(number.wrapping_mul(times));
            return true;
        }
        let class = self.reading.source.class(value);
        if !self.local.contains(&value) || self.invariant.contains(&value) {
            if !matches!(class, Class::Address)
                && !class.fits(Class::Word, self.reading.source.word())
            {
                return false;
            }
            out.base.add(value, times);
            return true;
        }
        if depth == 0
            || !(class == Class::Address || class.fits(Class::Word, self.reading.source.word()))
        {
            return false;
        }
        self.operation(value, index, times, out, depth - 1)
    }

    fn operation(
        &self,
        value: ValueId,
        index: ValueId,
        times: u64,
        out: &mut Affine,
        depth: u8,
    ) -> bool {
        let Some(op) = self.reading.definitions.op(value) else {
            return false;
        };
        let mut add = |value, times| self.affine(value, index, times, out, depth);
        match op {
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } => add(left, times) && add(right, times),
            Op::Binary {
                op: Binary::Sub,
                left,
                right,
            } => add(left, times) && add(right, times.wrapping_neg()),
            Op::Binary {
                op: Binary::Mul,
                left,
                right,
            } => [left, right]
                .into_iter()
                .zip([right, left])
                .find_map(|(value, factor)| {
                    self.reading
                        .source
                        .constant_value(factor)
                        .map(|factor| (value, factor))
                })
                .is_some_and(|(value, factor)| add(value, times.wrapping_mul(factor))),
            Op::Shift {
                direction: Direction::Up,
                value,
                by,
            } => 1u64
                .checked_shl(u32::from(by))
                .is_some_and(|factor| add(value, times.wrapping_mul(factor))),
            Op::Convert { value: original } if self.keeps(original, value) => add(original, times),
            _ => false,
        }
    }

    fn keeps(&self, from: ValueId, to: ValueId) -> bool {
        let p = self.reading.source;
        let bits = |value| match p.class(value) {
            Class::Address | Class::Word => Some(p.word().bits()),
            class => class.width(),
        };
        bits(from)
            .zip(bits(to))
            .is_some_and(|(from, to)| from <= to)
    }

    // Several bases share one index. Move their invariant terms outside
    // the loop and keep the index for all of them, including its exit test.
    fn indexed(&self, mut groups: Map<Base, Slots>) -> Vec<Cursor> {
        groups.retain(|base, _| base.terms.len() > 1);
        let mut cursors: Vec<_> = groups
            .into_iter()
            .map(|(base, slots)| Cursor {
                at: 0,
                dead: self.obsolete(&slots).1,
                base,
                slots,
                step: Step::Indexed,
            })
            .collect();
        cursors.sort_by(|a, b| (&a.base.terms, a.base.stride).cmp(&(&b.base.terms, b.base.stride)));
        cursors
    }

    fn obsolete(&self, slots: &Slots) -> (Map<ValueId, usize>, Set<ValueId>) {
        let mut reads = Map::<ValueId, usize>::default();
        let mut dead = Set::default();
        for (accesses, group) in [(&self.loads, &slots.loads), (&self.stores, &slots.stores)] {
            for access in accesses {
                if group.contains_key(access) {
                    self.forget(access.address, &mut reads, &mut dead);
                }
            }
        }
        (reads, dead)
    }

    fn replaced(
        &self,
        at: usize,
        index: ValueId,
        base: &Base,
        slots: &Slots,
    ) -> Option<(Set<ValueId>, Step)> {
        let (reads, mut dead) = self.obsolete(slots);
        if self
            .reading
            .rounds
            .iter()
            .any(|round| self.reading.uses[round[at].index()] != 1)
        {
            return None;
        }
        let used = reads.get(&index).copied().unwrap_or(0) + self.reading.rounds.len();
        let step = match self.reading.uses[index.index()].checked_sub(used)? {
            0 => self.stride(at, index)?,
            1 if self.reading.stepped(at, Binary::Add) == Some(1) => {
                Step::Counted(self.end(index, base, slots)?)
            }
            _ => return None,
        };
        for round in &self.reading.rounds {
            dead.extend([round[at], self.through_fit(round[at])]);
        }
        Some((dead, step))
    }

    /// What `value` passes on: the step it converts, where it is a
    /// conversion that takes nothing off, as a counter narrowed by its
    /// bounds is passed on, and the only reader of that step.
    fn through_fit(&self, value: ValueId) -> ValueId {
        match self.reading.definitions.op(value) {
            Some(Op::Convert { value: step })
                if self.reading.source.fitted.contains(&value)
                    && self.reading.uses[step.index()] == 1 =>
            {
                step
            }
            _ => value,
        }
    }

    /// Whether each round that goes on has read or written one of `slots`.
    fn reads_each_round(&self, slots: &Slots) -> bool {
        let source = self.reading.source;
        let accesses = |op: &Op| match *op {
            Op::Load {
                address, offset, ..
            } => slots.loads.contains_key(&Access { address, offset }),
            Op::Store {
                address, offset, ..
            } => slots.stores.contains_key(&Access { address, offset }),
            _ => false,
        };
        let mut open = vec![self.reading.body];
        while let Some(region) = open.pop() {
            let mut read = false;
            for (op, _) in source.walk(region) {
                // Every arm after one has read it.
                read = accesses(op);
                if read {
                    break;
                }
                if let Op::If {
                    then_region,
                    else_region,
                    ..
                } = *op
                {
                    open.extend([then_region, else_region]);
                }
            }
            let goes_on = source
                .region(region)
                .terminator
                .is_some_and(|end| end.exit == Exit::Continue);
            if goes_on && !read {
                return false;
            }
        }
        true
    }

    fn forget(&self, value: ValueId, reads: &mut Map<ValueId, usize>, dead: &mut Set<ValueId>) {
        let count = reads.entry(value).or_default();
        *count += 1;
        if *count != self.reading.uses[value.index()] || !self.local.contains(&value) {
            return;
        }
        let operands: &[ValueId] = match self.reading.definitions.op(value) {
            Some(Op::Binary {
                ref left,
                ref right,
                ..
            }) => &[*left, *right],
            Some(Op::Shift { ref value, .. } | Op::Convert { ref value }) => &[*value],
            _ => return,
        };
        dead.insert(value);
        for &operand in operands {
            self.forget(operand, reads, dead);
        }
    }

    /// The test that ends the walk, asked of addresses instead: they are
    /// equal only where the indices are. An address that came around to the
    /// last one early would have stepped through every address there is, so
    /// a walk that reads one each round never does.
    fn end(&self, index: ValueId, base: &Base, slots: &Slots) -> Option<End> {
        let p = self.reading.source;
        // Multiplication by the stride is injective modulo the word on this width.
        let bits = p.word().bits() - u16::try_from(base.stride.trailing_zeros()).ok()?;
        let fits = |value| {
            p.class(value).fits(Class::fixed(bits), p.word())
                || (bits == p.word().bits() && p.class(value).fits(Class::Word, p.word()))
        };
        let (test, limit) = self.tests.iter().find_map(|&(test, left, right)| {
            match (left == index, right == index) {
                (true, false) => Some((test, right)),
                (false, true) => Some((test, left)),
                _ => None,
            }
        })?;
        // An end address replaces the old limit's register.
        ((fits(index) && fits(limit) || self.reads_each_round(slots))
            && [index, limit]
                .iter()
                .all(|&value| p.class(value).fits(Class::Word, p.word()))
            && !self.local.contains(&limit)
            && self.reading.uses[limit.index()] == 1)
            .then_some(End { test, limit })
    }
}

struct Carry {
    cursors: Map<RegionId, Vec<Cursor>>,
    open: Vec<Open>,
}

enum Advance {
    Indexed(u64),
    Carried(ValueId),
}

struct Open {
    at: usize,
    slots: Slots,
    dead: Set<ValueId>,
    address: ValueId,
    end: Option<End>,
    step: Advance,
    addresses: Map<u64, ValueId>,
}

impl Pass for Carry {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { initial, body } = op {
            self.loop_(rebuild, b, initial, body, results);
            return true;
        }
        for open in &self.open {
            if results
                .first()
                .is_some_and(|value| open.dead.contains(value))
            {
                return true;
            }
            if let Some(end) = &open.end
                && results == [end.test]
            {
                let test = b.compare(Relation::Equal, open.address, end.limit);
                rebuild.stands_for(results[0], test);
                return true;
            }
            if open.access(rebuild, b, op, results) {
                return true;
            }
        }
        false
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        if self.open.is_empty() || terminator.exit != Exit::Continue {
            return false;
        }
        let values: Vec<_> = rebuild
            .source()
            .values(terminator.values)
            .iter()
            .enumerate()
            .map(|(i, &value)| {
                self.open
                    .iter()
                    .find_map(|open| match open.step {
                        Advance::Carried(step) if open.at == i => {
                            Some(b.binary(Binary::Add, open.address, step))
                        }
                        _ => None,
                    })
                    .unwrap_or_else(|| rebuild.value(value))
            })
            .collect();
        b.continue_(&values);
        true
    }
}

impl Carry {
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) {
        let Some(cursors) = self.cursors.remove(&body) else {
            rebuild.copy(b, Op::Loop { initial, body }, results, self);
            return;
        };
        let before = started(rebuild, b, initial, body);
        let original = rebuild
            .source()
            .values(rebuild.source().region(body).params);
        let entry = |value| {
            original
                .iter()
                .position(|&param| param == value)
                .map_or_else(|| rebuild.value(value), |at| before[at])
        };
        let mut initial = before.clone();
        // Candidate loops have no nested loops, so only one can be open.
        for cursor in cursors {
            let at = cursor.at;
            let open = cursor.start(b, entry, before[at]);
            if matches!(open.step, Advance::Carried(_)) {
                initial[open.at] = open.address;
            }
            self.open.push(open);
        }
        let fresh = b.loop_(&initial, &rebuild.classes(results), |b, params| {
            for open in &mut self.open {
                open.enter(b, params[open.at]);
            }
            rebuild.region(b, body, params, self);
            self.open.clear();
        });
        for (&was, now) in results.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
    }
}

impl Cursor {
    fn start(self, b: &mut Builder, entry: impl Fn(ValueId) -> ValueId, index: ValueId) -> Open {
        let base = self.base.invariant(b, &entry);
        let address = if matches!(self.step, Step::Indexed) {
            base
        } else {
            self.base.address(b, base, index)
        };
        let (end, step) = match self.step {
            Step::Counted(mut end) => {
                end.limit = self.base.address(b, base, entry(end.limit));
                (
                    Some(end),
                    Advance::Carried(b.constant(Class::Word, self.base.stride)),
                )
            }
            Step::Indexed => (None, Advance::Indexed(self.base.stride)),
            Step::By(by) => (
                None,
                Advance::Carried(scale(b, entry(by), self.base.stride)),
            ),
            Step::Fixed(by) => (
                None,
                Advance::Carried(b.constant(Class::Word, by.wrapping_mul(self.base.stride))),
            ),
        };
        Open {
            at: self.at,
            slots: self.slots,
            dead: self.dead,
            address,
            end,
            step,
            addresses: Map::default(),
        }
    }
}

impl Open {
    fn enter(&mut self, b: &mut Builder, index: ValueId) {
        self.address = match self.step {
            Advance::Indexed(stride) => {
                let offset = scale(b, index, stride);
                b.binary(Binary::Add, self.address, offset)
            }
            Advance::Carried(_) => index,
        };
        self.addresses = self.slots.addresses(b, self.address);
    }

    fn access(&self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Load {
                width,
                address,
                offset,
            } => {
                let Some(slot) = self.slots.loads.get(&Access { address, offset }) else {
                    return false;
                };
                let class = rebuild.source().class(results[0]);
                let address = self.addresses[&slot.address_offset];
                let value = b.load_as(width, address, offset, class);
                rebuild.stands_for(results[0], value);
            }
            Op::Store {
                width,
                address,
                offset,
                value,
            } => {
                let Some(slot) = self.slots.stores.get(&Access { address, offset }) else {
                    return false;
                };
                let address = self.addresses[&slot.address_offset];
                b.store(width, address, offset, rebuild.value(value));
            }
            _ => return false,
        }
        true
    }
}

pub(super) fn scale(b: &mut Builder, value: ValueId, times: u64) -> ValueId {
    let value = b.convert(Class::Word, value);
    let times = times & word_mask(b);
    if let Some(value) = b.known_number(value) {
        return word_constant(b, value.wrapping_mul(times));
    }
    match times {
        1 => value,
        0 => b.constant(Class::Word, 0),
        times if times.is_power_of_two() => b.shift(
            Class::Word,
            Direction::Up,
            value,
            u16::try_from(times.trailing_zeros()).expect("a word shift"),
        ),
        times => {
            let times = b.constant(Class::Word, times);
            b.binary(Binary::Mul, value, times)
        }
    }
}

fn word_constant(b: &mut Builder, value: u64) -> ValueId {
    b.constant(Class::Word, value & word_mask(b))
}

fn word_mask(b: &Builder) -> u64 {
    u64::MAX >> (64 - b.word().bits())
}
