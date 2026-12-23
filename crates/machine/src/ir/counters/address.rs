//! Carry the address a counter reaches in place of the counter, where a loop
//! uses it for nothing else.
//!
//! ```text
//! loop(i = 0):                            loop(at = base):
//!   if i == n then done                     if at == base + n * 24 then done
//!   load base + i * 24                      load at
//!   continue(i + 1)                         continue(at + 24)
//! ```

use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

use super::Reading;
use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::steady::started;
use crate::ir::{
    Binary, Builder, Class, Direction, Exit, Op, Program, Range, RegionId, Relation, Terminator,
    ValueId,
};

/// `indexed` says whether a load reaches a base plus an index scaled by up to
/// eight in one instruction, so that such an address need not be carried.
pub(in crate::ir) fn carry(source: &Program, indexed: bool) -> Option<Program> {
    let loops: Vec<_> = source
        .ops
        .iter()
        .filter_map(|op| match *op {
            Op::Loop { initial, body } if tests_first(source, body) => Some((initial, body)),
            _ => None,
        })
        .collect();
    if loops.is_empty() {
        return None;
    }
    let definitions = source.definitions();
    let uses = source.use_counts();
    let mut cursors = Map::default();
    for (initial, body) in loops {
        let reading = Reading {
            source,
            definitions: &definitions,
            uses: &uses,
            body,
            initial: source.values(initial),
            rounds: source.exits(body, Exit::Continue),
        };
        let found = Accesses::of(&reading).map_or_else(Vec::new, |found| found.cursors(indexed));
        if !found.is_empty() {
            cursors.insert(body, found);
        }
    }
    (!cursors.is_empty()).then(|| {
        let open = Vec::new();
        rewrite::rebuild(source, &mut Carry { cursors, open })
    })
}

/// Whether a loop tests a parameter before its round. One that tests the next
/// index at the end keeps its index, which the 6502 steps in `Y`.
fn tests_first(source: &Program, body: RegionId) -> bool {
    let params = source.values(source.region(body).params);
    source.ops(body).iter().any(|op| {
        matches!(op, Op::Compare { relation: Relation::Equal, left, right }
            if params.contains(left) || params.contains(right))
    })
}

/// What an address adds to a multiple of the index: values known before the
/// loop, each with what it is multiplied by.
#[derive(Default, PartialEq, Eq)]
struct Base(Vec<(ValueId, u64)>);

impl Base {
    fn add(&mut self, value: ValueId, times: u64) {
        match self.0.binary_search_by_key(&value, |&(value, _)| value) {
            Ok(at) => self.0[at].1 = self.0[at].1.wrapping_add(times),
            Err(at) => self.0.insert(at, (value, times)),
        }
    }

    fn sum(&self, b: &mut Builder, entry: impl Fn(ValueId) -> ValueId) -> ValueId {
        self.0
            .iter()
            .map(|&(value, times)| (entry(value), times))
            .fold(None, |sum, (value, times)| {
                let value = scale(b, value, times);
                Some(sum.map_or(value, |sum| {
                    b.binary_at(Class::Word, Binary::Add, sum, value)
                }))
            })
            .expect("a base has a term")
    }
}

/// An address: `base + index * stride + offset`.
#[derive(Default)]
struct Sum {
    base: Base,
    stride: u64,
    offset: u64,
}

/// A loop parameter replaced by the address it reaches.
struct Cursor {
    at: usize,
    base: Base,
    stride: u64,
    /// Each address of the loop this one reaches, and how far past it.
    reached: Map<ValueId, u64>,
    /// What only the addresses and the index's own step read.
    dead: Set<ValueId>,
    /// What each round adds to the index.
    step: u64,
    end: Option<End>,
}

struct End {
    test: ValueId,
    limit: ValueId,
}

/// The addresses a loop reads and writes at, one for each time it does.
struct Accesses<'a> {
    reading: &'a Reading<'a>,
    /// The values written in the loop, and its parameters.
    local: Set<ValueId>,
    /// The parameters every round passes on as they are.
    steady: Set<ValueId>,
    addresses: Vec<ValueId>,
}

impl<'a> Accesses<'a> {
    /// None for a loop that calls or has a loop within.
    fn of(reading: &'a Reading<'a>) -> Option<Self> {
        let source = reading.source;
        let params = source.values(source.region(reading.body).params);
        let steady = params.iter().enumerate().filter_map(|(at, &param)| {
            let mut rounds = reading.rounds.iter();
            rounds.all(|round| round[at] == param).then_some(param)
        });
        let mut found = Self {
            reading,
            local: params.iter().copied().collect(),
            steady: steady.collect(),
            addresses: Vec::new(),
        };
        for (op, results) in source.walk_within(reading.body) {
            found.local.extend(results);
            match *op {
                Op::Load { address, .. } | Op::Store { address, .. } => {
                    found.addresses.push(address);
                }
                Op::Call { .. } | Op::Loop { .. } => return None,
                _ => {}
            }
        }
        Some(found)
    }

    fn cursors(&self, indexed: bool) -> Vec<Cursor> {
        let source = self.reading.source;
        let params = source.values(source.region(self.reading.body).params);
        (0..params.len())
            .filter_map(|at| self.cursor(at, params[at], indexed))
            .collect()
    }

    fn cursor(&self, at: usize, index: ValueId, indexed: bool) -> Option<Cursor> {
        let step = self.step(at, index)?;
        let (base, stride, reached) = self.reached(index)?;
        if indexed && stride.is_power_of_two() && stride <= 8 {
            return None;
        }
        let (reads, mut dead) = self.read_by(&reached);
        let rounds = &self.reading.rounds;
        let used = reads.get(&index).copied().unwrap_or(0) + rounds.len();
        let end = match self.reading.uses[index.index()].checked_sub(used)? {
            0 => None,
            1 if step == 1 => Some(self.end(index, stride, &reached)?),
            _ => return None,
        };
        for round in rounds {
            dead.extend([round[at], self.through_fit(round[at])]);
        }
        Some(Cursor {
            at,
            base,
            stride,
            reached,
            dead,
            step,
            end,
        })
    }

    /// The constant every round adds to `index`, each sum read by nothing but
    /// that round.
    fn step(&self, at: usize, index: ValueId) -> Option<u64> {
        let source = self.reading.source;
        let fits = |value| source.class(value).fits(Class::Word, source.word());
        let mut steps = self.reading.rounds.iter().map(|round| {
            let next = self.through_fit(round[at]);
            let Op::Binary {
                op: Binary::Add,
                left,
                right,
            } = self.reading.definitions.op(next)?
            else {
                return None;
            };
            let by = match (left == index, right == index) {
                (true, false) => right,
                (false, true) => left,
                _ => return None,
            };
            (fits(next) && self.reading.uses[round[at].index()] == 1)
                .then(|| source.constant_value(by))?
        });
        let step = steps.next()??;
        (fits(index) && steps.all(|other| other == Some(step))).then_some(step)
    }

    /// The addresses that reach memory from `index`, all at one base and
    /// stride.
    fn reached(&self, index: ValueId) -> Option<(Base, u64, Map<ValueId, u64>)> {
        let mut shared = None;
        let mut reached = Map::default();
        for &address in &self.addresses {
            let mut sum = Sum::default();
            if !self.affine(address, index, 1, &mut sum, 8) || sum.stride == 0 {
                continue;
            }
            reached.insert(address, sum.offset);
            let found = (sum.base, sum.stride);
            match &shared {
                None => shared = Some(found),
                Some(shared) if *shared != found => return None,
                Some(_) => {}
            }
        }
        let (base, stride) = shared?;
        (!base.0.is_empty()).then_some((base, stride, reached))
    }

    fn affine(&self, value: ValueId, index: ValueId, times: u64, out: &mut Sum, depth: u8) -> bool {
        if value == index {
            out.stride = out.stride.wrapping_add(times);
            return true;
        }
        if let Some(number) = self.reading.source.constant_value(value) {
            out.offset = out.offset.wrapping_add(number.wrapping_mul(times));
            return true;
        }
        let class = self.reading.source.class(value);
        if !self.local.contains(&value) || self.steady.contains(&value) {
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
        out: &mut Sum,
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

    /// How often the addresses `reached` read each value, and the values only
    /// they do.
    fn read_by(&self, reached: &Map<ValueId, u64>) -> (Map<ValueId, usize>, Set<ValueId>) {
        let mut reads = Map::<ValueId, usize>::default();
        let mut dead = Set::default();
        let mut open: Vec<_> = self.addresses.clone();
        open.retain(|address| reached.contains_key(address));
        while let Some(value) = open.pop() {
            let count = reads.entry(value).or_default();
            *count += 1;
            if *count != self.reading.uses[value.index()] || !self.local.contains(&value) {
                continue;
            }
            if let Some(op @ (Op::Binary { .. } | Op::Shift { .. } | Op::Convert { .. })) =
                self.reading.definitions.op(value)
            {
                dead.insert(value);
                open.extend(self.reading.source.operands(&op));
            }
        }
        (reads, dead)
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

    /// Whether each round that goes on has read or written at one of
    /// `reached`.
    fn reads_each_round(&self, reached: &Map<ValueId, u64>) -> bool {
        let source = self.reading.source;
        let reads = |op: &Op| {
            matches!(op, Op::Load { address, .. } | Op::Store { address, .. }
                if reached.contains_key(address))
        };
        let mut open = vec![self.reading.body];
        while let Some(region) = open.pop() {
            let mut read = false;
            for (op, _) in source.walk(region) {
                // Every arm after one has read it.
                read = reads(op);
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

    /// The test that ends the walk, asked of addresses instead: they are
    /// equal only where the indices are. An address that came around to the
    /// last one early would have stepped through every address there is, so
    /// a walk that reads one each round never does.
    fn end(&self, index: ValueId, stride: u64, reached: &Map<ValueId, u64>) -> Option<End> {
        let p = self.reading.source;
        let (test, limit) = p
            .walk(self.reading.body)
            .find_map(|(op, results)| match *op {
                Op::Compare {
                    relation: Relation::Equal,
                    left,
                    right,
                } if left == index => Some((results[0], right)),
                Op::Compare {
                    relation: Relation::Equal,
                    left,
                    right,
                } if right == index => Some((results[0], left)),
                _ => None,
            })?;
        // Multiplication by the stride is injective modulo the word on this width.
        let bits = p.word().bits() - u16::try_from(stride.trailing_zeros()).ok()?;
        let fits = |value| {
            p.class(value).fits(Class::fixed(bits), p.word())
                || (bits == p.word().bits() && p.class(value).fits(Class::Word, p.word()))
        };
        // An end address replaces the old limit's register.
        ((fits(index) && fits(limit) || self.reads_each_round(reached))
            && p.class(limit).fits(Class::Word, p.word())
            && !self.local.contains(&limit)
            && self.reading.uses[limit.index()] == 1)
            .then_some(End { test, limit })
    }
}

struct Carry {
    cursors: Map<RegionId, Vec<Cursor>>,
    /// The cursors of the loop being written: it has no loop within.
    open: Vec<Open>,
}

struct Open {
    cursor: Cursor,
    address: ValueId,
    /// The address at the index's limit, where the loop tests for it.
    end: Option<ValueId>,
}

impl Pass for Carry {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { initial, body } = op
            && let Some(cursors) = self.cursors.remove(&body)
        {
            self.loop_(rebuild, b, cursors, (initial, body), results);
            return true;
        }
        let &[result] = results else {
            return false;
        };
        for Open {
            cursor,
            address,
            end,
        } in &self.open
        {
            if let Some(&offset) = cursor.reached.get(&result) {
                let offset = word_constant(b, offset);
                let sum = past(b, *address, offset);
                let sum = b.convert(rebuild.source().class(result), sum);
                rebuild.stands_for(result, sum);
                return true;
            }
            if cursor.dead.contains(&result) {
                return true;
            }
            if let (Some(asked), &Some(end)) = (&cursor.end, end)
                && asked.test == result
            {
                rebuild.stands_for(result, b.compare(Relation::Equal, *address, end));
                return true;
            }
        }
        false
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        if self.open.is_empty() || terminator.exit != Exit::Continue {
            return false;
        }
        let source = rebuild.source();
        for Open {
            cursor, address, ..
        } in &self.open
        {
            let by = word_constant(b, cursor.step.wrapping_mul(cursor.stride));
            let next = b.binary(Binary::Add, *address, by);
            rebuild.stands_for(source.values(terminator.values)[cursor.at], next);
        }
        rebuild.exit(b, terminator);
        true
    }
}

impl Carry {
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        cursors: Vec<Cursor>,
        (initial, body): (Range, RegionId),
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let params = source.values(source.region(body).params);
        let before = started(rebuild, b, initial, body);
        let entry = |value| {
            params
                .iter()
                .position(|&param| param == value)
                .map_or_else(|| rebuild.value(value), |at| before[at])
        };
        let mut initial = before.clone();
        for cursor in cursors {
            let base = cursor.base.sum(b, entry);
            let mut reach = |index| {
                let offset = scale(b, index, cursor.stride);
                past(b, base, offset)
            };
            initial[cursor.at] = reach(before[cursor.at]);
            let end = cursor.end.as_ref().map(|end| reach(entry(end.limit)));
            self.open.push(Open {
                cursor,
                address: base,
                end,
            });
        }
        let fresh = b.loop_(&initial, &rebuild.classes(results), |b, params| {
            for open in &mut self.open {
                open.address = params[open.cursor.at];
            }
            rebuild.region(b, body, params, self);
            self.open.clear();
        });
        rebuild.stand(results, &fresh);
    }
}

/// `address + offset`.
fn past(b: &mut Builder, address: ValueId, offset: ValueId) -> ValueId {
    if b.known_number(offset) == Some(0) {
        address
    } else {
        b.binary(Binary::Add, address, offset)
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
