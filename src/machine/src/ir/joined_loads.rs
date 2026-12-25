//! Bytes read next to each other and joined are a word read at the first.
//!
//! `b0 | b1 << 8 | b2 << 16 | b3 << 24`, or the same with `+`, where each
//! `bk` is the byte at `k` past where `b0` is read, is the 32-bit word at
//! `b0` on a little-endian target; two bytes are a 16-bit word, and eight
//! a 64-bit one. Each shift and each partial join is read only by the join.
//! Any of them can be read before a branch that leads to the join, as a match
//! on a list reads each element after a test of the length, and other arms can
//! read them too. Nothing on the way from the first read to the last writes
//! memory, so the word is read where the last byte was, and the join is that
//! word. The shifts, and the reads that only the join had, are pruned. Where
//! the last byte is read before a branch, the arms that do not join pay for
//! the word, so there the join has to be a byte's only reader.
//!
//! The bytes need not be read through one address: lowering reads `k + 1`
//! of a list through an address of its own, worked out from the list's
//! start and the index. An address is a sum of values and a number, seen
//! through sums and conversions that keep every bit, and two addresses
//! summing the same values are as far apart as their numbers. A sum that
//! wraps wraps alike for both.
//!
//! Joined big-endian, the last byte lowest, they are that word with its bytes
//! swapped, where the target swaps them in one instruction.
//!
//! A target says how wide a word it reads at any byte, cheaply: the 6502
//! joins two bytes only by moving them, and reads a word at any byte.

use std::cell::OnceCell;

use rustc_hash::FxHashMap as HashMap;

use super::common::keeps_memory;
use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Direction, Offset, Op, Program, RegionId, ValueId, Width};

/// How many values deep an address is followed into its sums.
const DEPTH: usize = 8;

/// The words a target reads at any byte.
#[derive(Clone, Copy)]
pub(crate) struct Reads {
    /// How many bits the widest has.
    pub widest: u16,
    /// Whether it swaps their bytes in one instruction.
    pub swapped: bool,
}

/// `source` with each join of adjacent byte reads that `reads` allows read
/// as one word, if it has any.
#[must_use]
pub(crate) fn join_loads(source: &Program, reads: Reads) -> Option<Program> {
    let search = Search {
        program: source,
        uses: source.use_counts(),
        definitions: source.definitions(),
        nesting: OnceCell::new(),
        reads,
    };
    let mut pass = Join::default();
    for region in source.regions.ids() {
        search.joins(region, &mut pass);
    }
    if pass.reads.is_empty() {
        return None;
    }
    Some(super::prune(rewrite::rebuild(source, &mut pass)))
}

struct Search<'p> {
    program: &'p Program,
    uses: Vec<usize>,
    definitions: Definitions<'p>,
    /// Built for the first join found.
    nesting: OnceCell<Nesting>,
    reads: Reads,
}

/// The region of each instruction, and the instruction that holds each region.
struct Nesting {
    regions: Vec<RegionId>,
    holders: Vec<Option<usize>>,
}

impl Nesting {
    fn of(program: &Program) -> Self {
        let mut regions = vec![RegionId(0); program.ops.len()];
        let mut holders = vec![None; program.regions.len()];
        for region in program.regions.ids() {
            for at in program.region(region).ops.range() {
                regions[at] = region;
                match program.ops[at] {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => {
                        holders[then_region.index()] = Some(at);
                        holders[else_region.index()] = Some(at);
                    }
                    Op::Loop { body, .. } => holders[body.index()] = Some(at),
                    _ => {}
                }
            }
        }
        Self { regions, holders }
    }
}

/// A byte a join reads: by which instruction, through what, at which byte, and
/// how far up the join shifts it.
#[derive(Clone, Copy)]
struct Byte {
    at: usize,
    address: ValueId,
    offset: i32,
    shift: u8,
}

/// Which of the bytes a join reads is its lowest.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    First,
    Last,
}

/// The bytes a join reads, in order of their addresses.
struct Joined {
    bytes: Vec<Byte>,
    order: Order,
}

/// A join, and the read that comes last of its bytes.
struct Found {
    join: ValueId,
    last: usize,
    joined: Joined,
}

/// A sum of values, in order of their identities, and a number.
#[derive(PartialEq, Eq)]
struct Sum {
    values: Vec<ValueId>,
    number: i128,
}

impl Search<'_> {
    /// What writes `value`, if it is read only once.
    fn once(&self, value: ValueId) -> Option<Op> {
        if self.uses[value.index()] != 1 {
            return None;
        }
        self.definitions.op(value)
    }

    /// A byte read, shifted up by `shift`, through conversions that keep every
    /// bit.
    fn byte(&self, value: ValueId, shift: u8) -> Option<Byte> {
        match self.definitions.op(value)? {
            Op::Load {
                width: Width::Byte,
                address,
                offset: Offset::Bytes(offset),
            } => Some(Byte {
                at: self.definitions.place(value)?,
                address,
                offset,
                shift,
            }),
            Op::Shift {
                direction: Direction::Up,
                value: byte,
                by,
            } if shift == 0
                && self.uses[value.index()] == 1
                && by % 8 == 0
                && self.holds(value, by.saturating_add(8)) =>
            {
                self.byte(byte, u8::try_from(by).ok()?)
            }
            Op::Convert { value: byte } if self.program.keeps_number(byte, value) => {
                self.byte(byte, shift)
            }
            _ => None,
        }
    }

    /// The bytes an `|` or `+` of bytes joins, through joins each read once, as
    /// many as `most`. Fewer joins than bytes
    /// join them, so a long sum of other things is given up early.
    fn gather(&self, left: ValueId, right: ValueId, most: usize, bytes: &mut Vec<Byte>) -> bool {
        let mut joins = most;
        self.gather_within(left, right, most, &mut joins, bytes)
    }

    fn gather_within(
        &self,
        left: ValueId,
        right: ValueId,
        most: usize,
        joins: &mut usize,
        bytes: &mut Vec<Byte>,
    ) -> bool {
        for value in [left, right] {
            if bytes.len() >= most {
                return false;
            }
            if let Some(byte) = self.byte(value, 0) {
                bytes.push(byte);
                continue;
            }
            let Some(Op::Binary {
                op: Binary::Or | Binary::Add,
                left,
                right,
            }) = self.once(value)
            else {
                return false;
            };
            if *joins == 0 {
                return false;
            }
            *joins -= 1;
            if !self.gather_within(left, right, most, joins, bytes) {
                return false;
            }
        }
        true
    }

    /// The bytes a join reads, where they are adjacent and the join puts each
    /// in its place in the first order that fits.
    fn adjacent(&self, left: ValueId, right: ValueId) -> Option<Joined> {
        let widest = self.reads.widest;
        let mut bytes = Vec::new();
        if !self.gather(left, right, usize::from(widest / 8), &mut bytes) {
            return None;
        }
        if ![2, 4, 8].contains(&bytes.len()) || bytes.len() * 8 > usize::from(widest) {
            return None;
        }
        bytes.sort_by_key(|byte| byte.shift);
        let shifted = |(k, byte): (usize, &Byte)| usize::from(byte.shift) == 8 * k;
        if !bytes.iter().enumerate().all(shifted) {
            return None;
        }
        if self.follow(&bytes) {
            return Some(Joined {
                bytes,
                order: Order::First,
            });
        }
        bytes.reverse();
        (self.reads.swapped && self.follow(&bytes)).then_some(Joined {
            bytes,
            order: Order::Last,
        })
    }

    /// Whether each of `bytes` is read at the address after the one before.
    fn follow(&self, bytes: &[Byte]) -> bool {
        let first = self.sum(bytes[0].address, DEPTH);
        bytes.iter().zip(0i128..).all(|(byte, k)| {
            let past = i128::from(byte.offset) - i128::from(bytes[0].offset);
            let Sum { values, number } = self.sum(byte.address, DEPTH);
            let apart = number + past - first.number - k;
            values == first.values && apart.rem_euclid(1 << self.program.word().bits()) == 0
        })
    }

    /// `value` as a sum of values and a number, through sums and
    /// conversions that keep every bit.
    fn sum(&self, value: ValueId, depth: usize) -> Sum {
        let alone = || Sum {
            values: vec![value],
            number: 0,
        };
        if depth == 0 {
            return alone();
        }
        match self.definitions.op(value) {
            Some(Op::Constant { value: number }) => Sum {
                values: Vec::new(),
                number: i128::from(number),
            },
            Some(Op::Convert { value: from }) if self.program.keeps_number(from, value) => {
                self.sum(from, depth - 1)
            }
            Some(Op::Binary {
                op: Binary::Add,
                left,
                right,
            }) => {
                let (mut first, second) = (self.sum(left, depth - 1), self.sum(right, depth - 1));
                first.values.extend(second.values);
                first.values.sort_unstable();
                first.number += second.number;
                first
            }
            _ => alone(),
        }
    }

    /// Whether `value` keeps every bit below `bits`: a word or a 64-bit
    /// number wraps at its width, and a narrower one never does.
    fn holds(&self, value: ValueId, bits: u16) -> bool {
        match self.program.class(value) {
            Class::Word => bits <= self.program.word().bits(),
            class @ Class::Bounded(_) => !class.wraps() || bits <= 64,
            _ => false,
        }
    }

    /// The bytes `op` joins, where it is a join of adjacent byte reads that
    /// one word read can stand for, after the read that comes last.
    fn joined(&self, op: Op, at: usize, result: ValueId) -> Option<Found> {
        let Op::Binary {
            op: Binary::Or | Binary::Add,
            left,
            right,
        } = op
        else {
            return None;
        };
        let joined = self.adjacent(left, right)?;
        // Every partial join is below the word, so none wraps.
        let bits = u16::try_from(joined.bytes.len() * 8).unwrap_or(u16::MAX);
        if bits > self.program.word().bits() || !self.holds(result, bits) {
            return None;
        }
        Some(Found {
            join: result,
            last: self.last(at, &joined.bytes)?,
            joined,
        })
    }

    /// Whether some byte is read for the join alone, so that the word takes
    /// the place of a read.
    fn replaces_a_read(&self, bytes: &[Byte]) -> bool {
        bytes.iter().any(|byte| {
            let read = self.program.values(self.program.results[byte.at])[0];
            self.uses[read.index()] == 1
        })
    }

    /// The last of the reads, where nothing on the way to it from any other
    /// writes memory. The join at `join` follows them all, so the regions they
    /// are in hold one another.
    fn last(&self, join: usize, bytes: &[Byte]) -> Option<usize> {
        let nesting = self.nesting.get_or_init(|| Nesting::of(self.program));
        let mut region = nesting.regions[join];
        if !bytes.iter().any(|byte| nesting.regions[byte.at] == region) {
            if !self.replaces_a_read(bytes) {
                return None;
            }
            while !bytes.iter().any(|byte| nesting.regions[byte.at] == region) {
                region = nesting.regions[nesting.holders[region.index()]?];
            }
        }
        let reads = |region: RegionId| {
            let here = move |at: &usize| nesting.regions[*at] == region;
            bytes.iter().map(|byte| byte.at).filter(here)
        };
        let last = reads(region).max()?;
        let mut end = last;
        let mut left = bytes.len();
        loop {
            left -= reads(region).count();
            let start = if left == 0 {
                reads(region).min()?
            } else {
                self.program.region(region).ops.range().start
            };
            if !self.program.ops[start..end]
                .iter()
                .all(|op| keeps_memory(*op))
            {
                return None;
            }
            if left == 0 {
                return Some(last);
            }
            // A round of a loop can write what a later round reads.
            end = nesting.holders[region.index()]?;
            if matches!(self.program.ops[end], Op::Loop { .. }) {
                return None;
            }
            region = nesting.regions[end];
        }
    }

    /// Note in `pass` each join in the region of adjacent byte reads. A join
    /// within a wider one is left to it.
    fn joins(&self, region: RegionId, pass: &mut Join) {
        let mut found: Vec<Found> = Vec::new();
        for (at, (op, results)) in
            (self.program.region(region).ops.range()).zip(self.program.walk(region))
        {
            let Some(&result) = results.first() else {
                continue;
            };
            if let Some(join) = self.joined(*op, at, result) {
                let reads = |byte: &Byte| join.joined.bytes.iter().any(|b| b.at == byte.at);
                found.retain(|inner| !inner.joined.bytes.iter().all(reads));
                found.push(join);
            }
        }
        for Found { join, last, joined } in found {
            let Joined { bytes, order } = joined;
            let read = self.program.values(self.program.results[last])[0];
            let width = match bytes.len() {
                2 => Width::Bits16,
                4 => Width::Bits32,
                _ => Width::Bits64,
            };
            pass.joins.insert(join, None);
            pass.reads.entry(read).or_default().push(Word {
                join,
                address: bytes[0].address,
                offset: bytes[0].offset,
                width,
                order,
            });
        }
    }
}

/// The word that a join of bytes is.
struct Word {
    join: ValueId,
    address: ValueId,
    offset: i32,
    width: Width,
    order: Order,
}

impl Word {
    /// Read it, its lowest byte lowest.
    fn read(&self, rebuild: &Rebuild<'_>, b: &mut Builder) -> ValueId {
        let bits = match self.width {
            Width::Bits16 => 16,
            Width::Bits32 => 32,
            _ => 64,
        };
        let address = rebuild.value(self.address);
        let offset = Offset::Bytes(self.offset);
        let read = b.load_as(self.width, address, offset, Class::fixed(bits));
        match self.order {
            Order::First => read,
            Order::Last => b.swap_bytes(bits, read),
        }
    }
}

#[derive(Default)]
struct Join {
    /// The words read after each byte that comes last in a join.
    reads: HashMap<ValueId, Vec<Word>>,
    /// The word for each join, once it is read.
    joins: HashMap<ValueId, Option<ValueId>>,
}

impl Pass for Join {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Some(&result) = results.first() else {
            return false;
        };
        if let Some(words) = self.reads.remove(&result) {
            rebuild.copy(b, op, results, self);
            for word in words {
                let read = word.read(rebuild, b);
                self.joins.insert(word.join, Some(read));
            }
            return true;
        }
        let Some(&Some(word)) = self.joins.get(&result) else {
            return false;
        };
        let class = rebuild.source().class(result);
        let word = if b.class(word) == class {
            word
        } else {
            b.convert(class, word)
        };
        rebuild.stands_for(result, word);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{test_support::returned, validate};

    /// The byte at `address` joined to the one after it, which is read here.
    fn joined(b: &mut Builder, first: ValueId, address: ValueId) -> ValueId {
        let second = b.load(Width::Byte, address, Offset::Bytes(1));
        let above = b.shift(Class::Word, Direction::Up, second, 8);
        b.binary(Binary::Or, first, above)
    }

    fn check(p: &Program, main: crate::ir::FunctionId, joins: bool) {
        let after = join_loads(
            p,
            Reads {
                widest: 64,
                swapped: false,
            },
        );
        assert_eq!(after.is_some(), joins);
        let after = after.unwrap_or_else(|| p.clone());
        validate(&after).unwrap();
        assert_eq!(returned(&after, main), returned(p, main));
    }

    #[test]
    fn joins_a_byte_read_before_a_branch_unless_it_is_written_after() {
        for (before, within) in [(false, false), (true, false), (false, true)] {
            let (mut p, main) = Program::new("main");
            let data = p.global(&[1, 2, 3, 4, 5, 6, 7, 8]);
            p.define(main, |b, _| {
                let address = b.address_of(data);
                let nine = b.constant(Class::Word, 9);
                let first = b.load(Width::Byte, address, Offset::Bytes(0));
                if before {
                    b.store(Width::Byte, address, Offset::Bytes(0), nine);
                }
                let answer = b.if_(
                    nine,
                    &[Class::Word],
                    |b| {
                        if within {
                            b.store(Width::Byte, address, Offset::Bytes(0), nine);
                        }
                        let word = joined(b, first, address);
                        b.yield_(&[word]);
                    },
                    |b| b.yield_(&[first]),
                );
                b.ret(&answer);
            });
            check(&p, main, !before && !within);
        }
    }

    #[test]
    fn joins_bytes_read_before_a_branch_where_that_takes_a_read_away() {
        for others_read in [false, true] {
            let (mut p, main) = Program::new("main");
            let data = p.global(&[1, 2, 3, 4, 5, 6, 7, 8]);
            p.define(main, |b, _| {
                let address = b.address_of(data);
                let zero = b.constant(Class::Word, 0);
                let one = b.constant(Class::Word, 1);
                let first = b.load(Width::Byte, address, Offset::Bytes(0));
                let second = b.load(Width::Byte, address, Offset::Bytes(1));
                let answer = b.if_(
                    one,
                    &[Class::Word],
                    |b| {
                        // The word is read before this is written.
                        b.store(Width::Byte, address, Offset::Bytes(0), zero);
                        let above = b.shift(Class::Word, Direction::Up, second, 8);
                        let word = b.binary(Binary::Or, first, above);
                        b.yield_(&[word]);
                    },
                    |b| {
                        let other = if others_read {
                            b.binary(Binary::Add, first, second)
                        } else {
                            zero
                        };
                        b.yield_(&[other]);
                    },
                );
                b.ret(&answer);
            });
            check(&p, main, !others_read);
        }
    }

    #[test]
    fn leaves_a_byte_read_before_a_loop_that_a_round_writes() {
        let (mut p, main) = Program::new("main");
        let data = p.global(&[1, 2, 3, 4, 5, 6, 7, 8]);
        p.define(main, |b, _| {
            let address = b.address_of(data);
            let first = b.load(Width::Byte, address, Offset::Bytes(0));
            let zero = b.constant(Class::Word, 0);
            let answer = b.loop_(&[zero], &[Class::Word], |b, state| {
                let word = joined(b, first, address);
                b.store(Width::Byte, address, Offset::Bytes(0), zero);
                b.if_(
                    state[0],
                    &[],
                    |b| b.break_(&[word]),
                    |b| b.continue_(&[word]),
                );
            });
            b.ret(&answer);
        });
        check(&p, main, false);
    }
}
