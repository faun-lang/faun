//! Bytes read next to each other and joined little-endian are a word read
//! at the first.
//!
//! `b0 | b1 << 8 | b2 << 16 | b3 << 24`, or the same with `+`, where each
//! `bk` is the byte at `k` past where `b0` is read, is the 32-bit word at
//! `b0` on a little-endian target; two bytes are a 16-bit word, and eight
//! a 64-bit one. Each byte, each shift and each partial join is read only
//! by the join. Nothing between the reads writes memory or branches, so
//! the word is read where the last byte was, and the join is that word.
//! The bytes' reads and the shifts, read by nothing now, are pruned.
//!
//! The bytes need not be read through one address: lowering reads `k + 1`
//! of a list through an address of its own, worked out from the list's
//! start and the index. An address is a sum of values and a number, seen
//! through sums and conversions that keep every bit, and two addresses
//! summing the same values are as far apart as their numbers. A sum that
//! wraps wraps alike for both.
//!
//! A target says how wide a word it reads at any byte, cheaply: the 6502
//! joins two bytes only by moving them, and reads a word at any byte.

use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Direction, Offset, Op, Program, RegionId, ValueId, Width};

/// How many values deep an address is followed into its sums.
const DEPTH: usize = 8;

/// `source` with each little-endian join of adjacent byte reads, as wide as
/// `widest` bits, read as one word, if it has any.
#[must_use]
pub(crate) fn join_loads(source: &Program, widest: u16) -> Option<Program> {
    let uses = source.use_counts();
    let definitions = source.definitions();
    let mut joined = HashMap::default();
    for region in source.regions.ids() {
        Region::of(source, region, &uses, &definitions).joins(widest, &mut joined);
    }
    if joined.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(
        source,
        &mut Join {
            joined,
            words: HashMap::default(),
        },
    ))
}

/// One region's instructions, and what each value read once is.
struct Region<'p> {
    program: &'p Program,
    steps: Vec<(&'p Op, &'p [ValueId])>,
    /// Where in `steps` each value is written.
    places: HashMap<ValueId, usize>,
    uses: &'p [usize],
    definitions: &'p Definitions<'p>,
}

/// A byte a join reads: where in the region, through what, at which
/// byte, and how far up the join shifts it.
#[derive(Clone, Copy)]
struct Byte {
    at: usize,
    address: ValueId,
    offset: i32,
    shift: u8,
}

/// A sum of values, in order of their identities, and a number.
#[derive(PartialEq, Eq)]
struct Sum {
    values: Vec<ValueId>,
    number: i128,
}

impl<'p> Region<'p> {
    fn of(
        program: &'p Program,
        region: RegionId,
        uses: &'p [usize],
        definitions: &'p Definitions<'p>,
    ) -> Self {
        let steps: Vec<(&Op, &[ValueId])> = program.walk(region).collect();
        let places = steps
            .iter()
            .enumerate()
            .flat_map(|(at, (_, results))| results.iter().map(move |&value| (value, at)))
            .collect();
        Self {
            program,
            steps,
            places,
            uses,
            definitions,
        }
    }

    /// Where in the region `value` is written, if it is read only once.
    fn once(&self, value: ValueId) -> Option<(usize, &'p Op)> {
        if self.uses[value.index()] != 1 {
            return None;
        }
        self.written(value)
    }

    fn written(&self, value: ValueId) -> Option<(usize, &'p Op)> {
        self.places.get(&value).map(|&at| (at, self.steps[at].0))
    }

    /// A byte read, read only once, shifted up by `shift`, through
    /// conversions that keep every bit.
    fn byte(&self, value: ValueId, shift: u8) -> Option<Byte> {
        match self.once(value)? {
            (
                at,
                &Op::Load {
                    width: Width::Byte,
                    address,
                    offset: Offset::Bytes(offset),
                },
            ) => Some(Byte {
                at,
                address,
                offset,
                shift,
            }),
            (
                _,
                &Op::Shift {
                    direction: Direction::Up,
                    value: byte,
                    by,
                },
            ) if shift == 0 && by % 8 == 0 && self.holds(value, by.saturating_add(8)) => {
                self.byte(byte, u8::try_from(by).ok()?)
            }
            (_, &Op::Convert { value: byte }) if self.keeps(byte, value) => self.byte(byte, shift),
            _ => None,
        }
    }

    /// The bytes an `|` or `+` of bytes joins, each read once, and through
    /// joins each read once, as many as `most`. Fewer joins than bytes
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
            let Some((
                _,
                &Op::Binary {
                    op: Binary::Or | Binary::Add,
                    left,
                    right,
                },
            )) = self.once(value)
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

    /// The bytes a join reads, in order of their shifts, where they are
    /// adjacent and the join puts each in its place little-endian.
    fn adjacent(&self, left: ValueId, right: ValueId, widest: u16) -> Option<Vec<Byte>> {
        let mut bytes = Vec::new();
        if !self.gather(left, right, usize::from(widest / 8), &mut bytes) {
            return None;
        }
        if ![2, 4, 8].contains(&bytes.len()) || bytes.len() * 8 > usize::from(widest) {
            return None;
        }
        bytes.sort_by_key(|byte| byte.shift);
        let first = self.sum(bytes[0].address, DEPTH);
        let placed = bytes.iter().enumerate().all(|(k, byte)| {
            let past = i128::from(byte.offset) - i128::from(bytes[0].offset);
            usize::from(byte.shift) == 8 * k && {
                let Sum { values, number } = self.sum(byte.address, DEPTH);
                let apart = number + past - first.number - i128::try_from(k).unwrap_or(0);
                values == first.values && apart.rem_euclid(1 << self.program.word().bits()) == 0
            }
        });
        placed.then_some(bytes)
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
            Some(Op::Convert { value: from }) if self.keeps(from, value) => {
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

    /// Whether `result`, converted from `value`, is the same number.
    fn keeps(&self, value: ValueId, result: ValueId) -> bool {
        let word = self.program.word().bits();
        let bits = |class: Class| match class {
            Class::Word | Class::Address => Some(word),
            Class::Bounded(_) => class.width(),
            Class::Natural | Class::Cell(_) | Class::Buffer(_) | Class::Frame(_) => None,
        };
        let (from, to) = (self.program.class(value), self.program.class(result));
        bits(from)
            .zip(bits(to))
            .is_some_and(|(from, to)| from <= to)
    }

    /// The bytes `op` joins, where it is a join of adjacent byte reads
    /// that one word read can stand for.
    fn joined(&self, op: Op, result: ValueId, widest: u16) -> Option<Vec<Byte>> {
        let Op::Binary {
            op: Binary::Or | Binary::Add,
            left,
            right,
        } = op
        else {
            return None;
        };
        let bytes = self.adjacent(left, right, widest)?;
        // Every partial join is below the word, so none wraps.
        let bits = u16::try_from(bytes.len() * 8).unwrap_or(u16::MAX);
        let fits = bits <= self.program.word().bits() && self.holds(result, bits);
        // Nothing between the reads writes memory, so the word is read
        // where the last one was.
        let first = bytes.iter().map(|byte| byte.at).min()?;
        let last = bytes.iter().map(|byte| byte.at).max()?;
        let calm = self.steps[first..last].iter().all(|(op, _)| {
            !matches!(
                op,
                Op::Store { .. } | Op::Call { .. } | Op::If { .. } | Op::Loop { .. }
            )
        });
        (fits && calm).then_some(bytes)
    }

    /// Note in `joined` each join in the region of adjacent byte reads: the
    /// last read, which becomes the word's, and the join, which is that
    /// word. A join within a wider one is left to it.
    fn joins(&self, widest: u16, joined: &mut HashMap<ValueId, Joined>) {
        let mut found: Vec<(ValueId, Vec<Byte>)> = Vec::new();
        for &(op, results) in &self.steps {
            let Some(&result) = results.first() else {
                continue;
            };
            if let Some(bytes) = self.joined(*op, result, widest) {
                found.retain(|(_, inner)| {
                    !inner
                        .iter()
                        .all(|byte| bytes.iter().any(|b| b.at == byte.at))
                });
                found.push((result, bytes));
            }
        }
        for (join, bytes) in found {
            let last = bytes.iter().map(|byte| byte.at).max().unwrap_or(0);
            let read = self.steps[last].1[0];
            let width = match bytes.len() {
                2 => Width::Bits16,
                4 => Width::Bits32,
                _ => Width::Bits64,
            };
            joined.insert(
                read,
                Joined::Read {
                    address: bytes[0].address,
                    offset: bytes[0].offset,
                    width,
                },
            );
            joined.insert(join, Joined::Join(read));
        }
    }
}

#[derive(Clone, Copy)]
enum Joined {
    /// The last of the byte reads, which reads the word at `offset`.
    Read {
        address: ValueId,
        offset: i32,
        width: Width,
    },
    /// The join of the bytes the read stands for.
    Join(ValueId),
}

struct Join {
    joined: HashMap<ValueId, Joined>,
    /// The word each last byte read became.
    words: HashMap<ValueId, ValueId>,
}

impl Pass for Join {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Some(&joined) = results.first().and_then(|result| self.joined.get(result)) else {
            return false;
        };
        match joined {
            Joined::Read {
                address,
                offset,
                width,
            } => {
                // The byte read stays for its shift, which nothing reads
                // once the join is the word, so both are pruned.
                rebuild.copy(b, op, results, self);
                let bits = match width {
                    Width::Bits16 => 16,
                    Width::Bits32 => 32,
                    _ => 64,
                };
                let word = b.load_as(
                    width,
                    rebuild.value(address),
                    Offset::Bytes(offset),
                    Class::fixed(bits),
                );
                self.words.insert(results[0], word);
            }
            Joined::Join(read) => {
                let class = rebuild.source().class(results[0]);
                let word = self.words[&read];
                let word = if b.class(word) == class {
                    word
                } else {
                    b.convert(class, word)
                };
                rebuild.stands_for(results[0], word);
            }
        }
        true
    }
}
