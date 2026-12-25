//! Block operations with every kind of length that targets handle separately:
//! zero, less than a word, one byte more or less than a word or two, and
//! longer, all at unaligned addresses.
//!
//! [`checked`] runs each case twice, on separate bytes. The count is a constant
//! the first time and is read from memory the second. The program returns zero
//! if every case gives the result of [`expected`], and otherwise the number of
//! the first that doesn't.

use crate::ir::block::{Block, BlockKind, Match, Overlap};
use crate::ir::{Binary, Builder, Class, DataId, Offset, Program, Relation, ValueId, Width};
use barb::ByteSet;

/// An operation, with its position in the bytes that the case works on.
#[derive(Clone, Copy, Debug)]
pub enum Case {
    Copy {
        from: u16,
        to: u16,
        bytes: u16,
        overlap: Overlap,
    },
    Fill {
        to: u16,
        bytes: u16,
        byte: u8,
    },
    /// Finds the first difference between the bytes at `left` and at `right`.
    /// The two are equal except for the byte at `changed`, which is one higher
    /// on the right.
    Difference {
        left: u16,
        right: u16,
        bytes: u16,
        changed: u16,
    },
    Find {
        start: u16,
        bytes: u16,
        /// The search's operand, which is one byte or a pair of them.
        key: u16,
        matching: Match,
    },
}

#[must_use]
pub fn cases() -> Vec<Case> {
    const LENGTHS: [u16; 13] = [0, 1, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 40];
    let copy = |from, to, bytes, overlap| Case::Copy {
        from,
        to,
        bytes,
        overlap,
    };
    let fill = |bytes, byte| Case::Fill { to: 3, bytes, byte };
    let mut cases: Vec<_> = LENGTHS
        .into_iter()
        .flat_map(|bytes| [copy(1, 50, bytes, Overlap::Disjoint), fill(bytes, 0xab)])
        .collect();
    for bytes in [3, 9, 40, 300] {
        cases.push(copy(5, 2, bytes, Overlap::Downward));
        cases.push(copy(9, 9, bytes, Overlap::Downward));
    }
    cases.extend([copy(1, 302, 300, Overlap::Disjoint), fill(300, 7)]);
    let differences = [
        (0, 0),
        (5, 2),
        (8, 7),
        (17, 9),
        (40, 33),
        (40, 40),
        (300, 290),
    ];
    cases.extend(differences.map(|(bytes, changed)| Case::Difference {
        left: 1,
        right: 302,
        bytes,
        changed,
    }));
    cases.extend(a_few_searches());
    cases
}

fn a_few_searches() -> impl Iterator<Item = Case> {
    let equal = [(0, 0), (40, 0xff), (40, 47), (9, 9), (40, 200), (300, 0)];
    let above = [(40, 127), (40, 90), (8, 0), (17, 120)];
    let pairs = [
        (0, 3),
        (1, 3),
        (2, 3),
        (9, 10),
        (9, 11),
        (40, 41),
        (300, 17),
    ]
    .map(|(bytes, at)| (bytes, pair_at(at)));
    [
        (Match::Equal, equal.to_vec()),
        (Match::Above, above.to_vec()),
        (Match::Pair, pairs.to_vec()),
    ]
    .into_iter()
    .flat_map(|(matching, runs)| {
        runs.into_iter()
            .map(move |(bytes, key)| find(3, bytes, key, matching))
    })
}

/// Searches of lengths around a multiple of a vector's 16 or 32 bytes.
///
/// Each search looks for the first byte, the last byte, a byte that isn't
/// there, and the bytes just before and after the range. A vector may load
/// those two, but the search must not report them. These cases are separate
/// from [`cases`] because a 6502 doesn't have memory for both.
#[must_use]
pub fn searches() -> Vec<Case> {
    let runs: [(u16, &[u16]); 2] = [
        (3, &[0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 300]),
        (30, &[1, 17, 33, 64]),
    ];
    let mut cases = Vec::new();
    for (start, lengths) in runs {
        for &bytes in lengths {
            let at = |offset: u16| u16::from(initial(usize::from(start + offset)));
            let before = initial(usize::from(start - 1));
            let mut equal = vec![0xff, at(bytes), u16::from(before)];
            if bytes > 0 {
                equal.extend([at(0), at(bytes - 1)]);
            }
            cases.extend(
                equal
                    .into_iter()
                    .map(|byte| find(start, bytes, byte, Match::Equal)),
            );
            cases.extend([0, 120, 127].map(|byte| find(start, bytes, byte, Match::Above)));
            // Pairs that begin before the run, at its first byte, at its last
            // two bytes and at its last byte, and a pair that is absent.
            let last = start + bytes;
            let mut pairs = vec![start - 1, start, last - 1, last];
            pairs.extend((bytes > 1).then_some(last - 2));
            let pairs = pairs.into_iter().map(pair_at).chain([0xffff]);
            cases.extend(pairs.map(|key| find(start, bytes, key, Match::Pair)));
            let ends = [initial(usize::from(start + bytes)), before];
            cases.extend(sets(ends).map(|set| find(start, bytes, 0, Match::Among(set))));
        }
    }
    cases
}

/// Returns sets with one to four ranges of bytes.
///
/// Among them are single bytes, ranges of ASCII with and without its ends, and
/// all bytes above ASCII. The last set holds `ends`, the bytes on either side
/// of the searched range.
fn sets(ends: [u8; 2]) -> impl Iterator<Item = ByteSet> {
    let tests: [fn(u8) -> bool; 5] = [
        |byte| byte < 32,
        |byte| (48..=57).contains(&byte),
        |byte| byte == 0 || byte == 201,
        |byte| (9..=13).contains(&byte) || byte == 34 || byte > 127,
        |byte| byte < 9 || (60..=62).contains(&byte) || byte == 90 || byte >= 100,
    ];
    let around = ByteSet::of(move |byte| ends.contains(&byte));
    tests.into_iter().filter_map(ByteSet::of).chain(around)
}

const fn find(start: u16, bytes: u16, key: u16, matching: Match) -> Case {
    Case::Find {
        start,
        bytes,
        key,
        matching,
    }
}

/// Returns how many bytes a case works on. There are eight more than it reads
/// or writes, so that a write past the end changes the checksum.
#[must_use]
pub fn run_bytes(case: Case) -> usize {
    let end = match case {
        Case::Copy {
            from, to, bytes, ..
        } => from.max(to) + bytes,
        Case::Fill { to, bytes, .. } => to + bytes,
        Case::Difference { right, bytes, .. } => right + bytes.max(1),
        Case::Find { start, bytes, .. } => start + bytes,
    };
    usize::from(end) + 8
}

/// Returns the first value of the byte at `at`. Any 251 bytes in a row are all
/// different, and some are above 127.
#[must_use]
pub fn initial(at: usize) -> u8 {
    u8::try_from(at * 5 % 251).unwrap_or(0)
}

/// Returns the two bytes at `at`, packed as the operand of a search for a
/// pair.
fn pair_at(at: u16) -> u16 {
    let at = usize::from(at);
    u16::from_le_bytes([initial(at), initial(at + 1)])
}

/// Returns the checksum of the bytes after the case, and the index that the
/// operation returns. The index is zero for a copy or a fill.
#[must_use]
pub fn expected(case: Case) -> (u64, u64) {
    let mut run: Vec<u8> = (0..run_bytes(case)).map(initial).collect();
    let at = |n: u16| usize::from(n);
    let index = match case {
        Case::Copy {
            from, to, bytes, ..
        } => {
            run.copy_within(at(from)..at(from + bytes), at(to));
            0
        }
        Case::Fill { to, bytes, byte } => {
            run[at(to)..at(to + bytes)].fill(byte);
            0
        }
        Case::Difference {
            left,
            right,
            bytes,
            changed,
        } => {
            run.copy_within(at(left)..at(left + bytes), at(right));
            run[at(right + changed)] = run[at(right + changed)].wrapping_add(1);
            let first = (0..bytes).find(|&i| run[at(left + i)] != run[at(right + i)]);
            u64::from(first.unwrap_or(bytes))
        }
        Case::Find {
            start,
            bytes,
            key,
            matching,
        } => {
            let searched = &run[at(start)..at(start + bytes)];
            let hit = found(searched, key, matching);
            u64::from(hit.unwrap_or(bytes))
        }
    };
    (checksum(&run), index)
}

/// Returns the first byte that a search stops at.
fn found(run: &[u8], key: u16, matching: Match) -> Option<u16> {
    let stops = (0..run.len()).map(|i| match matching {
        Match::Equal => u16::from(run[i]) == key,
        Match::Above => u16::from(run[i]) > key,
        Match::Among(set) => set.contains(run[i]),
        Match::Pair => run[i..].starts_with(&key.to_le_bytes()),
    });
    let (at, _) = (0..).zip(stops).find(|&(_, stop)| stop)?;
    Some(at)
}

fn checksum(run: &[u8]) -> u64 {
    run.iter()
        .fold(0, |sum, &byte| (sum * 3 + u64::from(byte)) % 251)
}

/// Returns a program that runs [`cases`].
#[must_use]
pub fn checked() -> Program {
    checking(&cases())
}

/// Returns a program that runs [`searches`].
#[must_use]
pub fn searched() -> Program {
    checking(&searches())
}

/// Returns a program that searches from addresses just before the end of a
/// page.
///
/// A vector loaded there would reach into the next page, so a target may handle
/// such an address separately. The program returns zero if every search is
/// right, and otherwise the number of the first that isn't.
#[must_use]
pub fn searched_at_page_ends() -> Program {
    let (mut program, main) = Program::new("main");
    let run = program.global(&[FILLER; 3 * 4096]);
    program.define(main, |b, _| {
        let base = b.address_of(run);
        let base = b.convert(Class::Word, base);
        let ahead = b.constant(Class::Word, PAGE);
        let ahead = b.binary(Binary::Add, base, ahead);
        let page = b.constant(Class::Word, !(PAGE - 1));
        let page = b.binary(Binary::And, ahead, page);
        for (number, search) in (1..).zip(PageEnd::all()) {
            let wrong = search.misses(b, page);
            b.exit_if(wrong, |b| {
                let number = b.constant(Class::Word, number);
                b.ret(&[number]);
            });
        }
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    program
}

const PAGE: u64 = 4096;
const FILLER: u8 = b'x';
const PLACED: u8 = 0xc0;

/// A search of `bytes` bytes that starts `before` bytes ahead of a page
/// boundary. The byte at `hit` is [`PLACED`] and the others are [`FILLER`].
#[derive(Clone, Copy)]
struct PageEnd {
    before: u16,
    bytes: u16,
    hit: Option<u16>,
    matching: Match,
    key: u16,
}

impl PageEnd {
    /// Returns searches from 1, 16, 17, 31, 32 and 33 bytes before the
    /// boundary.
    ///
    /// The lengths are one byte, up to the boundary, one byte past it, and 64.
    /// The hit is at the first byte, on either side of the boundary, at the
    /// last byte or nowhere. Each search looks for an equal byte, a greater
    /// byte, a byte of a set, and a pair that has the byte first or second.
    fn all() -> Vec<Self> {
        let mut searches = Vec::new();
        for before in [1_u16, 16, 17, 31, 32, 33] {
            for bytes in [1, before, before + 1, 64] {
                let hits = [
                    Some(0),
                    Some(before - 1),
                    Some(before),
                    Some(bytes - 1),
                    None,
                ];
                for hit in hits {
                    let set = ByteSet::of(|byte| byte == PLACED || byte < 32);
                    let among = Match::Among(set.expect("two runs"));
                    for (matching, key) in [
                        (Match::Equal, u16::from(PLACED)),
                        (Match::Above, u16::from(FILLER)),
                        (among, 0),
                        (Match::Pair, u16::from_le_bytes([PLACED, FILLER])),
                        (Match::Pair, u16::from_le_bytes([FILLER, PLACED])),
                    ] {
                        searches.push(Self {
                            before,
                            bytes,
                            hit,
                            matching,
                            key,
                        });
                    }
                }
            }
        }
        searches
    }

    /// Runs the search and returns 1 if its index is wrong. Restores the filler
    /// byte afterwards.
    fn misses(self, b: &mut Builder<'_>, page: ValueId) -> ValueId {
        let back = b.constant(Class::Word, u64::from(self.before));
        let start = b.binary(Binary::Sub, page, back);
        let start = b.convert(Class::Address, start);
        let placed = self.hit.map(|at| {
            let at = address(b, start, at);
            let byte = b.constant(Class::fixed(8), u64::from(PLACED));
            b.store(Width::Byte, at, Offset::Bytes(0), byte);
            at
        });
        let count = b.constant(Class::Word, u64::from(self.bytes));
        let kind = BlockKind::Find(self.matching);
        let [_, _, class] = Block::new(kind).operand_classes();
        let key = b.constant(class, u64::from(self.key));
        let index = b
            .block(Block::new(kind), &[start, count, key])
            .expect("a search returns an index");
        if let Some(at) = placed {
            let filler = b.constant(Class::fixed(8), u64::from(FILLER));
            b.store(Width::Byte, at, Offset::Bytes(0), filler);
        }
        differs(b, index, u64::from(self.found().unwrap_or(self.bytes)))
    }

    fn found(self) -> Option<u16> {
        let hit = self.hit.filter(|&at| at < self.bytes)?;
        if self.matching != Match::Pair {
            return Some(hit);
        }
        let [first, _] = self.key.to_le_bytes();
        if first == PLACED {
            (hit + 1 < self.bytes).then_some(hit)
        } else {
            hit.checked_sub(1)
        }
    }
}

fn checking(cases: &[Case]) -> Program {
    let (mut program, main) = Program::new("main");
    let zero = program.global(&[0; 8]);
    let cases: Vec<_> = [Count::Known, Count::Read(zero)]
        .into_iter()
        .flat_map(|count| cases.iter().map(move |&case| (case, count)))
        .map(|(case, count)| {
            let run: Vec<u8> = (0..run_bytes(case)).map(initial).collect();
            (case, count, program.global(&run))
        })
        .collect();
    program.define(main, |b, _| {
        for (number, &(case, count, run)) in (1..).zip(&cases) {
            let start = b.address_of(run);
            let wrong = check(b, case, start, count);
            b.exit_if(wrong, |b| {
                let number = b.constant(Class::Word, number);
                b.ret(&[number]);
            });
        }
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    program
}

/// How the program gets a case's count. A count read from memory is the
/// constant plus a zero that no pass can see is zero.
#[derive(Clone, Copy)]
enum Count {
    Known,
    Read(DataId),
}

#[derive(Clone, Copy)]
enum Operand {
    At(u16),
    Bytes(u16),
    Byte(u8),
    Pair(u16),
}

/// Runs `case` on the bytes at `start` and returns 1 if the result is wrong.
fn check(b: &mut Builder<'_>, case: Case, start: ValueId, count: Count) -> ValueId {
    if let Case::Difference {
        left,
        right,
        bytes,
        changed,
    } = case
    {
        let copied = Case::Copy {
            from: left,
            to: right,
            bytes,
            overlap: Overlap::Disjoint,
        };
        run(b, copied, start, count);
        let changed = address(b, start, right + changed);
        let was = b.load(Width::Byte, changed, Offset::Bytes(0));
        let one = b.constant(Class::Word, 1);
        let more = b.binary(Binary::Add, was, one);
        b.store(Width::Byte, changed, Offset::Bytes(0), more);
    }
    let index = run(b, case, start, count);
    let (sum, wanted) = expected(case);
    let checksum = checksum_of(b, start, run_bytes(case));
    let failed = differs(b, checksum, sum);
    let missed = differs(b, index, wanted);
    b.binary(Binary::Or, failed, missed)
}

/// Runs the operation of `case` and returns its index, or zero if it has none.
fn run(b: &mut Builder<'_>, case: Case, start: ValueId, count: Count) -> ValueId {
    let (kind, operands) = operation(case);
    let values = operands.map(|operand| match operand {
        Operand::At(offset) => address(b, start, offset),
        Operand::Bytes(bytes) => counted(b, bytes, count),
        Operand::Byte(byte) => b.constant(Class::fixed(8), u64::from(byte)),
        Operand::Pair(bytes) => b.constant(Class::fixed(16), u64::from(bytes)),
    });
    let index = b.block(Block::new(kind), &values);
    index.unwrap_or_else(|| b.constant(Class::Word, 0))
}

const fn operation(case: Case) -> (BlockKind, [Operand; 3]) {
    match case {
        Case::Copy {
            from,
            to,
            bytes,
            overlap,
        } => (
            BlockKind::Copy(overlap),
            [Operand::At(from), Operand::At(to), Operand::Bytes(bytes)],
        ),
        Case::Fill { to, bytes, byte } => (
            BlockKind::Fill,
            [Operand::At(to), Operand::Bytes(bytes), Operand::Byte(byte)],
        ),
        Case::Difference {
            left, right, bytes, ..
        } => (
            BlockKind::Difference,
            [Operand::At(left), Operand::At(right), Operand::Bytes(bytes)],
        ),
        Case::Find {
            start: from,
            bytes,
            key,
            matching,
        } => (
            BlockKind::Find(matching),
            [
                Operand::At(from),
                Operand::Bytes(bytes),
                match matching {
                    Match::Pair => Operand::Pair(key),
                    _ => Operand::Byte(key.to_le_bytes()[0]),
                },
            ],
        ),
    }
}

fn counted(b: &mut Builder<'_>, bytes: u16, count: Count) -> ValueId {
    let known = b.constant(Class::Word, u64::from(bytes));
    let Count::Read(zero) = count else {
        return known;
    };
    let at = b.address_of(zero);
    let zero = b.load(Width::Word, at, Offset::Bytes(0));
    b.binary(Binary::Add, known, zero)
}

fn address(b: &mut Builder<'_>, start: ValueId, offset: u16) -> ValueId {
    let start = b.convert(Class::Word, start);
    let offset = b.constant(Class::Word, u64::from(offset));
    let at = b.binary(Binary::Add, start, offset);
    b.convert(Class::Address, at)
}

fn differs(b: &mut Builder<'_>, value: ValueId, wanted: u64) -> ValueId {
    let wanted = b.constant(Class::Word, wanted);
    let same = b.compare(Relation::Equal, value, wanted);
    let zero = b.constant(Class::Word, 0);
    b.compare(Relation::Equal, same, zero)
}

/// Emits the loop that computes [`checksum`].
fn checksum_of(b: &mut Builder<'_>, start: ValueId, bytes: usize) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    b.loop_(&[zero, zero], &[Class::Word], |b, state| {
        let (at, sum) = (state[0], state[1]);
        let end = b.constant(Class::Word, u64::try_from(bytes).expect("a short run"));
        let done = b.compare(Relation::Equal, at, end);
        b.exit_if(done, |b| b.break_(&[sum]));
        let start = b.convert(Class::Word, start);
        let address = b.binary(Binary::Add, start, at);
        let address = b.convert(Class::Address, address);
        let byte = b.load(Width::Byte, address, Offset::Bytes(0));
        let three = b.constant(Class::Word, 3);
        let tripled = b.binary(Binary::Mul, sum, three);
        let added = b.binary(Binary::Add, tripled, byte);
        let modulus = b.constant(Class::Word, 251);
        let next_sum = b.binary(Binary::Mod, added, modulus);
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, at, one);
        b.continue_(&[next, next_sum]);
    })[0]
}
