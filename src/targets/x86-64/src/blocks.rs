//! Copies, fills and searches of a run of bytes on x86-64.
//!
//! A run of at most 16 bytes is two loads and two stores of the widest
//! piece that fits, overlapping in the middle, or three bytes below four.
//! A run below 256 bytes is a loop of 16-byte vectors, its last vector read
//! before the loop and written after it. Anything longer is `rep movsb` or
//! `rep stosb`, which on processors with fast short strings moves a cache
//! line a cycle but costs some 35 cycles to start.
//!
//! Every load of a copy comes before the stores it feeds, and the loop
//! moves up, so a copy to an address at or below its source is right. The
//! direction flag is never set.
//!
//! A copy takes its source in `rsi`, its destination in `rdi` and its count
//! in `rcx`; a fill its destination in `rdi`, its count in `rcx` and its
//! byte in `rax`. Both write those, `r8` to `r11` and, for more than 16
//! bytes, `xmm14` and `xmm15`, as selection declares.
//!
//! A search compares a vector of bytes at a time, 32 from x86-64-v3 and 16
//! below. It reads no page the run does not touch, however close to an
//! unmapped one the run ends. Its first vector starts at the run's start
//! where that vector ends in the same page, and otherwise at the multiple of
//! its width below, with the bits of the bytes before the run shifted out of
//! its mask. Every later vector is at a multiple of its width, so in one
//! page, and starts within the run. An index past the run's end is clamped
//! to it. Starting from the run's start spares a short run a second vector:
//! in the column-sum benchmark, whose searches stop 5 to 12 bytes on, always
//! starting aligned took a sixth longer than words did, and this a tenth less.
//!
//! A search takes its start in `rdi`, its count in `rsi` and its byte in
//! `rdx`, returns in `rax`, and writes `rcx`, `r8` and `xmm0` to `xmm2`. A
//! search among runs of bytes writes `xmm3` to `xmm10` too, and one for a
//! pair `xmm3`.
//!
//! A pair ends after the first byte of the run, so its search starts at the
//! second byte, and it also loads the vector that starts one byte earlier. When
//! the first vector is aligned down below the run, it is the last vector of its
//! page, so the byte before it is in the same page.

use super::machine::{
    Alu, Assembler, ByteVector, Condition, IndexedAddress, Label, Lanes, MemoryWidth, Reg,
    RegisterWidth, ScanDirection, ShiftDirection, StringMove,
};
use crate::features::Level;
use barb::{ByteRun, ByteSet};
use faun_machine::ir::block::{Block, BlockKind, Match, Overlap};

/// Below this, a run is copied by vectors rather than by `rep movsb`.
const STRING_BYTES: i32 = 256;

/// The two pieces of a short run, reading `rsi` for a copy and the
/// repeated byte in `r8` for a fill.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Copied,
    Filled,
}

pub(crate) fn emit(asm: &mut Assembler, block: Block, level: Level) {
    if let BlockKind::Find(matching) = block.kind {
        let lanes = if level >= Level::V3 {
            Lanes::ThirtyTwo
        } else {
            Lanes::Sixteen
        };
        find(asm, matching, lanes);
        return;
    }
    if block.kind == BlockKind::Copy(Overlap::DisjointShort) {
        let done = asm.label();
        short(asm, Source::Copied, done);
        asm.bind(done);
        return;
    }
    let source = match block.kind {
        BlockKind::Copy(_) => Source::Copied,
        BlockKind::Fill => {
            asm.alu_immediate(Alu::And, Reg::Rax, 0xff, 32);
            asm.mov_imm64(Reg::R8, u64::MAX / 0xff);
            asm.multiply(Reg::R8, Reg::Rax);
            Source::Filled
        }
        BlockKind::Difference | BlockKind::Equal | BlockKind::Find(_) | BlockKind::Remainder(_) => {
            unreachable!("preparation writes out comparisons")
        }
    };
    let (done, above) = (asm.label(), asm.label());
    asm.alu_immediate(Alu::Compare, Reg::Rcx, 16, 64);
    asm.jump_if(Condition::Above, above);
    short(asm, source, done);
    asm.bind(above);
    long(asm, source, done);
    asm.bind(done);
}

/// At most 16 bytes.
fn short(asm: &mut Assembler, source: Source, done: Label) {
    let (below_eight, below_four) = (asm.label(), asm.label());
    asm.alu_immediate(Alu::Compare, Reg::Rcx, 8, 64);
    asm.jump_if(Condition::Below, below_eight);
    ends(asm, source, MemoryWidth::Word, 8);
    asm.jump(done);
    asm.bind(below_eight);
    asm.alu_immediate(Alu::Compare, Reg::Rcx, 4, 64);
    asm.jump_if(Condition::Below, below_four);
    ends(asm, source, MemoryWidth::Bits32, 4);
    asm.jump(done);
    asm.bind(below_four);
    asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    asm.jump_if(Condition::Equal, done);
    // One, two or three bytes: the first, the middle and the last cover them.
    asm.mov_reg(Reg::R10, Reg::Rcx, RegisterWidth::Word);
    asm.shift(ShiftDirection::Right, Reg::R10, 1, 64);
    let byte = MemoryWidth::Byte;
    if source == Source::Copied {
        asm.load(byte, Reg::R8, Reg::Rsi, 0);
        asm.load_indexed(byte, Reg::R9, at(Reg::Rsi, Reg::Rcx), -1);
        asm.load_indexed(byte, Reg::R11, at(Reg::Rsi, Reg::R10), 0);
    }
    let [first, last, middle] = match source {
        Source::Copied => [Reg::R8, Reg::R9, Reg::R11],
        Source::Filled => [Reg::R8; 3],
    };
    asm.store(byte, first, Reg::Rdi, 0);
    asm.store_indexed(byte, last, at(Reg::Rdi, Reg::Rcx), -1);
    asm.store_indexed(byte, middle, at(Reg::Rdi, Reg::R10), 0);
    asm.jump(done);
}

/// The first and the last `bytes` of a run between `bytes` and twice that.
fn ends(asm: &mut Assembler, source: Source, width: MemoryWidth, bytes: i32) {
    let (first, last) = match source {
        Source::Copied => {
            asm.load(width, Reg::R8, Reg::Rsi, 0);
            asm.load_indexed(width, Reg::R9, at(Reg::Rsi, Reg::Rcx), -bytes);
            (Reg::R8, Reg::R9)
        }
        Source::Filled => (Reg::R8, Reg::R8),
    };
    asm.store(width, first, Reg::Rdi, 0);
    asm.store_indexed(width, last, at(Reg::Rdi, Reg::Rcx), -bytes);
}

/// The vectors a run of more than 16 bytes goes through: a piece of it, and
/// its last piece.
pub(crate) const RUN_VECTORS: [Reg; 2] = [Reg::Xmm14, Reg::Xmm15];

/// More than 16 bytes.
fn long(asm: &mut Assembler, source: Source, done: Label) {
    let string = asm.label();
    asm.alu_immediate(Alu::Compare, Reg::Rcx, STRING_BYTES, 64);
    asm.jump_if(Condition::NotBelow, string);
    vectors(asm, source);
    asm.jump(done);
    asm.bind(string);
    asm.repeat_string(match source {
        Source::Copied => StringMove::Copy,
        Source::Filled => StringMove::Fill,
    });
}

/// A run of more than 16 bytes, a vector at a time and then its last one.
fn vectors(asm: &mut Assembler, source: Source) {
    let next = asm.label();
    let lanes = Lanes::Sixteen;
    let width = lanes.bytes();
    let load = |asm: &mut Assembler, dst, base| {
        let aligned = false;
        asm.bytes(ByteVector::Load { dst, base, aligned }, lanes);
    };
    let store = |asm: &mut Assembler, src, base| {
        asm.bytes(ByteVector::Store { src, base }, lanes);
    };
    let [piece, last] = match source {
        Source::Copied => {
            asm.add3(Reg::R11, Reg::Rsi, Some(Reg::Rcx), -width);
            load(asm, RUN_VECTORS[1], Reg::R11);
            RUN_VECTORS
        }
        Source::Filled => {
            let dst = RUN_VECTORS[0];
            asm.bytes(ByteVector::Broadcast { dst, src: Reg::Rax }, lanes);
            [dst; 2]
        }
    };
    asm.add3(Reg::R9, Reg::Rdi, Some(Reg::Rcx), -width);
    asm.bind(next);
    if source == Source::Copied {
        load(asm, piece, Reg::Rsi);
        asm.alu_immediate(Alu::Add, Reg::Rsi, width, 64);
    }
    store(asm, piece, Reg::Rdi);
    asm.alu_immediate(Alu::Add, Reg::Rdi, width, 64);
    asm.alu(Alu::Compare, Reg::Rdi, Reg::R9, 64);
    asm.jump_if(Condition::Below, next);
    store(asm, last, Reg::R9);
}

/// The bytes of the smallest page an x86-64 system maps.
const PAGE: i32 = 4096;

/// The registers of a search, besides its operands and its result.
pub(crate) const fn find_scratch(matching: Match) -> &'static [Reg] {
    const SCRATCH: [Reg; 13] = [
        Reg::Rcx,
        Reg::R8,
        Reg::Xmm0,
        Reg::Xmm1,
        Reg::Xmm2,
        Reg::Xmm3,
        Reg::Xmm4,
        Reg::Xmm5,
        Reg::Xmm6,
        Reg::Xmm7,
        Reg::Xmm8,
        Reg::Xmm9,
        Reg::Xmm10,
    ];
    match matching {
        Match::Equal | Match::Above => SCRATCH.split_at(5).0,
        Match::Pair => SCRATCH.split_at(6).0,
        Match::Among(_) => &SCRATCH,
    }
}

/// The bounds a search among runs of bytes compares with, each in every
/// byte of a register: one of a run that is one byte or ends the range.
const BOUNDS: [Reg; 8] = [
    Reg::Xmm3,
    Reg::Xmm4,
    Reg::Xmm5,
    Reg::Xmm6,
    Reg::Xmm7,
    Reg::Xmm8,
    Reg::Xmm9,
    Reg::Xmm10,
];

/// The index in `rax` of the first byte from `rdi` that matches `dl`, or
/// `rsi` where none of the `rsi` bytes does. `rcx` holds the index of the
/// vector after the one at `r8`.
fn find(asm: &mut Assembler, matching: Match, lanes: Lanes) {
    let [
        empty,
        aligned,
        next,
        scan,
        found,
        first,
        missed,
        clamp,
        left,
    ] = [(); 9].map(|()| asm.label());
    asm.mov_reg(Reg::Rax, Reg::Rsi, RegisterWidth::Word);
    asm.alu(Alu::Test, Reg::Rsi, Reg::Rsi, 64);
    asm.jump_if(Condition::Equal, empty);
    if matching == Match::Pair {
        // No pair begins at the last byte of the run.
        asm.alu_immediate(Alu::Compare, Reg::Rsi, 1, 64);
        asm.jump_if(Condition::Equal, empty);
        asm.alu_immediate(Alu::Add, Reg::Rdi, 1, 64);
        asm.alu_immediate(Alu::Subtract, Reg::Rsi, 1, 64);
    }
    broadcast_key(asm, matching, lanes);
    first_vector(asm, matching, lanes, aligned, next, first);
    asm.bind(next);
    later_vectors(asm, matching, lanes, scan, found, missed);
    asm.bind(missed);
    asm.mov_reg(Reg::Rax, Reg::Rsi, RegisterWidth::Word);
    asm.jump(left);
    match_index(asm, found, first, clamp);
    asm.bind(left);
    if lanes == Lanes::ThirtyTwo {
        asm.bytes(ByteVector::ZeroUpper, lanes);
    }
    if matching == Match::Pair {
        asm.alu(Alu::Compare, Reg::Rax, Reg::Rsi, 64);
        asm.add3(Reg::Rsi, Reg::Rsi, None, 1);
        asm.add3(Reg::Rdi, Reg::Rdi, None, -1);
        asm.move_if(Condition::Equal, Reg::Rax, Reg::Rsi);
    }
    asm.bind(empty);
}

/// The register that repeats the first byte of a pair.
const FIRST: Reg = Reg::Xmm2;

/// Every byte of `xmm1` set to the byte a search's bytes are compared
/// with: `dl` itself, or for [`Match::Above`] `dl + 1`, since a byte is
/// above `dl` where it is at least `dl + 1`: where the larger of the two is
/// the byte itself.
fn broadcast_key(asm: &mut Assembler, matching: Match, lanes: Lanes) {
    let key = match matching {
        Match::Among(set) => {
            for (dst, bound) in BOUNDS.into_iter().zip(bounds(&set)) {
                asm.mov_imm32(Reg::Rcx, bound.into());
                let src = Reg::Rcx;
                asm.bytes(ByteVector::Broadcast { dst, src }, lanes);
            }
            return;
        }
        Match::Equal => Reg::Rdx,
        Match::Pair => {
            let (dst, src) = (FIRST, Reg::Rdx);
            asm.bytes(ByteVector::Broadcast { dst, src }, lanes);
            asm.mov_reg(Reg::Rcx, Reg::Rdx, RegisterWidth::Low32);
            asm.shift(ShiftDirection::Right, Reg::Rcx, 8, 32);
            Reg::Rcx
        }
        Match::Above => {
            asm.add3(Reg::Rcx, Reg::Rdx, None, 1);
            Reg::Rcx
        }
    };
    asm.bytes(
        ByteVector::Broadcast {
            dst: Reg::Xmm1,
            src: key,
        },
        lanes,
    );
}

/// The search's first vector: from the run's start where that vector ends
/// in the start's page, reading no other page, and otherwise from the
/// multiple of its width below, with the bytes before the run shifted out
/// of its mask. Goes to `first` with the mask in `eax` on a match, and
/// otherwise to `next` with `r8` at the vector's aligned start. Its bytes
/// past the run are clamped away later.
fn first_vector(
    asm: &mut Assembler,
    matching: Match,
    lanes: Lanes,
    aligned: Label,
    next: Label,
    first: Label,
) {
    let width = lanes.bytes();
    asm.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Low32);
    asm.alu_immediate(Alu::And, Reg::Rcx, PAGE - 1, 32);
    asm.alu_immediate(Alu::Compare, Reg::Rcx, PAGE - width, 32);
    asm.jump_if(Condition::Above, aligned);
    matches(asm, matching, lanes, Reg::Rdi, false);
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
    asm.jump_if(Condition::NotEqual, first);
    asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    asm.alu_immediate(Alu::And, Reg::R8, -width, 64);
    asm.jump(next);
    asm.bind(aligned);
    asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    asm.alu_immediate(Alu::And, Reg::R8, -width, 64);
    asm.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Low32);
    asm.alu_immediate(Alu::And, Reg::Rcx, width - 1, 32);
    matches(asm, matching, lanes, Reg::R8, true);
    asm.shift_by_count(ShiftDirection::Right, Reg::Rax);
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
    asm.jump_if(Condition::NotEqual, first);
}

/// The aligned vectors after the one at `r8` that start within the run,
/// going to `found` with the mask in `eax` and the vector's index in `rcx`
/// on a match, and to `missed` when none matches.
fn later_vectors(
    asm: &mut Assembler,
    matching: Match,
    lanes: Lanes,
    scan: Label,
    found: Label,
    missed: Label,
) {
    let width = lanes.bytes();
    asm.add3(Reg::Rcx, Reg::R8, None, width);
    asm.alu(Alu::Subtract, Reg::Rcx, Reg::Rdi, 64);
    asm.alu(Alu::Compare, Reg::Rcx, Reg::Rsi, 64);
    asm.jump_if(Condition::NotBelow, missed);
    asm.bind(scan);
    asm.alu_immediate(Alu::Add, Reg::R8, width, 64);
    matches(asm, matching, lanes, Reg::R8, true);
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
    asm.jump_if(Condition::NotEqual, found);
    asm.alu_immediate(Alu::Add, Reg::Rcx, width, 64);
    asm.alu(Alu::Compare, Reg::Rcx, Reg::Rsi, 64);
    asm.jump_if(Condition::Below, scan);
}

/// The index in `rax` of the lowest match in the mask in `eax`: from
/// `found`, one of a later vector, which adds its index in `rcx`, and
/// from `first`, one of the first. Either is clamped to the run's length.
fn match_index(asm: &mut Assembler, found: Label, first: Label, clamp: Label) {
    asm.bind(found);
    asm.bit_scan(
        ScanDirection::Forward,
        Reg::Rax,
        Reg::Rax,
        RegisterWidth::Low32,
    );
    asm.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
    asm.jump(clamp);
    asm.bind(first);
    asm.bit_scan(
        ScanDirection::Forward,
        Reg::Rax,
        Reg::Rax,
        RegisterWidth::Low32,
    );
    asm.bind(clamp);
    asm.alu(Alu::Compare, Reg::Rax, Reg::Rsi, 64);
    asm.move_if(Condition::Above, Reg::Rax, Reg::Rsi);
}

/// The mask in `eax` of the bytes at `base` that match the key in `xmm1`.
fn matches(asm: &mut Assembler, matching: Match, lanes: Lanes, base: Reg, aligned: bool) {
    let (loaded, key) = (Reg::Xmm0, Reg::Xmm1);
    asm.bytes(
        ByteVector::Load {
            dst: loaded,
            base,
            aligned,
        },
        lanes,
    );
    let src = match matching {
        Match::Equal => {
            asm.bytes(equal_bytes(loaded, loaded, key), lanes);
            loaded
        }
        Match::Above => {
            let larger = larger(asm, lanes, loaded);
            asm.bytes(equal_bytes(loaded, loaded, larger), lanes);
            loaded
        }
        Match::Pair => {
            let (before, start) = (Reg::Xmm3, Reg::Rax);
            asm.add3(start, base, None, -1);
            asm.bytes(
                ByteVector::Load {
                    dst: before,
                    base: start,
                    aligned: false,
                },
                lanes,
            );
            asm.bytes(equal_bytes(loaded, loaded, key), lanes);
            asm.bytes(equal_bytes(before, before, FIRST), lanes);
            let (dst, left, right) = (loaded, loaded, before);
            asm.bytes(ByteVector::Min { dst, left, right }, lanes);
            loaded
        }
        Match::Among(set) => among(asm, &set, lanes, loaded),
    };
    let dst = Reg::Rax;
    asm.bytes(ByteVector::MoveMask { dst, src }, lanes);
}

/// The bounds of each run in turn, as [`within`] reads them.
fn bounds(set: &ByteSet) -> impl Iterator<Item = u8> + '_ {
    set.runs().iter().flat_map(|run| {
        let is_one = run.low == run.high;
        let low = (is_one || run.low > 0).then_some(run.low);
        let high = (!is_one && run.high < u8::MAX).then_some(run.high);
        low.into_iter().chain(high)
    })
}

/// `xmm1`, each byte all ones where `loaded` has one of `set`.
fn among(asm: &mut Assembler, set: &ByteSet, lanes: Lanes, loaded: Reg) -> Reg {
    let (found, next) = (Reg::Xmm1, Reg::Xmm2);
    let mut bounds = BOUNDS.into_iter();
    for (at, &run) in set.runs().iter().enumerate() {
        let to = if at == 0 { found } else { next };
        within(asm, run, lanes, [loaded, to], &mut bounds);
        if at > 0 {
            let (dst, left, right) = (found, found, next);
            asm.bytes(ByteVector::Or { dst, left, right }, lanes);
        }
    }
    found
}

/// `dst`, each byte all ones where `loaded` has one of `run`: where holding
/// it to the run's bounds, the next of `bounds`, leaves it as it is.
fn within(
    asm: &mut Assembler,
    run: ByteRun,
    lanes: Lanes,
    [loaded, dst]: [Reg; 2],
    bounds: &mut impl Iterator<Item = Reg>,
) {
    let mut bound = || bounds.next().expect("a register for each bound");
    let mut left = loaded;
    let mut write = |op: fn(Reg, Reg, Reg) -> ByteVector, right| {
        if lanes == Lanes::Sixteen && left != dst {
            asm.bytes(ByteVector::Copy { dst, src: left }, lanes);
            left = dst;
        }
        asm.bytes(op(dst, left, right), lanes);
        left = dst;
    };
    if run.low == run.high {
        write(equal_bytes, bound());
        return;
    }
    if run.low > 0 {
        write(
            |dst, left, right| ByteVector::Max { dst, left, right },
            bound(),
        );
    }
    if run.high < u8::MAX {
        write(
            |dst, left, right| ByteVector::Min { dst, left, right },
            bound(),
        );
    }
    write(equal_bytes, loaded);
}

const fn equal_bytes(dst: Reg, left: Reg, right: Reg) -> ByteVector {
    ByteVector::Equal { dst, left, right }
}

/// `xmm2`, set to the larger of each byte of `loaded` and of the key in
/// `xmm1`. Without three operands, the key is copied there first.
fn larger(asm: &mut Assembler, lanes: Lanes, loaded: Reg) -> Reg {
    let (key, larger) = (Reg::Xmm1, Reg::Xmm2);
    let left = if lanes == Lanes::Sixteen {
        asm.bytes(
            ByteVector::Copy {
                dst: larger,
                src: key,
            },
            lanes,
        );
        larger
    } else {
        key
    };
    asm.bytes(
        ByteVector::Max {
            dst: larger,
            left,
            right: loaded,
        },
        lanes,
    );
    larger
}

const fn at(base: Reg, index: Reg) -> IndexedAddress {
    IndexedAddress {
        base,
        index,
        scale: 0,
    }
}
