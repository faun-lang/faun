//! Copies, fills and searches of a run of bytes on x86-64.
//!
//! # Copies and fills
//!
//! The code depends on the length:
//!
//! - Up to 16 bytes, it writes the first and the last 8 bytes, or 4 for a run
//!   of 4 to 7. The two can overlap. Below 4 it writes three single bytes.
//! - Below 256 bytes, it loops over vectors of 16 bytes. The last vector can
//!   overlap the one before it.
//! - For longer runs it uses `rep movsb` or `rep stosb`. They write up to a
//!   cache line in a cycle, but take about 35 cycles to start.
//!
//! The destination of a copy may overlap its source if it starts at or below
//! it.
//!
//! A copy takes its source in `rsi`, its destination in `rdi` and its count in
//! `rcx`. A fill takes its destination in `rdi`, its count in `rcx` and its
//! byte in `rax`. Both overwrite those and `r8` to `r11`, and above 16 bytes
//! also `xmm14` and `xmm15`.
//!
//! # Searches
//!
//! A search compares 32 bytes at a time from x86-64-v3 on, and 16 below. It
//! can read past the end of the run, but never from a page that has no byte of
//! the run, since that page might not be mapped.
//!
//! The first vector starts where the run does, unless it would reach into the
//! next page. Then it starts at the multiple of its width below, and the
//! matches before the run are shifted out. Every later vector starts at a
//! multiple of its width, so it stays in one page. A match past the end of the
//! run counts as none.
//!
//! The first vector could always start at a multiple of its width. But then a
//! short search often needs a second vector. The column-sum benchmark, whose
//! searches stop after 5 to 12 bytes, took about 30% longer that way.
//!
//! A search takes its start in `rdi`, its count in `rsi` and its byte in
//! `rdx`, and returns in `rax`. It overwrites `rcx`, `r8` and `xmm0` to
//! `xmm2`. A search for a set of bytes also overwrites `xmm3` to `xmm10`, and
//! a search for a pair `xmm3`.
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

/// The shortest run that uses `rep movsb` or `rep stosb`.
const STRING_BYTES: i32 = 256;

/// Where the written bytes come from: `rsi` for a copy, and `r8` for a fill,
/// which holds the byte repeated eight times.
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
    if let BlockKind::Remainder(divisor) = block.kind {
        crate::remainders::emit(asm, divisor);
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
            unreachable!("not a copy or a fill")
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

/// Writes at most 16 bytes.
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
    // The first, the middle and the last byte cover one, two or three bytes.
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

/// Writes the first and the last `bytes` of a run that has at most twice as
/// many.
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

/// The vector registers for a run of more than 16 bytes. The second holds the
/// run's last 16 bytes.
pub(crate) const RUN_VECTORS: [Reg; 2] = [Reg::Xmm14, Reg::Xmm15];

/// Writes more than 16 bytes.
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

/// Writes more than 16 bytes, a vector at a time and then the last vector.
fn vectors(asm: &mut Assembler, source: Source) {
    let next = asm.label();
    let lanes = Lanes::Sixteen;
    let width = lanes.bytes();
    let load = |asm: &mut Assembler, dst, base| {
        let aligned = false;
        asm.bytes(
            ByteVector::Load {
                dst,
                base,
                offset: 0,
                aligned,
            },
            lanes,
        );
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

/// The size of the smallest page on x86-64.
const PAGE: i32 = 4096;

/// Returns the registers that an operation with a result overwrites besides that
/// result. It keeps its operands. Returns `None` for a copy or a fill, which
/// have no result.
pub(crate) const fn answer_scratch(kind: BlockKind) -> Option<&'static [Reg]> {
    match kind {
        BlockKind::Find(matching) => Some(find_scratch(matching)),
        BlockKind::Remainder(_) => Some(&crate::remainders::SCRATCH),
        BlockKind::Copy(_) | BlockKind::Fill | BlockKind::Difference | BlockKind::Equal => None,
    }
}

const fn find_scratch(matching: Match) -> &'static [Reg] {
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

/// The registers for the bounds of a search for a set of bytes. Each holds one
/// bound, repeated in every byte.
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

/// Finds the first of the `rsi` bytes at `rdi` that matches `dl`. Leaves its
/// index in `rax`, or `rsi` if there is none.
///
/// Between vectors, `r8` is the address of the one just compared and `rcx` the
/// index of the next.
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

/// Sets every byte of `xmm1` to the byte to compare with. This is `dl`, or
/// `dl + 1` for [`Match::Above`]. For [`Match::Among`], fills the registers of
/// [`BOUNDS`] instead.
///
/// There is no instruction for "above" on unsigned bytes. A byte is above `dl`
/// if the larger of it and `dl + 1` is the byte itself.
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

/// Compares the first vector, which starts where the run does or at the
/// multiple of its width below, as the module's header describes.
///
/// On a match, jumps to `first` with the mask of matches in `eax`. Otherwise
/// continues at `next` with `r8` at the multiple of the vector's width at or below
/// its start. A match can be past the end of the run.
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

/// Compares the vectors after the one at `r8`, up to the end of the run.
///
/// On a match, jumps to `found` with the mask of matches in `eax` and the
/// vector's index in `rcx`. If there is none, jumps to `missed`.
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

/// Sets `rax` to the index of the first match in the mask in `eax`, but at most
/// to the length of the run.
///
/// Code at `found` has a match in a later vector and adds the vector's index
/// in `rcx`. Code at `first` has one in the first vector.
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

/// Compares the vector at `base` with what [`broadcast_key`] prepared. Sets a
/// bit of `eax` for each byte that matches.
fn matches(asm: &mut Assembler, matching: Match, lanes: Lanes, base: Reg, aligned: bool) {
    let (loaded, key) = (Reg::Xmm0, Reg::Xmm1);
    asm.bytes(
        ByteVector::Load {
            dst: loaded,
            base,
            offset: 0,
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
                    offset: 0,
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

/// The bounds of each run of bytes in `set`, in the order in which [`within`]
/// takes them.
fn bounds(set: &ByteSet) -> impl Iterator<Item = u8> + '_ {
    set.runs().iter().flat_map(|run| {
        let is_one = run.low == run.high;
        let low = (is_one || run.low > 0).then_some(run.low);
        let high = (!is_one && run.high < u8::MAX).then_some(run.high);
        low.into_iter().chain(high)
    })
}

/// Sets the bits of each byte of `xmm1` whose byte in `loaded` is in `set`, and
/// clears the others. Returns `xmm1`.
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

/// Sets the bits of each byte of `dst` whose byte in `loaded` is in `run`, and
/// clears the others.
///
/// A byte is in the run if limiting it to the run's bounds doesn't change it.
/// Those are the next in `bounds`.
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

/// Sets each byte of `xmm2` to the larger of those in `loaded` and `xmm1`.
/// Returns `xmm2`.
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
