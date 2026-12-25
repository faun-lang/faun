//! Cyclic redundancy checks with carryless products.
//!
//! This is the folding of "Fast CRC Computation for Generic Polynomials Using
//! PCLMULQDQ Instruction" (Gopal and others, Intel, 2009), with the lowest bit
//! of each byte first.
//!
//! A vector of 16 bytes is a polynomial of 128 bits. Bytes that come `n` bits
//! later leave the same remainder if the vector is replaced by its two halves
//! times `x^(n + 64)` and `x^n`, each reduced, and added to them. While 64
//! bytes are left, four vectors move ahead 512 bits at a time, which gives the
//! products time to finish. The four then become one, which moves ahead 128
//! bits at a time.
//!
//! A register times `x^64` takes two products. The first gives the quotient,
//! and the second the remainder. This ends the folding, and takes a word at a
//! time when fewer than 64 bytes are left.
//!
//! The start of the run is in `rdi`, its length in `rsi`, a multiple of eight
//! above zero, and the register in `rdx`. The result is in `rax`.

use crate::machine::{
    Alu, Assembler, ByteVector, Condition, Half, Lanes, MemoryWidth, Packed, Reg, RegisterWidth,
};
use faun_machine::ir::polynomial::Polynomial;

/// The registers that this overwrites besides its result.
pub(crate) const SCRATCH: [Reg; 11] = [
    Reg::Rcx,
    START,
    LEFT,
    FOLDED[0],
    FOLDED[1],
    FOLDED[2],
    FOLDED[3],
    BY,
    DIVIDE,
    PRODUCT,
    QUOTIENT,
];

const FOLDED: [Reg; 4] = [Reg::Xmm0, Reg::Xmm1, Reg::Xmm2, Reg::Xmm3];
/// The powers that fold each half of a vector.
const BY: Reg = Reg::Xmm4;
/// The inverse of the divisor, and the divisor without its highest place.
const DIVIDE: Reg = Reg::Xmm5;
const PRODUCT: Reg = Reg::Xmm6;
const QUOTIENT: Reg = Reg::Xmm7;

const START: Reg = Reg::R8;
const LEFT: Reg = Reg::R9;
const REGISTER: Reg = Reg::Rax;

const VECTOR: i32 = 16;
const FOUR: i32 = 4 * VECTOR;

pub(crate) fn emit(asm: &mut Assembler, divisor: Polynomial) {
    let (words, word, done) = (asm.label(), asm.label(), asm.label());
    for (dst, src) in [(START, Reg::Rdi), (LEFT, Reg::Rsi), (REGISTER, Reg::Rdx)] {
        asm.mov_reg(dst, src, RegisterWidth::Word);
    }
    constants(asm, DIVIDE, [divisor.inverse(), divisor.bits() << 1]);
    asm.alu_immediate(Alu::Compare, LEFT, FOUR, 64);
    asm.jump_if(Condition::Below, words);
    vectors(asm, divisor);
    asm.bind(words);
    asm.alu(Alu::Test, LEFT, LEFT, 64);
    asm.jump_if(Condition::Equal, done);
    asm.bind(word);
    asm.load(MemoryWidth::Word, Reg::Rcx, START, 0);
    asm.alu(Alu::Xor, REGISTER, Reg::Rcx, 64);
    past_a_word(asm, divisor);
    asm.alu_immediate(Alu::Add, START, 8, 64);
    asm.alu_immediate(Alu::Subtract, LEFT, 8, 64);
    asm.jump_if(Condition::NotEqual, word);
    asm.bind(done);
}

/// Folds at least 64 bytes until fewer than 16 are left.
fn vectors(asm: &mut Assembler, divisor: Polynomial) {
    let (four, joined, one, last) = (asm.label(), asm.label(), asm.label(), asm.label());
    for (dst, offset) in FOLDED.into_iter().zip((0..).step_by(16)) {
        load(asm, dst, offset);
    }
    asm.mov_reg(PRODUCT, REGISTER, RegisterWidth::Word);
    xor(asm, FOLDED[0], PRODUCT);
    advance(asm, FOUR);
    powers(asm, divisor, 512);
    asm.bind(four);
    asm.alu_immediate(Alu::Compare, LEFT, FOUR, 64);
    asm.jump_if(Condition::Below, joined);
    for (folded, offset) in FOLDED.into_iter().zip((0..).step_by(16)) {
        fold(asm, folded);
        load(asm, PRODUCT, offset);
        xor(asm, folded, PRODUCT);
    }
    advance(asm, FOUR);
    asm.jump(four);
    asm.bind(joined);
    powers(asm, divisor, 128);
    let folded = FOLDED[0];
    for next in &FOLDED[1..] {
        fold(asm, folded);
        xor(asm, folded, *next);
    }
    asm.bind(one);
    asm.alu_immediate(Alu::Compare, LEFT, VECTOR, 64);
    asm.jump_if(Condition::Below, last);
    fold(asm, folded);
    load(asm, PRODUCT, 0);
    xor(asm, folded, PRODUCT);
    advance(asm, VECTOR);
    asm.jump(one);
    asm.bind(last);
    asm.mov_reg(REGISTER, folded, RegisterWidth::Word);
    past_a_word(asm, divisor);
    asm.packed(Packed::SwapWords, folded, folded);
    asm.mov_reg(Reg::Rcx, folded, RegisterWidth::Word);
    asm.alu(Alu::Xor, REGISTER, Reg::Rcx, 64);
    past_a_word(asm, divisor);
}

fn advance(asm: &mut Assembler, bytes: i32) {
    asm.alu_immediate(Alu::Add, START, bytes, 64);
    asm.alu_immediate(Alu::Subtract, LEFT, bytes, 64);
}

/// Multiplies `folded` by the power that [`BY`] is for.
fn fold(asm: &mut Assembler, folded: Reg) {
    copy(asm, PRODUCT, folded);
    multiply(asm, PRODUCT, BY, [Half::Low; 2]);
    multiply(asm, folded, BY, [Half::High; 2]);
    xor(asm, folded, PRODUCT);
}

/// Sets [`BY`] to what moves a vector ahead by `bits`.
///
/// The product of two words with their lowest place first is one place short of
/// 128, so each power is one less.
fn powers(asm: &mut Assembler, divisor: Polynomial, bits: u32) {
    constants(asm, BY, [divisor.power(bits + 63), divisor.power(bits - 1)]);
}

/// Replaces the register by its remainder times `x^64`.
fn past_a_word(asm: &mut Assembler, divisor: Polynomial) {
    asm.mov_reg(PRODUCT, REGISTER, RegisterWidth::Word);
    multiply(asm, PRODUCT, DIVIDE, [Half::Low; 2]);
    // The highest place of a divisor of 64 bits doesn't fit in the constant.
    let is_long = divisor.bits() >> 63 == 1;
    if is_long {
        copy(asm, QUOTIENT, PRODUCT);
    }
    multiply(asm, PRODUCT, DIVIDE, [Half::Low, Half::High]);
    asm.packed(Packed::SwapWords, PRODUCT, PRODUCT);
    if is_long {
        xor(asm, PRODUCT, QUOTIENT);
    }
    asm.mov_reg(REGISTER, PRODUCT, RegisterWidth::Word);
}

/// Sets the two halves of `dst`.
fn constants(asm: &mut Assembler, dst: Reg, [low, high]: [u64; 2]) {
    asm.mov_imm64(Reg::Rcx, high);
    asm.mov_reg(PRODUCT, Reg::Rcx, RegisterWidth::Word);
    asm.packed(Packed::SwapWords, PRODUCT, PRODUCT);
    asm.mov_imm64(Reg::Rcx, low);
    asm.mov_reg(dst, Reg::Rcx, RegisterWidth::Word);
    xor(asm, dst, PRODUCT);
}

fn load(asm: &mut Assembler, dst: Reg, offset: i32) {
    let op = ByteVector::Load {
        dst,
        base: START,
        offset,
        aligned: false,
    };
    asm.bytes(op, Lanes::Sixteen);
}

fn copy(asm: &mut Assembler, dst: Reg, src: Reg) {
    asm.bytes(ByteVector::Copy { dst, src }, Lanes::Sixteen);
}

fn xor(asm: &mut Assembler, dst: Reg, right: Reg) {
    let op = ByteVector::Xor {
        dst,
        left: dst,
        right,
    };
    asm.bytes(op, Lanes::Sixteen);
}

fn multiply(asm: &mut Assembler, dst: Reg, right: Reg, halves: [Half; 2]) {
    let op = ByteVector::CarrylessProduct {
        dst,
        left: dst,
        right,
        halves,
    };
    asm.bytes(op, Lanes::Sixteen);
}
