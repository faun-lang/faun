//! Shorter code for an operation, from the instructions before it.
//!
//! Lowering writes one operation at a time. Here `5` has a register of its own
//! until the addition that reads it, which can take it as an immediate:
//!
//! ```text
//! mov ecx, 5            add rax, 5
//! add rax, rcx
//! ```
//!
//! So the addition calls [`Assembler::fold_alu_immediate`] first. It finds the
//! `mov`, removes it, writes `add rax, 5` and returns true. If it returns false,
//! it changed nothing, and lowering writes the usual instruction.
//!
//! Before calling a `fold_` method, the caller checks that nothing else reads
//! the folded register, because the instruction that set it is removed. The
//! method checks that the value is still there and that no jump can land
//! between the two instructions.
//!
//! Other methods shorten the instructions just written, such as
//! [`Assembler::subtract_from_copied`], or report what the flags already show,
//! such as [`Assembler::nonzero_by_flags`].

use faun_regalloc::RegSet;

use super::Assembler;
use crate::machine::{
    Address, Against, Alu, Condition, Inst, Label, Memory, MemoryWidth, Narrowing, Reg,
    RegisterWidth, ShiftDirection,
};

/// How many instructions a fold looks back through. A loop that loads an
/// element and then computes what to multiply it by can have ten instructions
/// between the two.
const REACH: usize = 16;

/// Constants.
impl Assembler {
    /// Writes `dst = dst op constant`, if `src` holds a constant.
    pub(crate) fn fold_alu_immediate(&mut self, op: Alu, dst: Reg, src: Reg, bits: u16) -> bool {
        if dst == src {
            return false;
        }
        let Some(immediate) = self.take_constant(src, bits) else {
            return false;
        };
        if op == Alu::Compare && immediate == 0 {
            // This sets the same flags and is shorter.
            self.alu(Alu::Test, dst, dst, bits);
        } else if op != Alu::Add || !self.add_to_scale(dst, immediate, bits) {
            self.alu_immediate(op, dst, immediate, bits);
        }
        true
    }

    /// Writes `dst = base + constant`, if `src` holds a constant.
    pub(crate) fn fold_sum(&mut self, dst: Reg, base: Reg, src: Reg, bits: u16) -> bool {
        if base == src {
            return false;
        }
        let Some(plus) = self.take_constant(src, bits) else {
            return false;
        };
        self.sum(dst, base, None, plus, bits);
        true
    }

    /// Writes `dst = dst * constant`, if `src` holds a constant.
    pub(crate) fn fold_multiply_immediate(&mut self, dst: Reg, src: Reg, bits: u16) -> bool {
        if dst == src {
            return false;
        }
        let Some(immediate) = self.take_constant(src, bits) else {
            return false;
        };
        let src = self.take_copied(dst).unwrap_or(dst);
        self.push(match immediate {
            3 | 5 | 9 => Inst::Scale {
                dst,
                src,
                times: u8::try_from(immediate).expect("a small multiplier"),
                plus: 0,
                bits,
            },
            _ => Inst::MultiplyImmediate {
                dst,
                src,
                immediate,
                bits,
            },
        });
        true
    }

    /// Stores a constant, if `src` holds one.
    pub(crate) fn fold_store_immediate(
        &mut self,
        width: MemoryWidth,
        src: Reg,
        address: Address,
        displacement: i32,
    ) -> bool {
        if address.registers().contains(src) {
            return false;
        }
        let bits = match width {
            MemoryWidth::Word => 64,
            _ => 32,
        };
        let Some(immediate) = self.take_constant(src, bits) else {
            return false;
        };
        self.store_immediate(width, address, displacement, immediate);
        true
    }

    /// Compares zero with `right`, if `zero` was just set to zero. The flags
    /// are then `NotEqual` where zero is below `right`.
    pub(crate) fn fold_zero_below(&mut self, zero: Reg, right: Reg, bits: u16) -> bool {
        if zero == right || self.last() != Some(Inst::XorSelf { dst: zero }) {
            return false;
        }
        self.remove_last();
        self.alu(Alu::Test, right, right, bits);
        true
    }

    /// Compares `dst` with `src`, if `src` was just set to the number with only
    /// its sign bit set. The flags are then `NotSign` where `dst` is below it.
    pub(crate) fn fold_below_sign_bit(&mut self, dst: Reg, src: Reg, bits: u16) -> bool {
        let sign_bit = match self.last() {
            Some(Inst::MoveImmediate32 { dst, value }) if bits == 32 => {
                dst == src && value == 1 << 31
            }
            Some(Inst::MoveImmediate64 { dst, value }) if bits == 64 => {
                dst == src && value == 1 << 63
            }
            _ => false,
        };
        if !sign_bit || src == dst {
            return false;
        }
        self.remove_last();
        self.alu(Alu::Test, dst, dst, bits);
        true
    }

    /// Removes the load of a float constant into `src` and returns the
    /// constant.
    pub(crate) fn fold_float_constant(&mut self, src: Reg) -> Option<u64> {
        let block = self.code.since_label();
        let at = last_touch(block, src)?;
        let Inst::LoadConstant { value, .. } = block[at] else {
            return None;
        };
        self.remove(at);
        Some(value)
    }

    /// Removes the instructions that set `src` to a constant and returns the
    /// constant, if an operation on `bits` can take it as an immediate.
    fn take_constant(&mut self, src: Reg, bits: u16) -> Option<i32> {
        let block = self.code.since_label();
        let at = last_touch(block, src)?;
        let constant = match block[at] {
            Inst::XorSelf { .. } => 0,
            Inst::MoveSignExtendedImmediate32 { value, .. } => value,
            // The processor extends the sign of an immediate to 64 bits.
            Inst::MoveImmediate32 { value, .. }
                if bits <= 32 || value <= i32::MAX.cast_unsigned() =>
            {
                value.cast_signed()
            }
            Inst::Pop { .. } => {
                let push = at.checked_sub(1)?;
                let Inst::PushImmediate(value) = block[push] else {
                    return None;
                };
                self.remove(at);
                self.remove(push);
                return Some(value.into());
            }
            _ => return None,
        };
        self.remove(at);
        Some(constant)
    }

    /// Adds a constant to the product that the last instruction wrote to
    /// `dst`, if that instruction can also add.
    fn add_to_scale(&mut self, dst: Reg, constant: i32, bits: u16) -> bool {
        if let Some(Inst::Scale {
            dst: product,
            plus,
            bits: scaled,
            ..
        }) = self.last_mut()
            && *product == dst
            && *scaled == bits
            && let Some(sum) = plus.checked_add(constant)
        {
            *plus = sum;
            return true;
        }
        false
    }
}

/// Loads.
impl Assembler {
    /// Removes the load that wrote a float of `bits` to `loaded`, and returns
    /// the address and displacement it read.
    pub(crate) fn fold_float_load(&mut self, loaded: Reg, bits: u16) -> Option<(Address, i32)> {
        let load = Load::find(loaded, self.code.since_label())?;
        let Memory::At(address, displacement) = load.memory else {
            return None;
        };
        let holds_float = match load.width {
            MemoryWidth::Word => true,
            MemoryWidth::Bits32 => bits == 32,
            MemoryWidth::Bits16 | MemoryWidth::Byte => false,
        };
        if !holds_float {
            return None;
        }
        self.remove(load.at);
        Some((address, displacement))
    }

    /// Compares a number in memory with `against`, if a load wrote the number
    /// to `loaded`.
    pub(crate) fn fold_compared_load(&mut self, loaded: Reg, against: Against, bits: u16) -> bool {
        let Some(load) = Load::find(loaded, self.code.since_label()) else {
            return false;
        };
        let Some(width) = load.width_compared(against, bits) else {
            return false;
        };
        self.remove(load.at);
        self.compare_memory(width, load.memory, against);
        true
    }

    /// Replaces the comparison of `loaded` with a constant, if it is the last
    /// instruction, by one that reads the number from memory.
    pub(crate) fn fold_compared_immediate(&mut self, loaded: Reg) -> bool {
        let Some((&compare, before)) = self.code.since_label().split_last() else {
            return false;
        };
        let (immediate, bits) = match compare {
            Inst::Alu {
                op: Alu::Test,
                dst,
                src,
                bits,
            } if dst == loaded && src == loaded => (0, bits),
            Inst::AluImmediate {
                op: Alu::Compare,
                dst,
                immediate,
                bits,
            } if dst == loaded => (immediate, bits),
            _ => return false,
        };
        let against = Against::Immediate(immediate);
        let Some(load) = Load::find(loaded, before) else {
            return false;
        };
        let Some(width) = load.width_compared(against, bits) else {
            return false;
        };
        self.remove_last();
        self.remove(load.at);
        self.compare_memory(width, load.memory, against);
        true
    }
}

/// Copies and narrowing.
impl Assembler {
    /// Clears the bits of `target` from `bits` up.
    pub(crate) fn narrow(&mut self, target: Reg, bits: u16) {
        // An instruction on the low 32 bits clears the rest.
        if bits == 32 {
            self.contents.forget(RegSet::just(target));
            match self.last_mut() {
                Some(
                    Inst::Alu { op, dst, bits, .. } | Inst::AluImmediate { op, dst, bits, .. },
                ) if *dst == target && op.writes_plain_result() => {
                    *bits = 32;
                    return;
                }
                Some(Inst::Add3 { dst, width, .. }) if *dst == target => {
                    *width = RegisterWidth::Low32;
                    return;
                }
                _ => {}
            }
        }
        self.push(Inst::Narrow { dst: target, bits });
    }

    /// Tests the low `bits` of a register that was just copied to `dst`, and
    /// removes the copy. The flags are then `NotEqual` where one of the bits
    /// is set.
    pub(crate) fn test_low_bits_of_copied(&mut self, dst: Reg, bits: u16) -> bool {
        // `test` has a form for the low byte. Eight bits are left to `movzx`.
        if !(1..=7).contains(&bits) {
            return false;
        }
        match self.last() {
            Some(Inst::Move { dst: copy, src, .. }) if copy == dst && !src.is_xmm() => {
                self.remove_last();
                self.push(Inst::TestLowBits { src, bits });
                true
            }
            _ => false,
        }
    }

    pub(crate) fn shift(&mut self, direction: ShiftDirection, dst: Reg, by: u8, bits: u16) {
        if direction == ShiftDirection::Left
            && by == 1
            && let Some(src) = self.take_copied(dst)
        {
            self.sum(dst, src, Some(src), 0, bits);
            return;
        }
        self.push(Inst::Shift {
            direction,
            dst,
            by,
            bits,
        });
    }

    /// Merges a copy to `dst` and the subtraction of a constant from it, if
    /// they are the last two instructions. The result sets no flags.
    pub(crate) fn subtract_from_copied(&mut self, dst: Reg) {
        if let [
            ..,
            Inst::Move {
                dst: copy,
                src,
                width: RegisterWidth::Word,
            },
            Inst::AluImmediate {
                op: Alu::Subtract,
                dst: from,
                immediate,
                bits: 33..,
            },
        ] = *self.code.since_label()
            && copy == dst
            && from == dst
            && !src.is_xmm()
            && let Some(plus) = immediate.checked_neg()
        {
            self.remove_last();
            self.remove_last();
            self.add3(dst, src, None, plus);
        }
    }

    /// Removes a narrowing of the exit status to a byte, since the system
    /// does the same.
    pub(crate) fn omit_redundant_exit_narrow(&mut self) {
        match *self.code.since_label() {
            [
                ..,
                Inst::Narrow {
                    dst: Reg::Rdi,
                    bits: 8,
                },
            ] => self.remove_last(),
            [
                ..,
                Inst::Narrow { dst, bits: 8 },
                Inst::Move {
                    dst: Reg::Rdi,
                    src,
                    width: RegisterWidth::Word,
                },
            ] if dst == src => {
                self.remove_last();
                self.remove_last();
                self.mov_reg(Reg::Rdi, src, RegisterWidth::Low32);
            }
            _ => {}
        }
    }

    /// Removes the last instruction and returns `src`, if the instruction
    /// copied all of the general register `src` to `dst`.
    fn take_copied(&mut self, dst: Reg) -> Option<Reg> {
        match self.last()? {
            Inst::Move {
                dst: copy,
                src,
                width: RegisterWidth::Word,
            } if copy == dst && !src.is_xmm() => {
                self.remove_last();
                Some(src)
            }
            _ => None,
        }
    }
}

/// Flags.
impl Assembler {
    /// The condition that holds where the 64 bits of `reg` are not zero, if the
    /// flags already show it.
    pub(crate) fn nonzero_by_flags(&self, reg: Reg) -> Option<Condition> {
        nonzero_by_flags(self.code.since_label(), reg, 64)
    }

    /// Removes a test of `reg` against itself if the flags already show
    /// whether `reg` is zero. Only `Equal` and `NotEqual` can be used afterwards,
    /// because the other flags can be different.
    pub(crate) fn drop_zero_test(&mut self, reg: Reg, bits: u16) -> bool {
        let Some((&last, before)) = self.code.since_label().split_last() else {
            return false;
        };
        let test = Inst::Alu {
            op: Alu::Test,
            dst: reg,
            src: reg,
            bits,
        };
        let redundant =
            last == test && nonzero_by_flags(before, reg, bits) == Some(Condition::NotEqual);
        if redundant {
            self.remove_last();
        }
        redundant
    }

    /// Removes a condition just written to `reg` and the test of it against
    /// zero. Returns the opposite condition, which holds where `reg` would
    /// have been zero.
    pub(crate) fn fold_test_of_condition(&mut self, reg: Reg) -> Option<Condition> {
        let [
            ..,
            Inst::SetIf { condition, dst },
            Inst::Alu {
                op: Alu::Test,
                dst: left,
                src: right,
                ..
            },
        ] = *self.code.since_label()
        else {
            return None;
        };
        if dst != reg || left != reg || right != reg {
            return None;
        }
        self.remove_last();
        self.remove_last();
        Some(condition.inverse())
    }

    /// Whether the last instruction added `addend` to `sum`. The carry flag
    /// is then set where `sum` is below `addend`, as after a comparison.
    pub(crate) fn is_carry_of_sum(&self, sum: Reg, addend: Reg, bits: u16) -> bool {
        let add = Inst::Alu {
            op: Alu::Add,
            dst: sum,
            src: addend,
            bits,
        };
        sum != addend && self.last() == Some(add)
    }
}

/// Calls.
impl Assembler {
    /// The function that the last instruction calls.
    pub(crate) fn last_call(&self) -> Option<Label> {
        match self.last()? {
            Inst::Call { target } => Some(target),
            _ => None,
        }
    }

    pub(crate) fn remove_last_call(&mut self) {
        debug_assert!(self.last_call().is_some());
        self.remove_last();
    }
}

impl Assembler {
    /// The last instruction, unless a label follows it.
    fn last(&self) -> Option<Inst> {
        self.code.since_label().last().copied()
    }

    /// The last instruction, unless a label follows it. `contents` is not
    /// updated, so a caller that changes the result must forget its register.
    fn last_mut(&mut self) -> Option<&mut Inst> {
        if self.code.since_label().is_empty() {
            return None;
        }
        self.code.insts_mut().last_mut()
    }

    fn remove_last(&mut self) {
        self.remove(self.code.since_label().len() - 1);
    }

    /// Removes the instruction at position `at` after the last label.
    fn remove(&mut self, at: usize) {
        let start = self.code.insts().len() - self.code.since_label().len();
        let removed = self.code.remove(start + at);
        self.contents.forget(removed.effects().writes);
    }
}

/// Finds the last instruction that reads or writes `reg`, among the last
/// [`REACH`]. Nothing after it uses `reg`, so if all it does is set `reg`, it
/// can be removed. The search stops at a jump or a call, which counts as
/// reading every register.
fn last_touch(insts: &[Inst], reg: Reg) -> Option<usize> {
    let recent = insts.len().saturating_sub(REACH)..insts.len();
    recent.rev().find(|&at| insts[at].effects().touches(reg))
}

/// A load that an instruction after `insts` can replace by reading the memory
/// itself.
struct Load {
    /// Its position.
    at: usize,
    width: MemoryWidth,
    /// Where the loaded number is now, after `insts`.
    memory: Memory,
}

impl Load {
    /// Finds the load that wrote `loaded`. It returns `None` if an instruction
    /// since may have changed the memory or its address.
    ///
    /// Adding a constant to a register of the address is fine. After
    /// `mov eax, [rcx]` and `add rcx, 8`, the same number is at `[rcx - 8]`.
    fn find(loaded: Reg, insts: &[Inst]) -> Option<Self> {
        let at = last_touch(insts, loaded)?;
        let (width, memory) = memory_loaded(&insts[at], loaded)?;
        let mut added = Vec::new();
        let mut written = RegSet::EMPTY;
        for inst in &insts[at + 1..] {
            let effects = inst.effects();
            if effects.writes_memory {
                return None;
            }
            match constant_added(inst) {
                Some(sum) => added.push(sum),
                None => written |= effects.writes,
            }
        }
        if written.intersects(memory.registers()) {
            return None;
        }
        let memory = memory.after_adding(&added)?;
        Some(Self { at, width, memory })
    }

    /// The width at which the number in memory can be compared with `against`,
    /// if the result is the same as for the low `bits` of the loaded register.
    ///
    /// A load of 8, 16 or 32 bits clears the rest of the register, so
    /// `against` must have no bits there either.
    fn width_compared(&self, against: Against, bits: u16) -> Option<MemoryWidth> {
        let compared = RegisterWidth::of(bits);
        // The low 32 bits of a word come first in memory.
        let width = match (self.width, compared) {
            (MemoryWidth::Word, RegisterWidth::Low32) => MemoryWidth::Bits32,
            _ => self.width,
        };
        let same = match (width, against) {
            (MemoryWidth::Word, _) => compared == RegisterWidth::Word,
            (MemoryWidth::Bits32, Against::Immediate(immediate)) => {
                compared == RegisterWidth::Low32 || immediate >= 0
            }
            // A 16-bit immediate would be correct, but its prefix changes the
            // length of the instruction, and that is slow to decode.
            (MemoryWidth::Bits16, Against::Immediate(immediate)) => (0..=0x7F).contains(&immediate),
            (MemoryWidth::Byte, Against::Immediate(immediate)) => (0..=0xFF).contains(&immediate),
            (MemoryWidth::Bits32, _) => bits <= 32,
            (MemoryWidth::Bits16, _) => bits <= 16,
            (MemoryWidth::Byte, _) => bits <= 8,
        };
        same.then_some(width)
    }
}

/// Returns what a load into `loaded` read, or `None` for any other
/// instruction.
fn memory_loaded(inst: &Inst, loaded: Reg) -> Option<(MemoryWidth, Memory)> {
    let (dst, width, memory) = match *inst {
        Inst::LoadFrame { dst, slot } => (dst, MemoryWidth::Word, Memory::Frame(slot)),
        Inst::Load {
            width,
            dst,
            base,
            displacement,
        } => {
            let address = Address {
                base,
                index: None,
                scale: 0,
            };
            (dst, width, Memory::At(address, displacement))
        }
        Inst::LoadIndexed {
            width,
            dst,
            base,
            index,
            scale,
            displacement,
        } => {
            let address = Address {
                base,
                index: Some(index),
                scale,
            };
            (dst, width, Memory::At(address, displacement))
        }
        _ => return None,
    };
    (dst == loaded).then_some((width, memory))
}

/// Returns the register and the constant, if all `inst` does is add a constant
/// to a 64-bit register. It may also change the flags.
fn constant_added(inst: &Inst) -> Option<(Reg, i32)> {
    match *inst {
        Inst::AluImmediate {
            op: Alu::Add,
            dst,
            immediate,
            bits: 64,
        } => Some((dst, immediate)),
        Inst::AluImmediate {
            op: Alu::Subtract,
            dst,
            immediate,
            bits: 64,
        } => Some((dst, immediate.checked_neg()?)),
        Inst::Increment { dst } => Some((dst, 1)),
        Inst::Add3 {
            dst,
            base,
            index: None,
            plus,
            width: RegisterWidth::Word,
        } if dst == base => Some((dst, plus)),
        _ => None,
    }
}

/// The condition that holds after `insts` where the low `tested` bits of `reg`
/// are not zero, if the flags show it. If `tested` is under 32, the caller has
/// cleared the rest of the low 32 bits, because no instruction here sets the
/// flags for fewer.
fn nonzero_by_flags(insts: &[Inst], reg: Reg, tested: u16) -> Option<Condition> {
    let changes = |inst: &&Inst| {
        let effects = inst.effects();
        effects.changes_flags || effects.writes.contains(reg)
    };
    // An instruction that wrote 32 bits or fewer cleared the rest of the
    // register. The flags of a 64-bit one don't show whether the low 32 bits
    // are zero.
    let covers = |wrote| wrote <= 32 || tested > 32;
    let shown = match *insts.iter().rev().take(REACH).find(changes)? {
        // It leaves the flags alone, so it was found because it writes `reg`.
        Inst::SetIf { condition, .. } => return Some(condition),
        Inst::Narrow { dst, bits } => dst == reg && Narrowing::of(bits).sets_flags(),
        Inst::Alu { op, dst, bits, .. } | Inst::AluImmediate { op, dst, bits, .. } => {
            dst == reg && op.writes_plain_result() && covers(bits)
        }
        // A shift by zero leaves the flags alone.
        Inst::Shift { dst, by, bits, .. } => dst == reg && by != 0 && covers(bits),
        _ => false,
    };
    shown.then_some(Condition::NotEqual)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::{FrameSlot, IndexedAddress};

    /// The instructions that `write` leaves.
    fn written(write: impl FnOnce(&mut Assembler)) -> Vec<Inst> {
        let mut builder = Assembler::default();
        write(&mut builder);
        builder.finish().unwrap().instructions().to_vec()
    }

    #[test]
    fn the_flags_show_whether_the_last_result_is_zero() {
        use Condition::{Above, NotEqual};
        fn shown(write: impl FnOnce(&mut Assembler)) -> Option<Condition> {
            let mut builder = Assembler::default();
            write(&mut builder);
            builder.nonzero_by_flags(Reg::Rax)
        }
        let (rax, rcx) = (Reg::Rax, Reg::Rcx);
        let right = ShiftDirection::Right;
        assert_eq!(shown(|b| b.alu(Alu::Add, rax, rcx, 64)), Some(NotEqual));
        assert_eq!(shown(|b| b.shift(right, rax, 1, 64)), Some(NotEqual));
        assert_eq!(shown(|b| b.narrow(rax, 5)), Some(NotEqual));
        assert_eq!(shown(|b| b.set_if(Above, rax)), Some(Above));
        // The flags describe another register.
        assert_eq!(shown(|b| b.alu(Alu::Add, rcx, rax, 64)), None);
        assert_eq!(shown(|b| b.shift(right, rcx, 1, 64)), None);
        assert_eq!(shown(|b| b.narrow(rcx, 5)), None);
        // The flags describe a comparison, or are those of before a shift by
        // zero.
        assert_eq!(shown(|b| b.alu(Alu::Compare, rax, rcx, 64)), None);
        assert_eq!(shown(|b| b.shift(right, rax, 0, 64)), None);
        // Another instruction changes the flags, or the register.
        let add = |b: &mut Assembler| b.alu(Alu::Add, rax, rcx, 64);
        let compared = shown(|b| {
            add(b);
            b.alu(Alu::Compare, rcx, rcx, 64);
        });
        assert_eq!(compared, None);
        let replaced = shown(|b| {
            add(b);
            b.mov_imm32(rax, 1);
        });
        assert_eq!(replaced, None);
    }

    #[test]
    fn drops_only_a_test_of_whether_a_number_is_zero() {
        let mut builder = Assembler::default();
        builder.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        builder.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        assert!(!builder.drop_zero_test(Reg::Rax, 64));
        // The flags are `Above`, not `NotEqual`, if this sets `rax` to one.
        builder.set_if(Condition::Above, Reg::Rax);
        builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
        assert!(!builder.drop_zero_test(Reg::Rax, 64));
        assert_eq!(builder.finish().unwrap().instructions().len(), 4);
    }

    #[test]
    fn a_condition_is_tested_only_through_its_own_register() {
        let (rax, rcx) = (Reg::Rax, Reg::Rcx);
        for (dst, left, right) in [(rcx, rax, rax), (rax, rcx, rax), (rax, rax, rcx)] {
            let mut builder = Assembler::default();
            builder.set_if(Condition::Above, dst);
            builder.alu(Alu::Test, left, right, 64);
            assert_eq!(builder.fold_test_of_condition(rax), None);
        }
    }

    #[test]
    fn zero_folds_into_every_operation() {
        let folded = |op| {
            written(|b| {
                b.xor_self(Reg::Rcx);
                assert!(b.fold_alu_immediate(op, Reg::Rax, Reg::Rcx, 64));
            })
        };
        let test = Inst::Alu {
            op: Alu::Test,
            dst: Reg::Rax,
            src: Reg::Rax,
            bits: 64,
        };
        assert_eq!(folded(Alu::Compare), [test]);
        let and = Inst::AluImmediate {
            op: Alu::And,
            dst: Reg::Rax,
            immediate: 0,
            bits: 64,
        };
        assert_eq!(folded(Alu::And), [and]);
    }

    #[test]
    fn a_constant_whose_register_is_read_twice_stays() {
        let rcx = Reg::Rcx;
        let mut builder = Assembler::default();
        builder.mov_imm32(rcx, 5);
        assert!(!builder.fold_sum(Reg::Rax, rcx, rcx, 64));
        assert!(!builder.fold_alu_immediate(Alu::Add, rcx, rcx, 64));
        assert!(!builder.fold_multiply_immediate(rcx, rcx, 64));
        for (base, index) in [(rcx, None), (Reg::Rax, Some(rcx))] {
            let scale = 0;
            let address = Address { base, index, scale };
            assert!(!builder.fold_store_immediate(MemoryWidth::Word, rcx, address, 0));
        }
        assert_eq!(builder.finish().unwrap().instructions().len(), 1);
    }

    #[test]
    fn a_narrowed_address_is_no_longer_known() {
        let mut builder = Assembler::default();
        let data = faun_machine::ir::DataId(0);
        let load = |b: &mut Assembler| b.load_thread_data_address(Reg::Rax, data, 8);
        load(&mut builder);
        load(&mut builder);
        assert_eq!(builder.code.insts().len(), 2);
        builder.narrow(Reg::Rax, 32);
        load(&mut builder);
        assert_eq!(builder.code.insts().len(), 4);
    }

    #[test]
    fn a_word_takes_only_an_immediate_whose_sign_extends_to_it() {
        let stored = |width| {
            let mut builder = Assembler::default();
            builder.mov_imm32(Reg::Rdx, u32::MAX);
            let address = Address {
                base: Reg::Rcx,
                index: None,
                scale: 0,
            };
            builder.fold_store_immediate(width, Reg::Rdx, address, 0)
        };
        assert!(stored(MemoryWidth::Bits32));
        assert!(!stored(MemoryWidth::Word));
    }

    #[test]
    fn a_constant_joins_only_the_product_it_is_added_to() {
        let joined = |dst, bits| {
            let insts = written(|b| {
                b.mov_imm32(Reg::Rcx, 9);
                assert!(b.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 32));
                b.mov_imm32(Reg::Rcx, 100);
                assert!(b.fold_alu_immediate(Alu::Add, dst, Reg::Rcx, bits));
            });
            insts.len() == 1
        };
        assert!(joined(Reg::Rax, 32));
        assert!(!joined(Reg::Rdx, 32));
        assert!(!joined(Reg::Rax, 64));
    }

    #[test]
    fn folds_a_copy_only_from_a_general_register_into_its_own_reader() {
        let copied_from = |src, fold: fn(&mut Assembler)| {
            let insts = written(|b| {
                b.mov_reg(Reg::Rdi, src, RegisterWidth::Word);
                fold(b);
            });
            !insts.iter().any(|inst| matches!(inst, Inst::Move { .. }))
        };
        let folds: [fn(&mut Assembler); 3] = [
            |b| {
                b.test_low_bits_of_copied(Reg::Rdi, 1);
            },
            |b| b.shift(ShiftDirection::Left, Reg::Rdi, 1, 64),
            |b| {
                b.alu_immediate(Alu::Subtract, Reg::Rdi, 1, 64);
                b.subtract_from_copied(Reg::Rdi);
            },
        ];
        for fold in folds {
            assert!(copied_from(Reg::R13, fold));
            assert!(!copied_from(Reg::Xmm3, fold));
        }
        assert!(!copied_from(Reg::R13, |b| {
            b.shift(ShiftDirection::Right, Reg::Rdi, 1, 64);
        }));
        assert!(!copied_from(Reg::R13, |b| {
            b.alu_immediate(Alu::Subtract, Reg::Rsi, 1, 64);
            b.subtract_from_copied(Reg::Rdi);
        }));
    }

    #[test]
    fn a_zero_test_can_reverse_a_condition_only_inside_one_block() {
        for join in [false, true] {
            let mut b = Assembler::default();
            b.set_if(Condition::NotAbove, Reg::Rax);
            if join {
                let label = b.label();
                b.bind(label);
            }
            b.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
            assert_eq!(
                b.fold_test_of_condition(Reg::Rax),
                (!join).then_some(Condition::Above)
            );
            assert_eq!(
                b.finish().unwrap().instructions().len(),
                if join { 2 } else { 0 }
            );
        }
    }

    #[test]
    fn arithmetic_can_write_just_the_low_half() {
        let mut b = Assembler::default();
        b.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        b.narrow(Reg::Rax, 32);
        assert!(b.is_carry_of_sum(Reg::Rax, Reg::Rcx, 32));
        assert!(!b.is_carry_of_sum(Reg::Rax, Reg::Rcx, 64));
        b.alu_immediate(Alu::Xor, Reg::Rcx, -1, 64);
        b.narrow(Reg::Rcx, 32);
        assert!(matches!(
            b.finish().unwrap().instructions(),
            [
                Inst::Alu { bits: 32, .. },
                Inst::AluImmediate {
                    bits: 32,
                    immediate: -1,
                    ..
                }
            ]
        ));
    }

    #[test]
    fn narrowing_keeps_other_inputs_and_carries() {
        let mut b = Assembler::default();
        b.alu(Alu::AddCarry, Reg::Rax, Reg::Rcx, 64);
        b.narrow(Reg::Rax, 32);
        b.alu(Alu::Xor, Reg::Rax, Reg::Rcx, 64);
        b.narrow(Reg::Rcx, 32);
        b.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        let join = b.label();
        b.bind(join);
        b.narrow(Reg::Rax, 32);
        assert_eq!(b.finish().unwrap().instructions().len(), 6);
    }

    #[test]
    fn narrows_a_sum_only_where_it_was_just_made() {
        let narrowed = |dst, bits, labelled: bool| {
            let mut b = Assembler::default();
            b.add3(Reg::Rax, Reg::Rcx, Some(Reg::Rdx), 0);
            if labelled {
                let label = b.label();
                b.bind(label);
            }
            b.narrow(dst, bits);
            b.finish().unwrap().instructions().len() == 1
        };
        assert!(narrowed(Reg::Rax, 32, false));
        assert!(!narrowed(Reg::Rcx, 32, false));
        assert!(!narrowed(Reg::Rax, 16, false));
        assert!(!narrowed(Reg::Rax, 32, true));
    }

    #[test]
    fn omits_redundant_exit_narrow() {
        let kept = written(|b| {
            b.narrow(Reg::Rcx, 8);
            b.mov_reg(Reg::Rdi, Reg::Rax, RegisterWidth::Word);
            b.omit_redundant_exit_narrow();
        });
        assert_eq!(kept.len(), 2);
        for (dst, bits, omitted) in [
            (Reg::Rdi, 8, true),
            (Reg::Rdi, 7, false),
            (Reg::Rax, 8, false),
        ] {
            let mut builder = Assembler::default();
            builder.narrow(dst, bits);
            builder.omit_redundant_exit_narrow();
            assert_eq!(builder.finish().unwrap().instructions().is_empty(), omitted);
        }
        let mut builder = Assembler::default();
        builder.narrow(Reg::Rax, 8);
        builder.mov_reg(Reg::Rdi, Reg::Rax, RegisterWidth::Word);
        builder.omit_redundant_exit_narrow();
        let program = builder.finish().unwrap();
        assert_eq!(
            program.instructions(),
            &[Inst::Move {
                dst: Reg::Rdi,
                src: Reg::Rax,
                width: RegisterWidth::Low32
            }]
        );
    }

    #[test]
    fn a_store_takes_the_place_of_its_constant_unless_a_jump_skips_it() {
        let address = Address {
            base: Reg::Rcx,
            index: None,
            scale: 0,
        };
        for skipped in [false, true] {
            let mut a = Assembler::default();
            let [head, store] = [a.label(), a.label()];
            a.bind(head);
            a.xor_self(Reg::Rdx);
            if skipped {
                a.bind(store);
            }
            let folded = a.fold_store_immediate(MemoryWidth::Byte, Reg::Rdx, address, 24);
            assert_eq!(folded, !skipped);
            assert_eq!(a.code.position(head), Some(0));
            assert_eq!(a.code.insts().len(), 1);
        }
    }

    /// An immediate is sign-extended, so `cmp rax, -1` in 64 bits does not
    /// compare with the zero-extended constant 0xffffffff. In 32 bits it does.
    #[test]
    fn folds_constant_when_immediate_matches() {
        let mut builder = Assembler::default();
        builder.mov_sext_imm32(Reg::Rcx, -4095);
        assert!(builder.fold_alu_immediate(Alu::Compare, Reg::Rax, Reg::Rcx, 64));
        builder.mov_imm32(Reg::Rcx, u32::MAX);
        assert!(!builder.fold_alu_immediate(Alu::Compare, Reg::Rax, Reg::Rcx, 64));
        assert!(builder.fold_alu_immediate(Alu::Compare, Reg::Rax, Reg::Rcx, 32));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::AluImmediate {
                    immediate: -4095,
                    bits: 64,
                    ..
                },
                Inst::AluImmediate {
                    immediate: -1,
                    bits: 32,
                    ..
                },
            ]
        ));
    }

    #[test]
    fn below_the_sign_bit_becomes_test() {
        for (bits, sign_bit) in [(32, 1 << 31), (64, 1 << 63)] {
            let mut builder = Assembler::default();
            builder.materialize_afresh(Reg::Rcx, sign_bit);
            assert!(builder.fold_below_sign_bit(Reg::Rax, Reg::Rcx, bits));
            let test = Inst::Alu {
                op: Alu::Test,
                dst: Reg::Rax,
                src: Reg::Rax,
                bits,
            };
            assert_eq!(builder.finish().unwrap().instructions(), [test]);
        }
        // Another number, and another register than the one compared with.
        let mut builder = Assembler::default();
        builder.materialize_afresh(Reg::Rcx, 1 << 63);
        assert!(!builder.fold_below_sign_bit(Reg::Rax, Reg::Rdx, 64));
        for (number, right) in [
            (1 << 30, Reg::Rcx),
            (1 << 31, Reg::Rdx),
            (1 << 31, Reg::Rax),
        ] {
            let mut builder = Assembler::default();
            let set = if right == Reg::Rax { right } else { Reg::Rcx };
            builder.materialize_afresh(set, number);
            assert!(!builder.fold_below_sign_bit(Reg::Rax, right, 32));
        }
    }

    #[test]
    fn sign_bit_fold_keeps_needed_loads() {
        let mut builder = Assembler::default();
        builder.mov_imm32(Reg::Rcx, 1 << 31);
        assert!(!builder.fold_below_sign_bit(Reg::Rax, Reg::Rcx, 64));
        let compare = builder.label();
        builder.bind(compare);
        assert!(!builder.fold_below_sign_bit(Reg::Rax, Reg::Rcx, 32));
        assert!(matches!(
            builder.finish().unwrap().instructions(),
            [Inst::MoveImmediate32 { .. }]
        ));
    }

    #[test]
    fn zero_below_register_becomes_test() {
        let mut builder = Assembler::default();
        builder.xor_self(Reg::Rax);
        assert!(builder.fold_zero_below(Reg::Rax, Reg::R15, 64));
        builder.xor_self(Reg::Rax);
        assert!(!builder.fold_zero_below(Reg::Rax, Reg::Rax, 64));
        let after = builder.label();
        builder.bind(after);
        assert!(!builder.fold_zero_below(Reg::Rax, Reg::Rcx, 64));
        assert_eq!(
            builder.finish().unwrap().instructions(),
            &[
                Inst::Alu {
                    op: Alu::Test,
                    dst: Reg::R15,
                    src: Reg::R15,
                    bits: 64
                },
                Inst::XorSelf { dst: Reg::Rax },
            ]
        );
    }

    /// The low 32 bits of a sum can be zero when all 64 are not, so a 32-bit
    /// test after a 64-bit `add` stays.
    #[test]
    fn drops_test_of_flags_already_set() {
        let test = |reg, bits| Inst::Alu {
            op: Alu::Test,
            dst: reg,
            src: reg,
            bits,
        };
        let mut builder = Assembler::default();
        builder.alu_immediate(Alu::And, Reg::Rax, 1, 32);
        builder.store_slot(Reg::Rcx, FrameSlot::at(0));
        builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
        assert!(builder.drop_zero_test(Reg::Rax, 64));
        builder.alu_immediate(Alu::Add, Reg::Rdx, 1, 64);
        builder.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 32);
        assert!(!builder.drop_zero_test(Reg::Rdx, 32));
        builder.alu_immediate(Alu::Subtract, Reg::Rsi, 1, 64);
        let at = builder.label();
        builder.bind(at);
        builder.alu(Alu::Test, Reg::Rsi, Reg::Rsi, 64);
        assert!(!builder.drop_zero_test(Reg::Rsi, 64));
        let program = builder.finish().unwrap();
        assert_eq!(program.instructions().len(), 6);
        assert_eq!(program.instructions()[3], test(Reg::Rdx, 32));
        assert_eq!(program.instructions()[5], test(Reg::Rsi, 64));
    }

    /// `addsd` and `lea` leave the flags alone, so a test of `rax` after
    /// `sub eax, 1` can be dropped, unless the `lea` writes `rax`.
    #[test]
    fn drops_test_past_what_leaves_the_flags() {
        for (address, dropped) in [(Reg::Rcx, true), (Reg::Rax, false)] {
            let mut builder = Assembler::default();
            builder.alu_immediate(Alu::Subtract, Reg::Rax, 1, 32);
            builder.push(Inst::Float {
                float: barb::float::Float {
                    format: barb::float::Format::Binary64,
                    operation: barb::float::Operation::Add,
                },
                dst: Reg::Xmm1,
                left: Reg::Xmm1,
                right: Some(Reg::Xmm0),
            });
            builder.push(Inst::Add3 {
                dst: address,
                base: Reg::Rdx,
                index: None,
                plus: 8,
                width: RegisterWidth::Word,
            });
            builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
            assert_eq!(builder.drop_zero_test(Reg::Rax, 32), dropped);
        }
    }

    /// A shift by a constant sets the zero flag for the width it shifts. A
    /// 32-bit test after a 64-bit shift stays.
    #[test]
    fn drops_test_after_shift() {
        let mut builder = Assembler::default();
        builder.shift(ShiftDirection::Right, Reg::Rax, 1, 64);
        assert_eq!(
            builder.nonzero_by_flags(Reg::Rax),
            Some(Condition::NotEqual)
        );
        builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
        assert!(builder.drop_zero_test(Reg::Rax, 64));
        builder.shift(ShiftDirection::Right, Reg::Rcx, 3, 64);
        builder.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 32);
        assert!(!builder.drop_zero_test(Reg::Rcx, 32));
        assert_eq!(builder.finish().unwrap().instructions().len(), 3);
    }

    /// Narrowing to 8, 16 or 32 bits is a move, which leaves the flags alone,
    /// so the test after it stays. Narrowing to another width below 32 is an
    /// `and`, which sets them. Above 32 it is two shifts, whose flags the folds
    /// don't use.
    #[test]
    fn keeps_test_after_narrowing_that_leaves_flags() {
        for bits in 0..=64 {
            let mut builder = Assembler::default();
            builder.alu_immediate(Alu::Add, Reg::Rax, 1, 64);
            builder.push(Inst::Narrow {
                dst: Reg::Rax,
                bits,
            });
            let masked = matches!(bits, 1..=7 | 9..=15 | 17..=31);
            assert_eq!(
                builder.nonzero_by_flags(Reg::Rax),
                masked.then_some(Condition::NotEqual),
                "a branch after narrowing to {bits} bits"
            );
            builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
            assert_eq!(
                builder.drop_zero_test(Reg::Rax, 64),
                masked,
                "a test after narrowing to {bits} bits"
            );
        }
    }

    #[test]
    fn folds_constant_past_unrelated_spill() {
        let mut builder = Assembler::default();
        builder.push_imm8(1);
        builder.pop(Reg::R10);
        builder.store_slot(Reg::R14, FrameSlot::at(2));
        assert!(builder.fold_alu_immediate(Alu::Subtract, Reg::R14, Reg::R10, 64));
        builder.push_imm8(1);
        builder.pop(Reg::R10);
        builder.store_slot(Reg::R10, FrameSlot::at(3));
        assert!(!builder.fold_alu_immediate(Alu::Subtract, Reg::R14, Reg::R10, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::StoreFrame { src: Reg::R14, .. },
                Inst::AluImmediate {
                    op: Alu::Subtract,
                    immediate: 1,
                    ..
                },
                Inst::PushImmediate(1),
                Inst::Pop { dst: Reg::R10 },
                Inst::StoreFrame { src: Reg::R10, .. },
            ]
        ));
    }

    #[test]
    fn folds_a_multiplier_at_loop_entry() {
        let mut builder = Assembler::default();
        let entry = builder.label();
        builder.bind(entry);
        builder.mov_imm32(Reg::Rcx, 52_429);
        builder.mov_reg(Reg::Rax, Reg::Rdx, RegisterWidth::Word);
        assert!(builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert_eq!(program.label_position(entry), 0);
        assert!(matches!(
            program.instructions(),
            [Inst::MultiplyImmediate {
                dst: Reg::Rax,
                src: Reg::Rdx,
                immediate: 52_429,
                ..
            }]
        ));
    }

    #[test]
    fn keeps_a_multiplier_a_jump_can_skip() {
        let mut builder = Assembler::default();
        let multiply = builder.label();
        builder.mov_imm32(Reg::Rcx, 52_429);
        builder.bind(multiply);
        assert!(!builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
    }

    #[test]
    fn multiply_uses_the_register_before_the_copy() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::Rax, Reg::Rdx, RegisterWidth::Word);
        builder.push_imm8(24);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::MultiplyImmediate {
                dst: Reg::Rax,
                src: Reg::Rdx,
                immediate: 24,
                ..
            }]
        ));
    }

    #[test]
    fn multiply_keeps_copy_where_a_jump_can_skip_it() {
        let mut builder = Assembler::default();
        let multiply = builder.label();
        builder.jump_if(Condition::Equal, multiply);
        builder.mov_reg(Reg::Rax, Reg::Rdx, RegisterWidth::Word);
        builder.bind(multiply);
        builder.push_imm8(24);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::Jump { .. },
                Inst::Move { .. },
                Inst::MultiplyImmediate {
                    dst: Reg::Rax,
                    src: Reg::Rax,
                    ..
                }
            ]
        ));
    }

    #[test]
    fn multiply_keeps_a_copy_out_of_an_xmm_register() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::Rsi, Reg::Xmm0, RegisterWidth::Word);
        builder.push_imm8(72);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_multiply_immediate(Reg::Rsi, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::Move {
                    dst: Reg::Rsi,
                    src: Reg::Xmm0,
                    ..
                },
                Inst::MultiplyImmediate {
                    dst: Reg::Rsi,
                    src: Reg::Rsi,
                    immediate: 72,
                    ..
                }
            ]
        ));
    }

    #[test]
    fn word_compare_reads_capacity_through_the_memory_operand() {
        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 16);
        builder.add3(Reg::Rcx, Reg::Rsi, Some(Reg::Rdx), 0);
        assert!(builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rcx), 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::Add3 { dst: Reg::Rcx, .. },
                Inst::CompareMemory {
                    width: MemoryWidth::Word,
                    memory: Memory::At(
                        Address {
                            base: Reg::Rdi,
                            index: None,
                            ..
                        },
                        16
                    ),
                    against: Against::Left(Reg::Rcx),
                }
            ]
        ));
    }

    #[test]
    fn word_compare_keeps_read_if_address_changes() {
        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 16);
        builder.add3(Reg::Rdi, Reg::Rsi, Some(Reg::Rdx), 0);
        assert!(!builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rdi), 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::Load { .. }, Inst::Add3 { .. }]
        ));
    }

    #[test]
    fn float_reads_loaded_operands_where_they_are() {
        let cell = IndexedAddress {
            base: Reg::Rdi,
            index: Reg::R9,
            scale: 3,
        };
        let mut builder = Assembler::default();
        builder.load_indexed(MemoryWidth::Word, Reg::Xmm1, cell, 24);
        builder.add3(Reg::R10, Reg::Rcx, None, 1);
        builder.load(MemoryWidth::Bits32, Reg::Xmm2, Reg::Rax, 8);
        let field = Address {
            base: Reg::Rax,
            index: None,
            scale: 0,
        };
        assert_eq!(builder.fold_float_load(Reg::Xmm2, 32), Some((field, 8)));
        let mul = barb::float::Float {
            format: barb::float::Format::Binary32,
            operation: barb::float::Operation::Mul,
        };
        builder.float_load(mul, Reg::Xmm2, Reg::Xmm0, field, 8);
        // Neither the `lea` nor the multiplication changes `xmm1`, `rdi` or `r9`.
        let cell = Address {
            base: Reg::Rdi,
            index: Some(Reg::R9),
            scale: 3,
        };
        assert_eq!(builder.fold_float_load(Reg::Xmm1, 64), Some((cell, 24)));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::Add3 { .. }, Inst::FloatLoad { .. }]
        ));
    }

    /// A load into `xmm1` from `rdi` indexed by `rsi`, then `between`.
    fn loaded_then(between: impl FnOnce(&mut Assembler)) -> Assembler {
        let cell = IndexedAddress {
            base: Reg::Rdi,
            index: Reg::Rsi,
            scale: 3,
        };
        let mut builder = Assembler::default();
        builder.load_indexed(MemoryWidth::Word, Reg::Xmm1, cell, 0);
        between(&mut builder);
        builder
    }

    #[test]
    fn float_keeps_a_load_whose_memory_or_address_may_change() {
        let kept: [fn(&mut Assembler); 5] = [
            |b| b.store(MemoryWidth::Word, Reg::Xmm0, Reg::Rdx, 0),
            |b| b.store_slot(Reg::Xmm0, FrameSlot::at(0)),
            |b| b.add3(Reg::Rdi, Reg::Rdx, None, 8),
            |b| b.load(MemoryWidth::Word, Reg::Rsi, Reg::Rdx, 0),
            |b| {
                let label = b.label();
                b.bind(label);
            },
        ];
        for between in kept {
            let mut builder = loaded_then(between);
            assert_eq!(builder.fold_float_load(Reg::Xmm1, 64), None);
            assert!(matches!(
                builder.code.insts()[0],
                Inst::LoadIndexed { dst: Reg::Xmm1, .. }
            ));
        }
    }

    #[test]
    fn float_reaches_back_past_constants_added_to_its_address() {
        let mut builder = loaded_then(|b| {
            b.increment(Reg::Rsi);
            b.alu_immediate(Alu::Subtract, Reg::Rdi, 24, 64);
            b.add3(Reg::Rdi, Reg::Rdi, None, 4);
            b.alu_immediate(Alu::Add, Reg::Rax, 1, 32);
        });
        let cell = Address {
            base: Reg::Rdi,
            index: Some(Reg::Rsi),
            scale: 3,
        };
        // `rsi` is 1 higher, times 8, and `rdi` is 20 lower: -8 + 20 = 12.
        assert_eq!(builder.fold_float_load(Reg::Xmm1, 64), Some((cell, 12)));
        let mut narrow = loaded_then(|b| b.alu_immediate(Alu::Add, Reg::Rsi, 1, 32));
        assert_eq!(narrow.fold_float_load(Reg::Xmm1, 64), None);
        let mut far = loaded_then(|b| b.alu_immediate(Alu::Add, Reg::Rsi, i32::MAX, 64));
        assert_eq!(far.fold_float_load(Reg::Xmm1, 64), None);
    }

    #[test]
    fn float_keeps_a_load_something_else_reads_or_that_is_too_narrow() {
        let mut copied = loaded_then(|b| b.mov_reg(Reg::Xmm2, Reg::Xmm1, RegisterWidth::Word));
        assert_eq!(copied.fold_float_load(Reg::Xmm1, 64), None);
        let mut other = loaded_then(|_| {});
        assert_eq!(other.fold_float_load(Reg::Xmm2, 64), None);
        let mut narrow = Assembler::default();
        narrow.load(MemoryWidth::Bits32, Reg::Xmm1, Reg::Rdi, 0);
        assert_eq!(narrow.fold_float_load(Reg::Xmm1, 64), None);
        let mut far = loaded_then(|b| {
            for _ in 0..REACH {
                b.add3(Reg::Rax, Reg::Rax, None, 1);
            }
        });
        assert_eq!(far.fold_float_load(Reg::Xmm1, 64), None);
    }

    #[test]
    fn word_compare_reads_count_through_the_memory_operand() {
        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rcx, Reg::Rdi, 0);
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 8);
        builder.alu_immediate(Alu::Compare, Reg::Rax, 1, 64);
        assert!(!builder.fold_compared_immediate(Reg::Rcx));
        assert!(builder.fold_compared_immediate(Reg::Rax));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::Load { .. },
                Inst::CompareMemory {
                    memory: Memory::At(_, 8),
                    against: Against::Immediate(1),
                    ..
                }
            ]
        ));
    }

    #[test]
    fn a_zero_test_reads_the_number_through_the_memory_operand() {
        let folded = |tested| {
            let mut builder = Assembler::default();
            builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 8);
            builder.alu(Alu::Test, Reg::Rax, tested, 64);
            let folded = builder.fold_compared_immediate(Reg::Rax);
            (folded, builder.finish().unwrap().instructions().len())
        };
        assert_eq!(folded(Reg::Rax), (true, 1));
        assert_eq!(folded(Reg::Rcx), (false, 2));
    }

    #[test]
    fn a_comparison_reads_a_narrow_number_only_against_one_as_narrow() {
        let against = |width, compared, bits| {
            let mut builder = Assembler::default();
            builder.load(width, Reg::Rax, Reg::Rdi, 0);
            builder.fold_compared_load(Reg::Rax, compared, bits)
        };
        let register = Against::Right(Reg::Rcx);
        assert!(against(MemoryWidth::Byte, register, 8));
        assert!(!against(MemoryWidth::Byte, register, 16));
        assert!(against(MemoryWidth::Bits16, register, 16));
        assert!(!against(MemoryWidth::Bits16, register, 32));
        assert!(against(MemoryWidth::Bits16, Against::Immediate(0x7F), 64));
        assert!(!against(MemoryWidth::Bits16, Against::Immediate(0x80), 64));
        assert!(against(MemoryWidth::Bits32, register, 32));
        assert!(!against(MemoryWidth::Bits32, register, 64));
        assert!(against(MemoryWidth::Word, register, 32));
        assert!(against(MemoryWidth::Byte, Against::Immediate(255), 64));
        assert!(!against(MemoryWidth::Byte, Against::Immediate(256), 64));
        assert!(!against(MemoryWidth::Byte, Against::Immediate(-1), 64));
        assert!(against(MemoryWidth::Bits32, Against::Immediate(5), 64));
        assert!(against(MemoryWidth::Bits32, Against::Immediate(-1), 32));
        assert!(!against(MemoryWidth::Bits32, Against::Immediate(-1), 64));
    }

    #[test]
    fn a_comparison_reads_a_spilled_number_from_its_slot() {
        for (bits, width) in [(8, MemoryWidth::Bits32), (64, MemoryWidth::Word)] {
            let mut builder = Assembler::default();
            builder.load_slot(Reg::Rax, FrameSlot::at(2));
            assert!(builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rcx), bits));
            let compare = Inst::CompareMemory {
                width,
                memory: Memory::Frame(FrameSlot::at(2)),
                against: Against::Left(Reg::Rcx),
            };
            assert_eq!(builder.finish().unwrap().instructions(), [compare]);
        }
    }

    /// One thread reads whether a channel is closed, and then what the channel
    /// holds. The comparison must not read the first word after the second.
    #[test]
    fn a_comparison_leaves_a_load_of_a_word_that_another_thread_writes() {
        let folded = |load: fn(&mut Assembler, Reg, Reg)| {
            let mut builder = Assembler::default();
            load(&mut builder, Reg::Rax, Reg::Rdi);
            load(&mut builder, Reg::Rcx, Reg::Rsi);
            builder.fold_compared_load(Reg::Rax, Against::Immediate(0), 64)
        };
        assert!(folded(|b, dst, base| b.load(
            MemoryWidth::Word,
            dst,
            base,
            0
        )));
        assert!(!folded(Assembler::load_shared));
    }

    #[test]
    fn a_comparison_leaves_a_load_that_something_between_reads_or_memory_changes() {
        let loaded = |between: fn(&mut Assembler)| {
            let mut builder = Assembler::default();
            builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 0);
            between(&mut builder);
            builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rcx), 64)
        };
        assert!(loaded(|b| b.load(MemoryWidth::Word, Reg::Rcx, Reg::Rsi, 0)));
        assert!(!loaded(|b| b.load(
            MemoryWidth::Word,
            Reg::Rcx,
            Reg::Rax,
            0
        )));
        assert!(!loaded(|b| b.add3(Reg::Rcx, Reg::Rsi, Some(Reg::Rax), 0)));
        assert!(!loaded(|b| b.add3(Reg::Rax, Reg::Rax, None, 1)));
        assert!(!loaded(|b| b.store(
            MemoryWidth::Word,
            Reg::Rcx,
            Reg::Rdi,
            0
        )));
        assert!(!loaded(|b| {
            let label = b.label();
            b.bind(label);
        }));
    }

    #[test]
    fn tail_rewrite_stops_at_label() {
        let mut builder = Assembler::default();
        builder.push_imm8(5);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_alu_immediate(Alu::Add, Reg::Rax, Reg::Rcx, 64));

        let inside = builder.label();
        builder.push_imm8(5);
        builder.bind(inside);
        builder.pop(Reg::Rcx);
        assert!(!builder.fold_alu_immediate(Alu::Add, Reg::Rax, Reg::Rcx, 64));

        let after = builder.label();
        builder.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        builder.bind(after);
        builder.narrow(Reg::Rax, 32);
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::AluImmediate { immediate: 5, .. },
                Inst::PushImmediate(5),
                Inst::Pop { dst: Reg::Rcx },
                Inst::Alu { bits: 64, .. },
                Inst::Narrow { .. },
            ]
        ));
    }

    /// The copy stays if it wrote another register, if a jump may land after
    /// it, or if the test is of 8 bits or more.
    #[test]
    fn tests_low_bits_in_place_of_a_copy_only_narrowed() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::R9, Reg::Rdx, RegisterWidth::Word);
        assert!(builder.test_low_bits_of_copied(Reg::R9, 1));
        builder.mov_reg(Reg::R9, Reg::Rdx, RegisterWidth::Word);
        assert!(!builder.test_low_bits_of_copied(Reg::R8, 1));
        assert!(!builder.test_low_bits_of_copied(Reg::R9, 8));
        let after = builder.label();
        builder.bind(after);
        assert!(!builder.test_low_bits_of_copied(Reg::R9, 1));
        assert_eq!(
            builder.finish().unwrap().instructions(),
            &[
                Inst::TestLowBits {
                    src: Reg::Rdx,
                    bits: 1
                },
                Inst::Move {
                    dst: Reg::R9,
                    src: Reg::Rdx,
                    width: RegisterWidth::Word
                },
            ]
        );
    }

    /// `mov rdi, r13` and `shl rdi, 1` become one `lea`. A shift of another
    /// register, by 2, or after a label stays.
    #[test]
    fn doubles_a_copy_as_one_address_sum() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        builder.shift(ShiftDirection::Left, Reg::Rdi, 1, 64);
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        builder.shift(ShiftDirection::Left, Reg::Rsi, 1, 64);
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        builder.shift(ShiftDirection::Left, Reg::Rdi, 2, 64);
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        let after = builder.label();
        builder.bind(after);
        builder.shift(ShiftDirection::Left, Reg::Rdi, 1, 64);
        let shifts = builder
            .finish()
            .unwrap()
            .instructions()
            .iter()
            .filter(|inst| matches!(inst, Inst::Shift { .. }))
            .count();
        assert_eq!(shifts, 3);
    }

    /// The constant may be followed by a load of the other operand, but not
    /// by a label.
    #[test]
    fn sums_a_constant_written_before_a_reload() {
        for labelled in [false, true] {
            let mut builder = Assembler::default();
            builder.push_imm8(1);
            builder.pop(Reg::Rax);
            if labelled {
                let after = builder.label();
                builder.bind(after);
            }
            builder.load_slot(Reg::Rdi, FrameSlot::at(3));
            assert_eq!(
                builder.fold_sum(Reg::Rax, Reg::Rdi, Reg::Rax, 64),
                !labelled
            );
        }
    }

    /// `mov rdi, r13` and `sub rdi, 1` become one `lea`. A `sub` from another
    /// register, in 32 bits, or after a label stays.
    #[test]
    fn subtracts_from_a_copy_as_one_address_sum() {
        let subtractions = |from, bits, labelled| {
            let mut builder = Assembler::default();
            builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
            if labelled {
                let after = builder.label();
                builder.bind(after);
            }
            builder.alu_immediate(Alu::Subtract, from, 1, bits);
            builder.subtract_from_copied(from);
            let code = builder.finish().unwrap();
            let insts = code.instructions().iter();
            insts
                .filter(|inst| matches!(inst, Inst::AluImmediate { .. }))
                .count()
        };
        assert_eq!(subtractions(Reg::Rdi, 64, false), 0);
        assert_eq!(subtractions(Reg::Rsi, 64, false), 1);
        assert_eq!(subtractions(Reg::Rdi, 32, false), 1);
        assert_eq!(subtractions(Reg::Rdi, 64, true), 1);
    }

    /// After `add r14, rdi`, the carry flag is set exactly when `r14 < rdi`.
    /// Any other comparison, or one after a label, has to be written.
    #[test]
    fn reads_the_carry_of_a_sum_as_a_comparison() {
        let mut builder = Assembler::default();
        builder.alu(Alu::Add, Reg::R14, Reg::Rdi, 64);
        assert!(builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 64));
        assert!(!builder.is_carry_of_sum(Reg::Rdi, Reg::R14, 64));
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rsi, 64));
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 32));
        builder.alu(Alu::Add, Reg::R14, Reg::R14, 64);
        // A doubled number can carry, but it is never below itself.
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::R14, 64));
        builder.alu(Alu::Add, Reg::R14, Reg::Rdi, 64);
        let after = builder.label();
        builder.bind(after);
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 64));
    }
}
