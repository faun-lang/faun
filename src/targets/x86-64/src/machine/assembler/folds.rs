//! Folds of an instruction into the ones written just before it.

use super::Assembler;
use crate::machine::{
    Address, Against, Alu, Condition, Inst, Label, Memory, MemoryWidth, Narrowing, Reg,
    RegisterWidth, ShiftDirection,
};

impl Assembler {
    pub(crate) fn narrow(&mut self, target: Reg, bits: u16) {
        if !self.code.labelled_from(self.code.insts().len())
            && bits == 32
            && let Some(Inst::Alu { op, dst, bits, .. } | Inst::AluImmediate { op, dst, bits, .. }) =
                self.code.insts_mut().last_mut()
            && *dst == target
            && op.writes_plain_result()
        {
            // A 32-bit result clears the high half. The low half is the same
            // even for an immediate sign-extended to 64 bits.
            *bits = 32;
            return;
        }
        if !self.code.labelled_from(self.code.insts().len())
            && bits == 32
            && let Some(Inst::Add3 { dst, width, .. }) = self.code.insts_mut().last_mut()
            && *dst == target
        {
            *width = RegisterWidth::Low32;
            return;
        }
        self.push(Inst::Narrow { dst: target, bits });
    }

    /// Tests the low `bits` of what `dst` was just copied from, in place of
    /// the copy, for a `dst` nothing reads but the flags. Whether it did:
    /// the flags then say `NotEqual` where those bits are not all zero.
    pub(crate) fn test_low_bits_of_copied(&mut self, dst: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        let Some(&Inst::Move { dst: copy, src, .. }) = self.code.insts().last() else {
            return false;
        };
        if copy != dst || !(1..=7).contains(&bits) || src.is_xmm() || self.code.labelled_from(len) {
            return false;
        }
        self.code.remove(len - 1);
        self.push(Inst::TestLowBits { src, bits });
        true
    }

    pub(crate) fn shift(&mut self, direction: ShiftDirection, dst: Reg, by: u8, bits: u16) {
        if direction == ShiftDirection::Left && by == 1 && bits > 32 && self.double_copied(dst) {
            return;
        }
        self.push(Inst::Shift {
            direction,
            dst,
            by,
            bits,
        });
    }

    /// Doubles what `dst` was just copied from into `dst`, in place of the
    /// copy, as one `lea`. Whether it did.
    fn double_copied(&mut self, dst: Reg) -> bool {
        let Some(src) = self.copied_before(dst, self.code.insts().len()) else {
            return false;
        };
        self.code.remove(self.code.insts().len() - 1);
        self.add3(dst, src, Some(src), 0);
        true
    }

    /// The register the instruction before `end` copied the word in `dst`
    /// from.
    fn copied_before(&self, dst: Reg, end: usize) -> Option<Reg> {
        let Some(&Inst::Move {
            dst: copy,
            src,
            width: RegisterWidth::Word,
        }) = self.code.insts()[..end].last()
        else {
            return None;
        };
        (copy == dst && !src.is_xmm() && !self.code.labelled_from(end)).then_some(src)
    }

    /// Makes a copy into `dst` and the constant just subtracted from it one
    /// `lea`, which sets no flags.
    pub(crate) fn subtract_from_copied(&mut self, dst: Reg) {
        let len = self.code.insts().len();
        if let Some(&Inst::AluImmediate {
            op: Alu::Subtract,
            dst: from,
            immediate,
            bits: 33..,
        }) = self.code.insts().last()
            && from == dst
            && let Some(plus) = immediate.checked_neg()
            && let Some(base) = self.copied_before(dst, len - 1)
        {
            self.code.remove(len - 1);
            self.code.remove(len - 2);
            self.add3(dst, base, None, plus);
        }
    }

    /// Returns whether the constant just written into `src` could be folded
    /// into the multiply as an immediate.
    pub(crate) fn fold_multiply_immediate(&mut self, dst: Reg, src: Reg, bits: u16) -> bool {
        let Some(immediate) = self.remove_written_constant(src, bits) else {
            return false;
        };
        let src = self.multiply_source(dst, bits);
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

    /// A copy immediately before a multiply can feed its source register
    /// directly. A label can also reach the multiply with the copy skipped,
    /// and `imul` cannot read an XMM register, where the allocator may keep
    /// an integer.
    fn multiply_source(&mut self, dst: Reg, bits: u16) -> Reg {
        let insts = self.code.insts();
        let Some(&Inst::Move {
            dst: copied,
            src,
            width,
        }) = insts.last()
        else {
            return dst;
        };
        let at = insts.len() - 1;
        if copied != dst
            || width != RegisterWidth::Word
            || bits <= 32
            || src.is_xmm()
            || self.code.labelled_from(at + 1)
        {
            return dst;
        }
        self.code.remove(at);
        src
    }

    /// Reads a constant just loaded into `src` where it is instead, past
    /// moves and spills of other registers, when `src` is a vector register
    /// the load wrote for this reader alone.
    pub(crate) fn fold_float_constant(&mut self, src: Reg) -> Option<u64> {
        let insts = self.code.insts();
        let past = |inst: &Inst| match *inst {
            Inst::StoreFrame { src: stored, .. } => stored != src,
            Inst::LoadFrame { dst, .. } => dst != src,
            Inst::Move {
                dst, src: moved, ..
            } => dst != src && moved != src,
            _ => false,
        };
        let end = insts.len() - insts.iter().rev().take_while(|inst| past(inst)).count();
        let at = end.checked_sub(1)?;
        if self.code.labelled_from(at) {
            return None;
        }
        let Inst::LoadConstant { dst, value } = insts[at] else {
            return None;
        };
        if dst != src {
            return None;
        }
        self.code.remove(at);
        Some(value)
    }

    /// The load that wrote `loaded`, and what it read, where the next
    /// instruction can read the memory itself. Nothing since the load writes
    /// memory or `loaded`, or reads `loaded`. A register of the address may
    /// only have had a constant added, which the displacement takes back.
    fn load_of(&self, loaded: Reg) -> Option<(usize, MemoryWidth, Memory)> {
        let insts = self.code.insts();
        let mut written = Vec::new();
        let mut added = Vec::new();
        for at in (0..insts.len()).rev().take(LOAD_REACH) {
            if self.code.labelled_from(at + 1) {
                return None;
            }
            if let Inst::LoadFrame { dst, slot } = insts[at]
                && dst == loaded
            {
                return Some((at, MemoryWidth::Word, Memory::Frame(slot)));
            }
            let Some((width, address, displacement)) = loaded_from(&insts[at], loaded) else {
                match constant_added(&insts[at]) {
                    Some((reg, _)) if reg == loaded => return None,
                    Some(sum) => added.push(sum),
                    None => written.push(register_written_only(&insts[at], loaded)?),
                }
                continue;
            };
            let moved = written.contains(&address.base)
                || address.index.is_some_and(|index| written.contains(&index));
            if moved {
                return None;
            }
            let displacement = address.before(&added, displacement)?;
            return Some((at, width, Memory::At(address, displacement)));
        }
        None
    }

    /// Where the load that wrote `loaded`, for the next instruction alone,
    /// read it, once that instruction is to read the memory itself.
    pub(crate) fn fold_float_load(&mut self, loaded: Reg, bits: u16) -> Option<(Address, i32)> {
        let (at, width, memory) = self.load_of(loaded)?;
        // A binary32 operation reads the low half of a word.
        let holds = width == MemoryWidth::Word || (width == MemoryWidth::Bits32 && bits == 32);
        let Memory::At(address, displacement) = memory else {
            return None;
        };
        if !holds {
            return None;
        }
        self.code.remove(at);
        Some((address, displacement))
    }

    /// Compare the number a load wrote to `loaded`, for this comparison
    /// alone, in memory instead.
    pub(crate) fn fold_compared_load(&mut self, loaded: Reg, against: Against, bits: u16) -> bool {
        let Some((at, width, memory)) = self.load_of(loaded) else {
            return false;
        };
        let compared = RegisterWidth::of(bits);
        let width = match (memory, compared) {
            (Memory::Frame(_), RegisterWidth::Low32) => MemoryWidth::Bits32,
            _ => width,
        };
        // A narrower load cleared the bits above it, so what it is compared
        // with must have none there either.
        let holds = match (width, against) {
            (MemoryWidth::Word, _) => compared == RegisterWidth::Word,
            (MemoryWidth::Bits32, Against::Immediate(immediate)) => {
                compared == RegisterWidth::Low32 || immediate >= 0
            }
            // A longer immediate would change the length of the instruction
            // by its prefix, which decodes slowly.
            (MemoryWidth::Bits16, Against::Immediate(immediate)) => (0..=0x7F).contains(&immediate),
            (MemoryWidth::Byte, Against::Immediate(immediate)) => (0..=0xFF).contains(&immediate),
            (MemoryWidth::Bits32, _) => bits <= 32,
            (MemoryWidth::Bits16, _) => bits <= 16,
            (MemoryWidth::Byte, _) => bits <= 8,
        };
        if !holds {
            return false;
        }
        self.code.remove(at);
        self.compare_memory(width, memory, against);
        true
    }

    /// As [`Self::fold_compared_load`], for the comparison with an immediate
    /// just written.
    pub(crate) fn fold_compared_immediate(&mut self, loaded: Reg) -> bool {
        let Some(end) = self.code.insts().len().checked_sub(1) else {
            return false;
        };
        let compare = self.code.insts()[end];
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
        if self.code.labelled_from(end) {
            return false;
        }
        self.code.remove(end);
        let folded = self.fold_compared_load(loaded, Against::Immediate(immediate), bits);
        if !folded {
            self.push(compare);
        }
        folded
    }

    /// The exit keeps only the low byte of the status.
    ///
    /// A narrowing to fewer bits removes more than the exit does, so it stays.
    pub(crate) fn omit_redundant_exit_narrow(&mut self) {
        let len = self.code.insts().len();
        match self.code.insts().get(len.saturating_sub(2)..) {
            Some(
                [
                    Inst::Narrow {
                        dst: narrowed,
                        bits,
                    },
                    Inst::Move {
                        dst: Reg::Rdi,
                        src,
                        width: RegisterWidth::Word,
                    },
                ],
            ) if narrowed == src && *bits == 8 => {
                self.code.remove(len - 2);
                let Some(Inst::Move { width, .. }) = self.code.insts_mut().last_mut() else {
                    unreachable!("the matched exit transfer remains last");
                };
                *width = RegisterWidth::Low32;
            }
            _ if matches!(
                self.code.insts().last(),
                Some(Inst::Narrow {
                    dst: Reg::Rdi,
                    bits: 8
                })
            ) =>
            {
                self.code.remove(len - 1);
            }
            _ => {}
        }
    }

    /// Zero is below a register exactly when the register is not zero.
    ///
    /// After a fold, the flags say `NotEqual` where zero was below.
    pub(crate) fn fold_zero_below(&mut self, zero: Reg, right: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        if self.code.labelled_from(len) {
            return false;
        }
        match self.code.insts().last() {
            Some(&Inst::XorSelf { dst }) if dst == zero && zero != right => {
                self.code.remove(len - 1);
                self.alu(Alu::Test, right, right, bits);
                true
            }
            _ => false,
        }
    }

    /// Whether the instruction just written added `addend` into `sum`, so
    /// the carry says `sum` is below `addend`, as a comparison would.
    pub(crate) fn is_carry_of_sum(&self, sum: Reg, addend: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        matches!(
            self.code.insts().last(),
            Some(&Inst::Alu { op: Alu::Add, dst, src, bits: width })
                if dst == sum && src == addend && dst != src && width == bits
        ) && !self.code.labelled_from(len)
    }

    /// An unsigned word is below its high bit alone when its sign bit is clear.
    ///
    /// The caller checks that the comparison is the only use of the constant.
    pub(crate) fn fold_below_sign_bit(&mut self, dst: Reg, src: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        let Some(last) = self.code.insts().last() else {
            return false;
        };
        let (mask_reg, mask) = match (*last, bits) {
            (Inst::MoveImmediate32 { dst, value }, 32) => (dst, u64::from(value)),
            (Inst::MoveImmediate64 { dst, value }, 64) => (dst, value),
            _ => return false,
        };
        if mask_reg != src || src == dst || mask != 1 << (bits - 1) || self.code.labelled_from(len)
        {
            return false;
        }
        self.code.remove(len - 1);
        self.alu(Alu::Test, dst, dst, bits);
        true
    }

    pub(crate) fn fold_add3(&mut self, dst: Reg, base: Reg, constant: Reg, bits: u16) -> bool {
        if base == constant {
            return false;
        }
        let Some(plus) = self.remove_written_constant(constant, bits) else {
            return false;
        };
        self.sum(dst, base, None, plus, bits);
        true
    }

    pub(crate) fn fold_alu_immediate(&mut self, op: Alu, dst: Reg, src: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        // A test of a register against itself sets the same flags as a
        // comparison with zero and needs no immediate.
        if op == Alu::Compare
            && let Some(&Inst::XorSelf { dst: materialized }) = self.code.insts().last()
            && materialized == src
        {
            self.code.remove(len - 1);
            self.push(Inst::Alu {
                op: Alu::Test,
                dst,
                src: dst,
                bits,
            });
            return true;
        }
        let Some(immediate) = self.remove_written_constant(src, bits) else {
            return false;
        };
        if op == Alu::Add && self.displace_scale(dst, immediate, bits) {
            return true;
        }
        self.push(Inst::AluImmediate {
            op,
            dst,
            immediate,
            bits,
        });
        true
    }

    /// Spills, reloads and moves of other registers may follow the constant,
    /// because an allocator often spills the register an operation is about
    /// to overwrite just before the operation.
    fn remove_written_constant(&mut self, src: Reg, bits: u16) -> Option<i32> {
        let insts = self.code.insts();
        let past = |inst: &Inst| match *inst {
            Inst::StoreFrame { src: stored, .. } => stored != src,
            Inst::LoadFrame { dst, .. } => dst != src,
            Inst::Move {
                dst, src: moved, ..
            } => dst != src && moved != src,
            _ => false,
        };
        let end = insts.len() - insts.iter().rev().take_while(|inst| past(inst)).count();
        let WrittenConstant {
            instructions: written,
            immediate,
        } = written_constant(&insts[..end], src, bits)?;
        // A jump to the first instruction still enters the replacement.
        // A jump into or past the materialization could skip the constant.
        if self.code.labelled_from(end - written + 1) {
            return None;
        }
        for at in (end - written..end).rev() {
            self.code.remove(at);
        }
        Some(immediate)
    }

    /// Storing the constant itself needs one instruction and no register.
    pub(crate) fn fold_store_immediate(
        &mut self,
        width: MemoryWidth,
        src: Reg,
        address: Address,
        displacement: i32,
    ) -> bool {
        let len = self.code.insts().len();
        // A jump to the constant enters the store in its place.
        if self.code.labelled_from(len) || src.is_xmm() {
            return false;
        }
        let bits = match width {
            MemoryWidth::Word => 64,
            _ => 32,
        };
        let immediate = if matches!(self.code.insts().last(), Some(&Inst::XorSelf { dst }) if dst == src)
        {
            self.code.remove(len - 1);
            0
        } else if let Some(immediate) = self.remove_written_constant(src, bits) {
            immediate
        } else {
            return false;
        };
        let Address { base, index, scale } = address;
        self.push(Inst::StoreImmediate {
            width,
            base,
            index,
            scale,
            displacement,
            immediate,
        });
        true
    }

    fn displace_scale(&mut self, dst: Reg, immediate: i32, bits: u16) -> bool {
        let len = self.code.insts().len();
        if len == 0 || self.code.labelled_from(len) {
            return false;
        }
        let Some(Inst::Scale {
            dst: scaled_dst,
            plus,
            bits: scaled,
            ..
        }) = self.code.insts_mut().last_mut()
        else {
            return false;
        };
        let Some(sum) = plus.checked_add(immediate) else {
            return false;
        };
        if *scaled_dst != dst || *scaled != bits {
            return false;
        }
        *plus = sum;
        true
    }

    /// The call counts only where nothing may land after it, so that what
    /// follows always follows the call.
    pub(crate) fn last_call(&self) -> Option<Label> {
        let at = self.code.insts().len().checked_sub(1)?;
        match self.code.insts()[at] {
            Inst::Call { target } if !self.code.labelled_from(at + 1) => Some(target),
            _ => None,
        }
    }

    pub(crate) fn remove_last_call(&mut self) {
        let at = self.code.insts().len() - 1;
        debug_assert!(matches!(self.code.insts()[at], Inst::Call { .. }));
        self.code.remove(at);
    }

    /// The condition the flags already give for the low `bits` of `reg` not
    /// being zero, which a branch reads rather than testing `reg` again.
    pub(crate) fn nonzero_by_flags(&self, reg: Reg, bits: u16) -> Option<Condition> {
        self.nonzero_by_flags_at(self.code.insts().len(), reg, bits)
    }

    fn nonzero_by_flags_at(&self, end: usize, reg: Reg, tested: u16) -> Option<Condition> {
        let at = self.flags_writer(reg, end)?;
        let says_zero = match self.code.insts()[at] {
            Inst::SetIf { condition, .. } => return Some(condition),
            Inst::Narrow { bits, .. } => Narrowing::of(bits).sets_flags(),
            Inst::Alu { op, bits, .. } | Inst::AluImmediate { op, bits, .. } => {
                can_skip_zero_test(op, bits, tested)
            }
            Inst::Shift { by, bits, .. } => shift_sets_zero(by, bits, tested),
            _ => false,
        };
        says_zero.then_some(Condition::NotEqual)
    }

    /// A comparison used only to test its result against zero can branch
    /// on the opposite condition without materializing a boolean.
    pub(crate) fn fold_test_of_condition(&mut self, reg: Reg) -> Option<Condition> {
        let insts = self.code.insts();
        let [
            ..,
            Inst::SetIf { condition, dst },
            Inst::Alu {
                op: Alu::Test,
                dst: left,
                src: right,
                ..
            },
        ] = *insts
        else {
            return None;
        };
        let last = insts.len() - 1;
        if dst != reg || left != reg || right != reg || self.code.labelled_from(last) {
            return None;
        }
        self.code.remove(last);
        self.code.remove(last - 1);
        Some(condition.inverse())
    }

    /// After a drop, only whether `reg` is zero reads the same; the carry
    /// flag differs.
    pub(crate) fn drop_zero_test(&mut self, reg: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        if len == 0
            || self.code.labelled_from(len - 1)
            || self.code.insts()[len - 1]
                != (Inst::Alu {
                    op: Alu::Test,
                    dst: reg,
                    src: reg,
                    bits,
                })
        {
            return false;
        }
        let redundant = self.nonzero_by_flags_at(len - 1, reg, bits) == Some(Condition::NotEqual);
        if redundant {
            self.code.remove(len - 1);
        }
        redundant
    }

    /// The instruction before `end` that wrote `reg`, where nothing since has
    /// changed the flags.
    fn flags_writer(&self, reg: Reg, end: usize) -> Option<usize> {
        let insts = self.code.insts();
        let mut at = end;
        loop {
            at = at.checked_sub(1)?;
            if self.code.labelled_from(at + 1) {
                return None;
            }
            match insts[at] {
                inst if inst.keeps(reg) => {}
                Inst::SetIf { dst, .. }
                | Inst::Narrow { dst, .. }
                | Inst::Alu { dst, .. }
                | Inst::AluImmediate { dst, .. }
                | Inst::Shift { dst, .. }
                    if dst == reg =>
                {
                    return Some(at);
                }
                _ => return None,
            }
        }
    }
}

/// A step at 32 bits or fewer clears the register above them, so a test at
/// any width reads it alike, but the flags of a whole word do not describe
/// its low half.
const fn can_skip_zero_test(op: Alu, wrote: u16, tested: u16) -> bool {
    op.writes_plain_result() && (wrote <= 32 || tested > 32)
}

/// How far back an operation looks for the load of its operand. A
/// loop that loads an element and then computes what to multiply it by has
/// ten instructions between.
const LOAD_REACH: usize = 16;

/// What a load into `loaded` read: how much, and from where.
fn loaded_from(inst: &Inst, loaded: Reg) -> Option<(MemoryWidth, Address, i32)> {
    let (width, dst, base, index, scale, displacement) = match *inst {
        Inst::Load {
            width,
            dst,
            base,
            displacement,
        } => (width, dst, base, None, 0, displacement),
        Inst::LoadIndexed {
            width,
            dst,
            base,
            index,
            scale,
            displacement,
        } => (width, dst, base, Some(index), scale, displacement),
        _ => return None,
    };
    if dst != loaded {
        return None;
    }
    Some((width, Address { base, index, scale }, displacement))
}

/// The register an instruction adds a constant to at word width, and the
/// constant, where it writes nothing else but the flags.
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

/// The one register an instruction writes, where it writes nothing else but
/// the flags: it writes no memory, goes nowhere, and does not read `kept`.
fn register_written_only(inst: &Inst, kept: Reg) -> Option<Reg> {
    let (dst, read) = match *inst {
        Inst::LoadFrame { dst, .. }
        | Inst::LoadConstant { dst, .. }
        | Inst::LoadDataAddress { dst, .. }
        | Inst::XorSelf { dst }
        | Inst::MoveImmediate32 { dst, .. }
        | Inst::MoveSignExtendedImmediate32 { dst, .. }
        | Inst::MoveImmediate64 { dst, .. }
        | Inst::AluImmediate { dst, .. } => (dst, [None, None]),
        Inst::Load { dst, base, .. } => (dst, [Some(base), None]),
        Inst::LoadIndexed {
            dst, base, index, ..
        } => (dst, [Some(base), Some(index)]),
        Inst::Add3 {
            dst, base, index, ..
        } => (dst, [Some(base), index]),
        Inst::ScaledAdd { dst, address, .. } => (dst, [Some(address.base), Some(address.index)]),
        Inst::Move { dst, src, .. } => (dst, [Some(src), None]),
        Inst::Float {
            dst, left, right, ..
        } => (dst, [Some(left), right]),
        Inst::FloatLoad { dst, left, .. } | Inst::FloatWithConstant { dst, left, .. } => {
            (dst, [Some(left), None])
        }
        _ => return None,
    };
    (dst != kept && !read.contains(&Some(kept))).then_some(dst)
}

/// A shift by a constant other than zero sets the zero flag by what it
/// wrote, as an operation of [`can_skip_zero_test`] does; a shift by zero
/// leaves the flags as they were.
const fn shift_sets_zero(by: u8, wrote: u16, tested: u16) -> bool {
    by != 0 && (wrote <= 32 || tested > 32)
}

struct WrittenConstant {
    instructions: usize,
    immediate: i32,
}

impl WrittenConstant {
    const fn new(instructions: usize, immediate: i32) -> Self {
        Self {
            instructions,
            immediate,
        }
    }
}

/// A move counts only where the operation's immediate sign-extends to the
/// value the move wrote.
fn written_constant(insts: &[Inst], src: Reg, bits: u16) -> Option<WrittenConstant> {
    match insts {
        [
            ..,
            Inst::PushImmediate(immediate),
            Inst::Pop { dst: materialized },
        ] if *materialized == src => Some(WrittenConstant::new(2, i32::from(*immediate))),
        [
            ..,
            Inst::MoveSignExtendedImmediate32 {
                dst: materialized,
                value,
            },
        ] if *materialized == src => Some(WrittenConstant::new(1, *value)),
        [
            ..,
            Inst::MoveImmediate32 {
                dst: materialized,
                value,
            },
        ] if *materialized == src && (bits <= 32 || i32::try_from(*value).is_ok()) => {
            Some(WrittenConstant::new(1, value.cast_signed()))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::{FrameSlot, IndexedAddress};

    /// A channel's end reads whether the other is closed and then what it
    /// wrote. Folding the first read into its comparison would swap the two.
    #[test]
    fn shared_load_stays_before_later_loads() {
        let mut builder = Assembler::default();
        builder.load_shared(Reg::Rax, Reg::Rdi);
        builder.load_shared(Reg::Rcx, Reg::Rsi);
        assert!(!builder.fold_compared_load(Reg::Rax, Against::Immediate(0), 64));
        assert_eq!(builder.finish().unwrap().instructions().len(), 2);

        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 0);
        builder.load(MemoryWidth::Word, Reg::Rcx, Reg::Rsi, 0);
        assert!(builder.fold_compared_load(Reg::Rax, Against::Immediate(0), 64));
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

    /// A zero-extended constant folds only where the sign-extended immediate
    /// means the same value.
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

    /// The flags of a whole word's sum do not describe its low half, so the
    /// 32-bit test of it stays.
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

    /// A count taken down before a float is added is still known to be zero
    /// or not after it. An address written over the count is not the count.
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

    /// A shift by a constant has set the flags a test would, as long as the
    /// test reads no more than it wrote.
    #[test]
    fn drops_test_after_shift() {
        let mut builder = Assembler::default();
        builder.shift(ShiftDirection::Right, Reg::Rax, 1, 64);
        assert_eq!(
            builder.nonzero_by_flags(Reg::Rax, 64),
            Some(Condition::NotEqual)
        );
        builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
        assert!(builder.drop_zero_test(Reg::Rax, 64));
        builder.shift(ShiftDirection::Right, Reg::Rcx, 3, 64);
        builder.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 32);
        assert!(!builder.drop_zero_test(Reg::Rcx, 32));
        assert_eq!(builder.finish().unwrap().instructions().len(), 3);
    }

    /// A zero extension to 8 or 16 bits and a move of the low 32 leave the
    /// flags of whatever came before, so the test after one stays and a
    /// branch tests the register; only a narrowing done by an `and` answers.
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
                builder.nonzero_by_flags(Reg::Rax, 64),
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
        // Neither the sum nor the product touches `xmm1` or its address.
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
        // One more at eight bytes each, and a base 20 bytes lower.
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
            for _ in 0..LOAD_REACH {
                b.add3(Reg::Rax, Reg::Rax, None, 1);
            }
        });
        assert_eq!(far.fold_float_load(Reg::Xmm1, 64), None);
    }

    #[test]
    fn word_compare_reads_count_through_the_memory_operand() {
        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 8);
        builder.alu_immediate(Alu::Compare, Reg::Rax, 1, 64);
        assert!(builder.fold_compared_immediate(Reg::Rax));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::CompareMemory {
                memory: Memory::At(_, 8),
                against: Against::Immediate(1),
                ..
            }]
        ));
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
        assert!(!against(MemoryWidth::Byte, register, 32));
        assert!(against(MemoryWidth::Bits32, register, 32));
        assert!(!against(MemoryWidth::Bits32, register, 64));
        assert!(!against(MemoryWidth::Word, register, 32));
        assert!(against(MemoryWidth::Byte, Against::Immediate(255), 64));
        assert!(!against(MemoryWidth::Byte, Against::Immediate(256), 64));
        assert!(!against(MemoryWidth::Byte, Against::Immediate(-1), 64));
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

    /// A copy that was not the last instruction, one of another register,
    /// one a jump may land after, and a width `test` has no short form for
    /// all stay.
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

    /// A copy then a doubling is one `lea`; a doubling of another register,
    /// by more than one place, or after a label stays a shift.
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

    /// A constant is summed in the address though the other operand was
    /// loaded after it, but not where a label comes between.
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
                builder.fold_add3(Reg::Rax, Reg::Rdi, Reg::Rax, 64),
                !labelled
            );
        }
    }

    /// A copy less a constant is one `lea`; a constant subtracted from
    /// another register, in fewer bits, or after a label stays a `sub`.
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

    /// After `add` the carry says whether the sum is below what was added;
    /// a comparison with anything else, or after a label, is still written.
    #[test]
    fn reads_the_carry_of_a_sum_as_a_comparison() {
        let mut builder = Assembler::default();
        builder.alu(Alu::Add, Reg::R14, Reg::Rdi, 64);
        assert!(builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 64));
        assert!(!builder.is_carry_of_sum(Reg::Rdi, Reg::R14, 64));
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rsi, 64));
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 32));
        let after = builder.label();
        builder.bind(after);
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 64));
    }
}
