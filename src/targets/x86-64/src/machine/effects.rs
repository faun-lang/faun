//! What each instruction reads and changes.
//!
//! The folds use this to find the instruction that set a register, and to check
//! that nothing since has changed what it read. For example, `mov ecx, 5` can
//! become part of a later `add rax, rcx` if no instruction between them reads
//! or writes `rcx`.
//!
//! This doesn't list which instructions read the flags or memory, so it does
//! not show that two instructions can change places.

use faun_regalloc::RegSet;

use super::{
    Address, Against, Alu, ByteVector, IndexedAddress, Inst, Memory, Packed, Reg, StringMove, Words,
};

/// What an instruction may read and change.
///
/// The sets can include a register that the instruction leaves alone, but
/// every register that it does read or write is there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Effects {
    /// Every register for a jump, a call or a return, since the code at the
    /// target can read any of them.
    pub(crate) reads: RegSet,
    pub(crate) writes: RegSet,
    pub(crate) changes_flags: bool,
    pub(crate) writes_memory: bool,
}

impl Effects {
    fn new(reads: &[Reg], writes: &[Reg]) -> Self {
        Self {
            reads: RegSet::of(reads),
            writes: RegSet::of(writes),
            changes_flags: false,
            writes_memory: false,
        }
    }

    fn reading(mut self, registers: RegSet) -> Self {
        self.reads |= registers;
        self
    }

    const fn and_flags(mut self) -> Self {
        self.changes_flags = true;
        self
    }

    const fn and_memory(mut self) -> Self {
        self.writes_memory = true;
        self
    }

    /// Whether the instruction may read or write `reg`.
    pub(crate) fn touches(self, reg: Reg) -> bool {
        self.reads.union(self.writes).contains(reg)
    }
}

impl Address {
    pub(super) fn registers(self) -> RegSet {
        let Self { base, index, .. } = self;
        std::iter::once(base).chain(index).collect()
    }
}

impl IndexedAddress {
    fn registers(self) -> RegSet {
        RegSet::of(&[self.base, self.index])
    }
}

impl Memory {
    pub(super) fn registers(self) -> RegSet {
        match self {
            Self::At(address, _) => address.registers(),
            Self::Frame(_) => RegSet::just(Reg::Rsp),
        }
    }
}

/// The vector registers. `vzeroupper` clears their upper halves and keeps the
/// lower ones, so it reads and writes them all.
const VECTORS: RegSet = RegSet::numbered(16, 31);

impl Inst {
    /// This has no `_` arm, so that a new instruction can't be left out.
    #[expect(clippy::too_many_lines, reason = "one arm for each instruction")]
    pub(crate) fn effects(&self) -> Effects {
        let effects = Effects::new;
        match *self {
            Self::Packed { op, dst, src } => op.effects(dst, src),
            Self::Bytes { op, .. } => op.effects(),
            Self::XorSelf { dst } => effects(&[], &[dst]).and_flags(),
            Self::Move { dst, src, .. }
            | Self::Scale { dst, src, .. }
            | Self::Truncate { dst, src, .. } => effects(&[src], &[dst]),
            Self::ExchangeMemory { base, with } => effects(&[base, with], &[with]).and_memory(),
            Self::Exchange { left, right } => effects(&[left, right], &[left, right]),
            Self::PushImmediate(_) => effects(&[Reg::Rsp], &[Reg::Rsp]).and_memory(),
            Self::PushRegister { src } => effects(&[src, Reg::Rsp], &[Reg::Rsp]).and_memory(),
            Self::Pop { dst } => effects(&[Reg::Rsp], &[dst, Reg::Rsp]),
            Self::MoveImmediate32 { dst, .. }
            | Self::MoveSignExtendedImmediate32 { dst, .. }
            | Self::MoveImmediate64 { dst, .. }
            | Self::LoadConstant { dst, .. }
            | Self::LoadDataAddress { dst, .. }
            | Self::LoadThread { dst, .. }
            | Self::SetIf { dst, .. } => effects(&[], &[dst]),
            Self::Load { dst, base, .. } | Self::LoadShared { dst, base } => {
                effects(&[base], &[dst])
            }
            Self::LoadIndexed {
                dst, base, index, ..
            } => effects(&[base, index], &[dst]),
            Self::LoadFrame { dst, .. } => effects(&[Reg::Rsp], &[dst]),
            Self::Store { src, base, .. } => effects(&[src, base], &[]).and_memory(),
            Self::StoreIndexed {
                src, base, index, ..
            } => effects(&[src, base, index], &[]).and_memory(),
            Self::StoreImmediate { base, index, .. } => effects(&[base], &[])
                .reading(index.into_iter().collect())
                .and_memory(),
            Self::StoreFrame { src, .. } => effects(&[src, Reg::Rsp], &[]).and_memory(),
            Self::OpenFrame { .. } | Self::CloseFrame { .. } => {
                effects(&[Reg::Rsp], &[Reg::Rsp]).and_flags()
            }
            Self::CompareMemory {
                memory, against, ..
            } => {
                let register = match against {
                    Against::Left(reg) | Against::Right(reg) => RegSet::just(reg),
                    Against::Immediate(_) => RegSet::EMPTY,
                };
                effects(&[], &[])
                    .reading(memory.registers().union(register))
                    .and_flags()
            }
            // `bswap` leaves the flags alone.
            Self::SwapBytes { dst, .. } => effects(&[dst], &[dst]),
            Self::Narrow { dst, .. } | Self::Shift { dst, .. } | Self::Increment { dst } => {
                effects(&[dst], &[dst]).and_flags()
            }
            Self::TestLowBits { src, .. } => effects(&[src], &[]).and_flags(),
            Self::ShiftByCount { dst, .. } => effects(&[dst, Reg::Rcx], &[dst]).and_flags(),
            Self::ShiftAnywhere {
                dst, src, count, ..
            } => effects(&[src, count], &[dst]),
            Self::RotateLeft { dst, src, by, .. } => {
                let count = if by.is_none() { Reg::Rcx } else { src };
                effects(&[src, count], &[dst]).and_flags()
            }
            Self::PopCount { dst, src, .. } | Self::MultiplyImmediate { dst, src, .. } => {
                effects(&[src], &[dst]).and_flags()
            }
            // With a `src` of zero, a bit scan leaves `dst` as it was.
            Self::Multiply { dst, src } | Self::BitScan { dst, src, .. } => {
                effects(&[dst, src], &[dst]).and_flags()
            }
            Self::Add3 {
                dst, base, index, ..
            } => effects(&[base], &[dst]).reading(index.into_iter().collect()),
            Self::ScaledAdd { dst, address, .. } => {
                effects(&[], &[dst]).reading(address.registers())
            }
            Self::Divide { divisor, .. } => {
                effects(&[Reg::Rax, Reg::Rdx, divisor], &[Reg::Rax, Reg::Rdx]).and_flags()
            }
            Self::MultiplyWide => effects(&[Reg::Rax, Reg::Rcx], &[Reg::Rax, Reg::Rdx]).and_flags(),
            Self::HighProduct { dst, src } => effects(&[Reg::Rdx, src], &[dst]),
            Self::Alu { op, dst, src, .. } => effects(&[dst, src], op.written(&dst)).and_flags(),
            Self::AluImmediate { op, dst, .. } => effects(&[dst], op.written(&dst)).and_flags(),
            // `FloatOfWhole` keeps the upper lanes of `dst`.
            Self::MoveIf { dst, src, .. } | Self::FloatOfWhole { dst, src, .. } => {
                effects(&[dst, src], &[dst])
            }
            Self::FloatCompare { left, right, .. } => effects(&[left, right], &[]).and_flags(),
            Self::FloatCompareConstant { left, .. } => effects(&[left], &[]).and_flags(),
            Self::FloatCompareLoad { left, address, .. } => effects(&[left], &[])
                .reading(address.registers())
                .and_flags(),
            // A fused multiply-add also reads `dst`, and an operation on one
            // operand can keep the upper lanes of `dst`.
            Self::Float {
                dst, left, right, ..
            } => effects(&[dst, left], &[dst]).reading(right.into_iter().collect()),
            Self::FloatWithConstant { dst, left, .. } => effects(&[left], &[dst]),
            Self::FloatLoad {
                dst, left, address, ..
            } => effects(&[left], &[dst]).reading(address.registers()),
            Self::FloatBits {
                dst, left, right, ..
            }
            | Self::FloatMask {
                dst, left, right, ..
            } => effects(&[left, right], &[dst]),
            Self::FloatBlend {
                dst,
                mask,
                then,
                otherwise,
                ..
            } => effects(&[mask, then, otherwise], &[dst]),
            // The kernel returns with the program's own flags, but it's
            // simpler to say that it changes them.
            Self::Syscall => effects(&[], &[Reg::Rax, Reg::Rcx, Reg::R11])
                .reading(RegSet::ALL)
                .and_flags()
                .and_memory(),
            Self::Cpuid => effects(
                &[Reg::Rax, Reg::Rcx],
                &[Reg::Rax, Reg::Rbx, Reg::Rcx, Reg::Rdx],
            ),
            Self::Xgetbv => effects(&[Reg::Rcx], &[Reg::Rax, Reg::Rdx]),
            Self::RepeatString(StringMove::Copy) => {
                let moved = [Reg::Rsi, Reg::Rdi, Reg::Rcx];
                effects(&moved, &moved).and_memory()
            }
            Self::RepeatString(StringMove::Fill) => {
                effects(&[Reg::Rax, Reg::Rdi, Reg::Rcx], &[Reg::Rdi, Reg::Rcx]).and_memory()
            }
            Self::Halt => effects(&[], &[]),
            Self::Call { .. } | Self::CallRegister { .. } => Effects {
                reads: RegSet::ALL,
                writes: RegSet::ALL,
                changes_flags: true,
                writes_memory: true,
            },
            Self::Return => effects(&[], &[Reg::Rsp]).reading(RegSet::ALL),
            Self::Jump { .. } => effects(&[], &[]).reading(RegSet::ALL),
        }
    }
}

impl Alu {
    /// What the operation writes when its left operand is `dst`.
    const fn written(self, dst: &Reg) -> &[Reg] {
        match self {
            Self::Compare | Self::Test => &[],
            Self::Add
            | Self::Subtract
            | Self::AddCarry
            | Self::SubtractBorrow
            | Self::And
            | Self::Or
            | Self::Xor => std::slice::from_ref(dst),
        }
    }
}

impl Packed {
    fn effects(self, dst: Reg, src: Reg) -> Effects {
        let effects = Effects::new;
        match self {
            // The encoder uses `xmm10` to build a mask.
            Self::Positive(_) => effects(&[dst], &[dst, Reg::Xmm10]),
            Self::Expand(_, address, _)
            | Self::LoadFloats(address, _)
            | Self::LoadWide(address, _) => effects(&[], &[dst]).reading(address.registers()),
            // The lower half of each 128-bit lane comes from `dst`.
            Self::EvenFloats(_, address, _) => effects(&[dst], &[dst]).reading(address.registers()),
            Self::FloatMemory(_, address, _) => {
                effects(&[src], &[dst]).reading(address.registers())
            }
            Self::StoreFloats(address, _) => effects(&[dst], &[])
                .reading(address.registers())
                .and_memory(),
            // This packs the lanes of `dst` in place and ends with
            // `vzeroupper`.
            Self::StoreWide(address, _) => Effects {
                reads: address.registers().union(VECTORS),
                writes: VECTORS,
                changes_flags: false,
                writes_memory: true,
            },
            Self::Broadcast(_)
            | Self::BroadcastWords { .. }
            | Self::ShiftLanes { .. }
            | Self::UpperHalf
            | Self::SwapWords
            | Self::Words {
                op: Words::Copy, ..
            } => effects(&[src], &[dst]),
            Self::Float(_, left) | Self::Joined(_, left) => effects(&[left, src], &[dst]),
            Self::ShiftWide(..) | Self::Shift(..) => effects(&[dst], &[dst]),
            Self::Zero | Self::Extend | Self::Pack | Self::Words { .. } => {
                effects(&[dst, src], &[dst])
            }
        }
    }
}

impl ByteVector {
    fn effects(self) -> Effects {
        let effects = Effects::new;
        match self {
            Self::Broadcast { dst, src }
            | Self::Copy { dst, src }
            | Self::MoveMask { dst, src }
            | Self::Load { dst, base: src, .. } => effects(&[src], &[dst]),
            Self::Store { src, base } => effects(&[src, base], &[]).and_memory(),
            Self::Equal { dst, left, right }
            | Self::Max { dst, left, right }
            | Self::Min { dst, left, right }
            | Self::Or { dst, left, right }
            | Self::Xor { dst, left, right }
            | Self::CarrylessProduct {
                dst, left, right, ..
            } => effects(&[left, right], &[dst]),
            Self::ZeroUpper => Effects {
                reads: VECTORS,
                writes: VECTORS,
                changes_flags: false,
                writes_memory: false,
            },
        }
    }
}
