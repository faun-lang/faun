//! Build system routines directly in the selector's current block.

use super::{Immediate, Machine, Opcode, Selector, append};
use crate::registers::{BlockId, Terminator, VReg};
use barb::index::Range;
use faun_machine::ir::{Offset, Width};

/// What a routine is built with: selection's own instructions, appended
/// where the program calls the routine.
pub struct Routine<'s, 'a, M: Machine> {
    selector: &'s mut Selector<'a, M>,
    block: BlockId,
}

impl<M: Machine> std::fmt::Debug for Routine<'_, '_, M> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Routine")
            .field("block", &self.block)
            .finish_non_exhaustive()
    }
}

impl<'s, 'a, M: Machine> Routine<'s, 'a, M> {
    pub const fn new(selector: &'s mut Selector<'a, M>, block: BlockId) -> Self {
        Self { selector, block }
    }

    /// The block the routine ends in, where selection goes on.
    #[must_use]
    pub const fn block(&self) -> BlockId {
        self.block
    }

    #[must_use]
    pub const fn selector(&self) -> &Selector<'a, M> {
        self.selector
    }

    /// Emit an instruction with no result.
    pub fn effect(&mut self, opcode: Opcode<M::Extra>, operands: &[VReg], immediate: Immediate) {
        self.selector
            .emit_vregs(self.block, opcode, None, operands, immediate);
    }

    pub fn emit(
        &mut self,
        opcode: Opcode<M::Extra>,
        operands: &[VReg],
        immediate: Immediate,
    ) -> VReg {
        self.emit_as(M::WORD_BITS, opcode, operands, immediate)
    }

    pub fn emit_as(
        &mut self,
        bits: u16,
        opcode: Opcode<M::Extra>,
        operands: &[VReg],
        immediate: Immediate,
    ) -> VReg {
        let result = self.selector.temporary(bits);
        self.selector
            .emit_vregs(self.block, opcode, Some(result), operands, immediate);
        result
    }

    /// A word. Each read of a constant is its own, so that each may be
    /// written where it is read, or folded into its reader.
    pub fn word(&mut self, value: u64) -> VReg {
        self.emit(Opcode::Constant, &[], Immediate::Integer(value))
    }

    pub fn binary(&mut self, opcode: Opcode<M::Extra>, left: VReg, right: VReg) -> VReg {
        self.emit(opcode, &[left, right], Immediate::Bits(M::WORD_BITS))
    }

    pub fn add(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Add, left, right)
    }

    pub fn subtract(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Subtract, left, right)
    }

    pub fn multiply(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Multiply, left, right)
    }

    pub fn multiply_by(&mut self, left: VReg, right: u64) -> VReg {
        let right = self.word(right);
        self.multiply(left, right)
    }

    /// The unsigned quotient.
    pub fn divide(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Divide, left, right)
    }

    /// `then` where `condition` is not zero, and `otherwise` where it is.
    pub fn select(&mut self, condition: VReg, then: VReg, otherwise: VReg) -> VReg {
        self.emit(
            Opcode::Select,
            &[condition, then, otherwise],
            Immediate::None,
        )
    }

    const fn memory(width: Width, offset: i32, scale: u8) -> Immediate {
        Immediate::Memory {
            width,
            offset: Offset::Bytes(offset),
            scale,
        }
    }

    fn read(&mut self, width: Width, operands: &[VReg], offset: i32, scale: u8) -> VReg {
        let memory = Self::memory(width, offset, scale);
        self.emit_as(M::routine_load_bits(width), Opcode::Load, operands, memory)
    }

    pub fn load(&mut self, width: Width, address: VReg, offset: i32) -> VReg {
        self.read(width, &[address], offset, 0)
    }

    /// The `width` at `base` plus `index` shifted up by `scale`.
    pub fn load_indexed(&mut self, width: Width, base: VReg, index: VReg, scale: u8) -> VReg {
        self.read(width, &[base, index], 0, scale)
    }

    pub fn store(&mut self, width: Width, address: VReg, offset: i32, value: VReg) {
        self.effect(
            Opcode::Store,
            &[address, value],
            Self::memory(width, offset, 0),
        );
    }

    /// The address of `bytes` in the calling function's frame, which the
    /// routine may use while it runs. Each call gives the same bytes a new
    /// address, which is one addition to the stack pointer, rather than keep
    /// one across a call.
    pub fn local(&mut self, bytes: u32) -> VReg {
        self.local_at(bytes, 0)
    }

    /// The address `at` bytes into what [`Routine::local`] gives.
    pub fn local_at(&mut self, bytes: u32, at: u32) -> VReg {
        let offset = self.selector.routine_bytes(bytes) + at;
        self.emit(Opcode::FrameAddress, &[], Immediate::Integer(offset.into()))
    }

    /// Ends the routine's block on whether `condition` is not zero, and
    /// returns the two blocks it goes on in, which the routine then builds.
    pub fn branch(&mut self, condition: VReg) -> (BlockId, BlockId) {
        let then_target = self.selector.split(self.block, &[]);
        let else_target = self.selector.split(self.block, &[]);
        self.selector.terminate(
            self.block,
            Terminator::Branch {
                condition,
                allowed: M::GPRS,
                then_target,
                then_args: Range::EMPTY,
                else_target,
                else_args: Range::EMPTY,
            },
        );
        (then_target, else_target)
    }

    /// Goes on building in `block`.
    pub const fn enter(&mut self, block: BlockId) {
        self.block = block;
    }

    /// Ends the routine's block with a jump to `target`, passing `args`.
    pub fn jump(&mut self, target: BlockId, args: &[VReg]) {
        let args = append(&mut self.selector.draft.operands, args);
        self.selector
            .terminate(self.block, Terminator::Jump { target, args });
    }

    /// Jumps, passing `first`, to a new block that the routine goes on
    /// building in, and may jump back to with other values: the start of a
    /// loop. Returns the block and what it is passed.
    pub fn repeat(&mut self, first: &[VReg]) -> (BlockId, Vec<VReg>) {
        let params: Vec<_> = first
            .iter()
            .map(|&value| {
                self.selector
                    .temporary(self.selector.draft.widths[value.index()])
            })
            .collect();
        let start = self.selector.split(self.block, &params);
        self.jump(start, first);
        self.block = start;
        (start, params)
    }

    /// Ends each of `arms`, with the value each computed, in one block where
    /// the routine goes on with that value, and returns it.
    pub fn join(&mut self, arms: &[(BlockId, VReg)]) -> VReg {
        let value = self.selector.temporary(M::WORD_BITS);
        let join = self.selector.split(self.block, &[value]);
        for &(arm, computed) in arms {
            self.block = arm;
            self.jump(join, &[computed]);
        }
        self.block = join;
        value
    }

    /// Ends each of `arms` in one block, where the routine goes on.
    pub fn rejoin(&mut self, arms: &[BlockId]) {
        let join = self.selector.split(self.block, &[]);
        for &arm in arms {
            self.block = arm;
            self.jump(join, &[]);
        }
        self.block = join;
    }
}
