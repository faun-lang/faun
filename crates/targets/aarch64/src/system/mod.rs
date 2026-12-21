//! The routines macOS performs for a program.
//!
//! [`ROUTINES`] is the only list of them: acceptance asks it for a routine by
//! name, and selection builds each call of one where the program makes it,
//! from the same instructions it selects for everything else, around the
//! few that only a routine needs: [`Extra::SystemCall`], [`Extra::Errno`],
//! [`Extra::Counter`] and [`Extra::Arguments`]. Registers are then allocated
//! for a routine as for any code, and nothing later knows it was one. The
//! start learns what the program needs from the instructions selected: it
//! ignores `SIGPIPE` where one writes, and keeps the arguments where one
//! reads them.

mod clocks;
mod control;
mod network;
mod streams;

use crate::machine::Reg;
use crate::select::{Arm64, Counter, Extra, Opcode};
use faun_machine::ir::{Offset, Width};
use faun_regalloc::registers::{BlockId, Terminator, VReg};
use faun_regalloc::selection::{Immediate, Selector};

pub(crate) const SYS_EXIT: u64 = 1;
pub(crate) const SYS_WRITE: u64 = 4;
pub(crate) const SYS_SIGACTION: u64 = 46;
/// What `write_pieces!` calls.
pub(crate) const SYS_WRITEV: u64 = 121;

/// The registers a system call is passed words in, all of which it is taken
/// to overwrite, conservatively.
pub(crate) const KERNEL: [Reg; 6] = [
    Reg::x(0),
    Reg::x(1),
    Reg::x(2),
    Reg::x(3),
    Reg::x(4),
    Reg::x(5),
];

/// The register a system call reads its word at `at` in.
///
/// # Panics
/// Past the sixth word, which no routine passes.
pub(crate) const fn argument(at: usize) -> Reg {
    KERNEL[at]
}

/// What performs a system routine: it builds the routine where the program
/// calls it, from the call's operands, and returns what holds its result.
pub(crate) type Body = fn(&mut Builder<'_, '_>, &[VReg]) -> VReg;

/// Each routine's name, in the target's Faun package or as the compiler
/// calls it, and what builds it.
pub(crate) const ROUTINES: &[(&str, Body)] = &[
    ("write!", checked::<SYS_WRITE>),
    ("read!", checked::<3>),
    ("close!", checked::<6>),
    ("open!", streams::open),
    ("size!", streams::size),
    ("write_pieces!", checked::<SYS_WRITEV>),
    ("random!", clocks::random),
    ("clock!", clocks::clock),
    ("wait!", clocks::wait),
    ("exit!", control::exit),
    ("grow", control::grow),
    ("argument_count!", control::argument_count),
    ("argument_byte!", control::argument_byte),
    ("socket!", checked::<97>),
    ("accept_from!", checked::<30>),
    ("control!", checked::<92>),
    ("bind!", checked::<104>),
    ("option!", checked::<105>),
    ("listen!", checked::<106>),
    ("poller!", checked::<362>),
    ("watch!", network::watch),
    ("events!", network::events),
    ("signal_action!", network::signal_action),
];

/// What builds the routine called `name`.
pub(crate) fn find(name: &str) -> Option<Body> {
    ROUTINES
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, body)| body)
}

/// Passes the call's words to the system call `NUMBER`, where it reads
/// them, and returns what it returns, or `-errno`.
fn checked<const NUMBER: u64>(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.checked_call(NUMBER, args)
}

/// What a routine is built with: selection's own instructions, appended
/// where the program calls the routine.
pub(crate) struct Builder<'s, 'a> {
    selector: &'s mut Selector<'a, Arm64>,
    block: BlockId,
}

impl<'s, 'a> Builder<'s, 'a> {
    pub(crate) const fn new(selector: &'s mut Selector<'a, Arm64>, block: BlockId) -> Self {
        Self { selector, block }
    }

    /// The block the routine ends in, where selection goes on.
    pub(crate) const fn block(&self) -> BlockId {
        self.block
    }

    fn emit(&mut self, opcode: Opcode, operands: &[VReg], immediate: Immediate) -> VReg {
        let result = self.selector.temporary(crate::WORD_BITS);
        self.selector
            .emit_vregs(self.block, opcode, Some(result), operands, immediate);
        result
    }

    /// A word. Each read of a constant is its own, so that each may be
    /// written where it is read, or folded into its reader.
    fn word(&mut self, value: u64) -> VReg {
        self.emit(Opcode::Constant, &[], Immediate::Integer(value))
    }

    pub(super) fn binary(&mut self, opcode: Opcode, left: VReg, right: VReg) -> VReg {
        self.emit(opcode, &[left, right], Immediate::Bits(crate::WORD_BITS))
    }

    fn add(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Add, left, right)
    }

    fn subtract(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Subtract, left, right)
    }

    fn multiply(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Multiply, left, right)
    }

    fn multiply_by(&mut self, left: VReg, right: u64) -> VReg {
        let right = self.word(right);
        self.multiply(left, right)
    }

    fn divide(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Divide, left, right)
    }

    fn shift_up(&mut self, value: VReg, by: u64) -> VReg {
        let by = self.word(by);
        self.binary(Opcode::ShiftUp, value, by)
    }

    fn shift_down(&mut self, value: VReg, by: u64) -> VReg {
        let by = self.word(by);
        self.binary(Opcode::ShiftDown, value, by)
    }

    /// `then` where `condition` is not zero, and `otherwise` where it is.
    fn select(&mut self, condition: VReg, then: VReg, otherwise: VReg) -> VReg {
        self.emit(
            Opcode::Select,
            &[condition, then, otherwise],
            Immediate::None,
        )
    }

    fn load(&mut self, width: Width, address: VReg, offset: i32) -> VReg {
        let bits = match width {
            Width::Bits32 => 32,
            _ => crate::WORD_BITS,
        };
        let result = self.selector.temporary(bits);
        let immediate = Immediate::Memory {
            width,
            offset: Offset::Bytes(offset),
            scale: 0,
        };
        self.selector.emit_vregs(
            self.block,
            Opcode::Load,
            Some(result),
            &[address],
            immediate,
        );
        result
    }

    /// The `width` at `base` plus `index` shifted up by `scale`.
    fn load_indexed(&mut self, width: Width, base: VReg, index: VReg, scale: u8) -> VReg {
        let bits = match width {
            Width::Bits32 => 32,
            _ => crate::WORD_BITS,
        };
        let result = self.selector.temporary(bits);
        let immediate = Immediate::Memory {
            width,
            offset: Offset::Bytes(0),
            scale,
        };
        self.selector.emit_vregs(
            self.block,
            Opcode::Load,
            Some(result),
            &[base, index],
            immediate,
        );
        result
    }

    fn store(&mut self, address: VReg, offset: i32, value: VReg) {
        let immediate = Immediate::Memory {
            width: Width::Word,
            offset: Offset::Bytes(offset),
            scale: 0,
        };
        self.selector.emit_vregs(
            self.block,
            Opcode::Store,
            None,
            &[address, value],
            immediate,
        );
    }

    /// The address of `bytes` in the calling function's frame, which the
    /// routine may use while it runs. Each call gives the same bytes a new
    /// address, which is one addition to the stack pointer, rather than
    /// keep one across a system call.
    fn local(&mut self, bytes: u32) -> VReg {
        let offset = self.selector.routine_bytes(bytes);
        self.emit(Opcode::FrameAddress, &[], Immediate::Integer(offset.into()))
    }

    /// The system call `number` with `args`, in order, answering in x0, with
    /// the carry flag set where it fails.
    fn call(&mut self, number: u64, args: &[VReg]) -> VReg {
        self.emit(
            Opcode::Target(Extra::SystemCall),
            args,
            Immediate::Integer(number),
        )
    }

    /// The system call `number` with `args`, answering what it returns or
    /// `-errno`.
    fn checked_call(&mut self, number: u64, args: &[VReg]) -> VReg {
        let answer = self.call(number, args);
        self.emit(Opcode::Target(Extra::Errno), &[answer], Immediate::None)
    }

    /// The number `value` is where a constant defines it.
    fn constant(&self, value: VReg) -> Option<u64> {
        let &(_, Some(inst)) = self.selector.machine.definitions.get(&value)? else {
            return None;
        };
        match self.selector.draft.instructions[inst] {
            faun_regalloc::selection::Inst {
                opcode: Opcode::Constant,
                immediate: Immediate::Integer(number),
                ..
            } => Some(number),
            _ => None,
        }
    }

    fn counter(&mut self, counter: Counter) -> VReg {
        self.emit(
            Opcode::Target(Extra::Counter(counter)),
            &[],
            Immediate::None,
        )
    }

    /// The address of the words where the start keeps the argument count
    /// and vector.
    fn arguments(&mut self) -> VReg {
        self.emit(Opcode::Target(Extra::Arguments), &[], Immediate::None)
    }

    /// Ends the routine's block on whether `condition` is not zero, and
    /// returns the two blocks it goes on in, which the routine then builds.
    fn branch(&mut self, condition: VReg) -> (BlockId, BlockId) {
        let then_target = self.selector.split(self.block, &[]);
        let else_target = self.selector.split(self.block, &[]);
        self.selector.terminate(
            self.block,
            Terminator::Branch {
                condition,
                allowed: crate::select::GPRS,
                then_target,
                then_args: barb::index::Range::EMPTY,
                else_target,
                else_args: barb::index::Range::EMPTY,
            },
        );
        (then_target, else_target)
    }

    /// Goes on building in `block`.
    const fn enter(&mut self, block: BlockId) {
        self.block = block;
    }

    /// Ends each of `arms`, with the value each computed, in one block where
    /// the routine goes on with that value, and returns it.
    fn join(&mut self, arms: &[(BlockId, VReg)]) -> VReg {
        let value = self.selector.temporary(crate::WORD_BITS);
        let join = self.selector.split(self.block, &[value]);
        for &(arm, computed) in arms {
            let args =
                faun_regalloc::selection::append(&mut self.selector.draft.operands, &[computed]);
            self.selector
                .terminate(arm, Terminator::Jump { target: join, args });
        }
        self.block = join;
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::Aarch64Macos, names);
    }
}
