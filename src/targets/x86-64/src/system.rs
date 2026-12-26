//! How an operating system starts and ends a program, and what a target
//! builds its system routines with.
//!
//! A routine is built where the program calls it, during selection, by an
//! entry of the target's table: a [`Body`], which appends the instructions
//! selection uses for everything else, around the few that only a routine
//! needs, each a [`Raw`]. Registers are then allocated for a routine as for
//! any code, and nothing later knows it was one.

use faun_machine::ir::block::{Block, BlockKind, Overlap};
use faun_machine::ir::{DataId, Direction, Program, Width};
use faun_regalloc::registers::{BlockId, VReg};
use faun_regalloc::selection::{Immediate, Routine, Selector};

use crate::WORD_BITS;
use crate::machine::Assembler;
use crate::selected::{Extra, Opcode, Selected, X86};

/// How the operating system starts and ends a program.
pub(crate) trait System {
    /// Writes what runs before the program.
    fn start(&mut self, uses: ProgramUses, asm: &mut Assembler);

    /// Ends the program with the low byte of `rdi` as its status.
    fn exit(&mut self, asm: &mut Assembler);

    /// The data kept under `id`, which a [`Raw::Kept`] gives the address of.
    /// The target adds it to the program once the program is selected, as
    /// only then does it know what it keeps.
    ///
    /// # Panics
    /// Where the target keeps nothing under `id`.
    fn kept(&self, id: u8) -> DataId;

    /// How far into the thread's own copy of the globals `data` lies, in a
    /// program with threads, where it is not shared by all of them.
    fn own_to_thread(&self, _: &Program, _: DataId) -> Option<i32> {
        None
    }

    /// The table of the addresses of the system's functions, which a
    /// [`Raw::Import`] calls through.
    ///
    /// # Panics
    /// Where the system has no such table, as no routine of it imports.
    fn imports(&self) -> DataId {
        unreachable!("a system without a table of imports calls none")
    }
}

/// What the program's start must know that only allocation tells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ProgramUses {
    /// Only recursion can run out of stack.
    pub(crate) recursion: bool,
}

/// What builds a system routine where a program calls it, from the call's
/// operands, and returns what holds its result.
pub(crate) type Body = fn(&mut Builder<'_, '_>, &[VReg]) -> VReg;

/// What a target performs its system routines with: each routine's name,
/// in the target's Faun package or as the compiler calls it, and what builds
/// it.
pub(crate) type Routines = &'static [(&'static str, Body)];

/// The number a target keeps the byte under where the start records whether
/// the processor has FMA3.
pub(crate) const FMA: u8 = 0;

/// An instruction that only a system routine is built with, for what no
/// other instruction does. Each says which registers it reads and writes, so
/// that the allocator places it as any other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Raw {
    /// Linux's `syscall` of the number it holds. Its operands are in `rdi`,
    /// `rsi`, `rdx`, `r10`, `r8` and `r9`, in order, and it answers in `rax`,
    /// overwriting `rcx` and `r11`.
    SystemCall(u16),
    /// Linux's `clone`, with its operands as [`Raw::SystemCall`] has them. In
    /// the child it makes the calls that the last lists, and does not go on:
    /// see [`crate::linux::child`].
    Child,
    /// A call, under Windows's convention, of the system's function whose
    /// address is at `slot` in the table of imports. Its first four operands
    /// are in `rcx`, `rdx`, `r8` and `r9`, and the rest go on the stack above
    /// the 32 bytes the function may use. It answers in `rax`, and overwrites
    /// what Windows lets a function overwrite.
    Import { slot: u16 },
    /// A call, under the C convention of System V, of the address in its
    /// first operand, which is in `rax`. The rest are in `rdi`, `rsi`, `rdx`,
    /// `rcx`, `r8` and `r9`, and it answers in `rax`, overwriting what such a
    /// call may.
    Call,
    /// The address of the data the system keeps under the number it holds:
    /// see [`System::kept`].
    Kept(u8),
    /// Ends the program with the status in `rdi`, as the entry's return does.
    Exit,
    /// The word of the thread's own block at the offset it holds.
    Thread(u8),
    /// The word at the address in its operand, which another thread may write,
    /// read in its place among the other raw instructions.
    LoadShared,
    /// The word at the address in `rdi`, which the word in `rax` takes the
    /// place of, as one step for every other thread.
    Exchange,
    /// Linux's `clone`, with its operands where the kernel reads them. The new
    /// thread starts the program's entry on its own stack and never returns
    /// here.
    Clone,
    /// Jumps to the program's entry with the stack that starts at `rdi`.
    RestartThread,
    /// Unmaps the `rsi` bytes at `rdi`, which hold the thread's own stack, and
    /// ends the thread alone.
    EndThread,
}

/// A program once selected, before registers are allocated, whose raw
/// instructions tell the target what its start must do and what data it
/// keeps.
#[derive(Debug)]
pub(crate) struct Selection {
    pub(crate) selected: Selected,
    pub(crate) entry: faun_regalloc::FunctionId,
    /// What selection proved about the values of the program.
    pub(crate) facts: faun_machine::ir::ValueFacts,
}

impl Selection {
    /// The raw instructions selected, in order.
    pub(crate) fn raw(&self) -> impl Iterator<Item = Raw> + '_ {
        let selected = &self.selected;
        selected
            .order
            .iter()
            .filter_map(|&id| match selected.instructions[id].opcode {
                Opcode::Target(Extra::Raw(raw)) => Some(raw),
                _ => None,
            })
    }

    /// Whether a raw instruction selected is `raw`.
    pub(crate) fn selects(&self, raw: Raw) -> bool {
        self.raw().any(|selected| selected == raw)
    }
}

#[derive(Debug)]
pub(crate) struct Builder<'s, 'a>(Routine<'s, 'a, X86>);

impl<'s, 'a> core::ops::Deref for Builder<'s, 'a> {
    type Target = Routine<'s, 'a, X86>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl core::ops::DerefMut for Builder<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<'s, 'a> Builder<'s, 'a> {
    pub(crate) const fn new(selector: &'s mut Selector<'a, X86>, block: BlockId) -> Self {
        Self(Routine::new(selector, block))
    }

    /// The negation of `value`.
    pub(crate) fn negate(&mut self, value: VReg) -> VReg {
        let zero = self.word(0);
        self.subtract(zero, value)
    }

    /// The least of `value` and `most`: `value` less what it is past `most`.
    pub(crate) fn at_most(&mut self, value: VReg, most: u64) -> VReg {
        let most = self.word(most);
        let past = self.binary(Opcode::Monus, value, most);
        self.subtract(value, past)
    }

    pub(crate) fn or(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Or, left, right)
    }

    pub(crate) fn and_by(&mut self, left: VReg, right: u64) -> VReg {
        let right = self.word(right);
        self.binary(Opcode::And, left, right)
    }

    /// One where `left` is `right`, and zero where not.
    pub(crate) fn equal(&mut self, left: VReg, right: VReg) -> VReg {
        self.emit_as(1, Opcode::Equal, &[left, right], Immediate::Bits(WORD_BITS))
    }

    /// One where `left` is below `right`, unsigned, and zero where not.
    pub(crate) fn below(&mut self, left: VReg, right: VReg) -> VReg {
        self.emit_as(1, Opcode::Below, &[left, right], Immediate::Bits(WORD_BITS))
    }

    fn shift(&mut self, value: VReg, direction: Direction, by: u8) -> VReg {
        let immediate = Immediate::Shift {
            direction,
            by,
            bits: WORD_BITS,
        };
        self.emit(Opcode::Shift, &[value], immediate)
    }

    pub(crate) fn shift_up(&mut self, value: VReg, by: u8) -> VReg {
        self.shift(value, Direction::Up, by)
    }

    pub(crate) fn shift_down(&mut self, value: VReg, by: u8) -> VReg {
        self.shift(value, Direction::Down, by)
    }

    /// Its low 32 bits, as a system function that answers in 32 bits leaves
    /// the rest of its register undefined.
    pub(crate) fn low_half(&mut self, value: VReg) -> VReg {
        self.emit_as(32, Opcode::Convert, &[value], Immediate::Bits(32))
    }

    /// Copies `bytes` bytes from `from` to `to`, which do not overlap.
    pub(crate) fn copy(&mut self, from: VReg, to: VReg, bytes: VReg) {
        let block = Block {
            kind: BlockKind::Copy(Overlap::Disjoint),
            unit: Width::Byte,
        };
        self.effect(Opcode::Block, &[from, to, bytes], Immediate::Block(block));
    }

    fn raw(&mut self, raw: Raw, operands: &[VReg]) -> VReg {
        self.emit(Opcode::Target(Extra::Raw(raw)), operands, Immediate::None)
    }

    /// Linux's system call `number` with `args`, answering what it returns:
    /// a negated error where it fails.
    pub(crate) fn system_call(&mut self, number: u16, args: &[VReg]) -> VReg {
        self.raw(Raw::SystemCall(number), args)
    }

    /// Linux's `clone` with `args`, the last of which lists what the child does.
    pub(crate) fn child(&mut self, args: &[VReg]) -> VReg {
        self.raw(Raw::Child, args)
    }

    /// Windows's function at `slot` in the table of imports, with `args`.
    pub(crate) fn import(&mut self, slot: u16, args: &[VReg]) -> VReg {
        self.raw(Raw::Import { slot }, args)
    }

    /// The C function at `address`, with `args`.
    pub(crate) fn call(&mut self, address: VReg, args: &[VReg]) -> VReg {
        let operands: Vec<_> = std::iter::once(address)
            .chain(args.iter().copied())
            .collect();
        self.raw(Raw::Call, &operands)
    }

    /// The word at `offset` in the thread's own block.
    pub(crate) fn thread_word(&mut self, offset: u8) -> VReg {
        self.raw(Raw::Thread(offset), &[])
    }

    /// Reads the word at `address`, which another thread may write, before
    /// anything that follows.
    pub(crate) fn load_shared(&mut self, address: VReg) -> VReg {
        self.raw(Raw::LoadShared, &[address])
    }

    /// Writes `value` at `address` and returns the word that was there, as one
    /// step for every other thread.
    pub(crate) fn exchange(&mut self, address: VReg, value: VReg) -> VReg {
        self.raw(Raw::Exchange, &[address, value])
    }

    /// Linux's `clone`, whose new thread starts at the program's entry.
    pub(crate) fn clone_thread(&mut self, args: &[VReg; 5]) -> VReg {
        self.raw(Raw::Clone, args)
    }

    /// Starts this thread at the program's entry again, on the stack at
    /// `address`.
    pub(crate) fn restart_thread(&mut self, address: VReg) {
        self.effect(
            Opcode::Target(Extra::Raw(Raw::RestartThread)),
            &[address],
            Immediate::None,
        );
    }

    /// Ends this thread alone and unmaps the `bytes` at `address` it runs on.
    pub(crate) fn end_thread(&mut self, address: VReg, bytes: VReg) {
        self.effect(
            Opcode::Target(Extra::Raw(Raw::EndThread)),
            &[address, bytes],
            Immediate::None,
        );
    }

    /// The program being compiled.
    pub(crate) const fn program(&self) -> &'a Program {
        self.0.selector().source
    }

    /// The address of `data`, which is this thread's own where it is a global.
    pub(crate) fn data(&mut self, data: DataId) -> VReg {
        self.emit(Opcode::DataAddress, &[], Immediate::Data(data))
    }

    /// The address of what the system keeps under `id`.
    pub(crate) fn kept(&mut self, id: u8) -> VReg {
        self.raw(Raw::Kept(id), &[])
    }

    /// Ends the program with `status`.
    pub(crate) fn exit(&mut self, status: VReg) {
        self.effect(
            Opcode::Target(Extra::Raw(Raw::Exit)),
            &[status],
            Immediate::None,
        );
    }

    /// The number `value` is, where a constant defines it.
    pub(crate) fn constant(&self, value: VReg) -> Option<u64> {
        self.selector()
            .draft
            .instructions
            .iter()
            .find(|inst| inst.result == Some(value))
            .and_then(|inst| match (inst.opcode, inst.immediate) {
                (Opcode::Constant, Immediate::Integer(number)) => Some(number),
                _ => None,
            })
    }
}

/// The routine the compiler calls on every x86-64 target to ask whether the
/// processor has FMA3: one where it does, as the start found and kept.
pub(crate) fn fma_available(builder: &mut Builder, _: &[VReg]) -> VReg {
    let kept = builder.kept(FMA);
    builder.load(Width::Byte, kept, 0)
}
