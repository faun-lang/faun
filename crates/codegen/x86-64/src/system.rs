use faun_machine::ir::DataId;

use crate::emitter::Emitter;
use crate::machine::{MemoryWidth, Reg};

/// How the operating system starts and ends a program.
///
/// `rbx` is the system's, and no program changes it.
pub trait System {
    /// Writes what runs before the program.
    fn start(&mut self, uses: ProgramUses, out: &mut Emitter);

    /// Ends the program with the low byte of `rdi` as its status.
    fn exit(&mut self, out: &mut Emitter);

    /// Writes the routines that the rest calls, after all other code.
    fn finish(&mut self, out: &mut Emitter);

    /// The byte where the program's start records whether the processor has
    /// FMA3, from [`crate::fma_slot`], where the program asks.
    fn fma_slot(&self) -> Option<DataId> {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProgramUses {
    pub clock: bool,
    /// Only recursion can run out of stack.
    pub recursion: bool,
    pub writes: bool,
}

/// What performs a system routine where a program calls it, once its
/// operands are where its [`Plan`] says, for the system `S`.
pub type Body<S> = fn(&mut S, &mut Site<'_>);

/// An entry of a target's table of system routines: what performs it, and
/// what the code generator must know of it before any body is written.
pub struct Routine<S> {
    pub body: Body<S>,
    pub plan: Plan,
}

// Derived, these would ask that `S` be copied too.
impl<S> Clone for Routine<S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for Routine<S> {}

impl<S> std::fmt::Debug for Routine<S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Routine")
            .field("plan", &self.plan)
            .finish_non_exhaustive()
    }
}

/// Where a routine's operands and result must be, what its body overwrites,
/// and what the program's start and end must know of it. The allocator
/// places a call by this alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The register each operand must be in, in order. An operand that is
    /// `None`, or past the end, may be in any.
    pub operands: &'static [Option<Reg>],
    /// The register the result must be in, or `None` for any.
    pub result: Option<Reg>,
    /// What the body overwrites besides its result.
    pub clobbers: &'static [Reg],
    /// What the body writes while it still reads its operands.
    pub scratch: &'static [Reg],
    pub effect: Effect,
}

/// What a routine asks of the program's start or end, besides its call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    None,
    /// It reads a clock, which the start may prepare.
    Clock,
    /// It writes to a stream, which the start may prepare.
    Writes,
    /// It reads the program's arguments, which the start may keep.
    Arguments,
    /// It ends the program. Where a program ends in more than one place,
    /// each jumps to one shared end.
    Ends,
}

/// A call of a system routine, which its [`Body`] performs with the
/// registers the allocator gave the call's operands and result.
#[derive(Debug)]
pub struct Site<'a> {
    pub out: &'a mut Emitter,
    operands: &'a [Reg],
    result: Option<Reg>,
}

impl<'a> Site<'a> {
    pub(crate) const fn new(
        out: &'a mut Emitter,
        operands: &'a [Reg],
        result: Option<Reg>,
    ) -> Self {
        Self {
            out,
            operands,
            result,
        }
    }

    /// The register of the operand at `at`.
    ///
    /// # Panics
    /// Where the call has no operand at `at`.
    #[must_use]
    pub fn operand(&self, at: usize) -> Reg {
        self.operands[at]
    }

    /// The result's register.
    ///
    /// # Panics
    /// Where the call's result is unused, as only a routine that answers
    /// asks for it.
    #[must_use]
    pub const fn result(&self) -> Reg {
        self.result.expect("a routine that answers has a result")
    }

    /// The result is the byte the start wrote at `slot`: one where the
    /// processor has FMA3.
    pub fn fma_available(&mut self, slot: DataId) {
        let result = self.result();
        self.out.load_data_address(result, slot);
        self.out.asm.load(MemoryWidth::Byte, result, result, 0);
        self.out.forget(result);
    }
}

/// A system and its table, as lowering calls them.
pub(crate) trait Platform {
    fn system(&mut self) -> &mut dyn System;

    /// Writes the body of the routine at `at` in the table.
    fn expand(&mut self, at: usize, site: &mut Site<'_>);
}

pub(crate) struct Bound<'a, S: 'static> {
    pub(crate) system: &'a mut S,
    pub(crate) routines: &'static [(&'static str, Routine<S>)],
}

impl<S: System> Platform for Bound<'_, S> {
    fn system(&mut self) -> &mut dyn System {
        self.system
    }

    fn expand(&mut self, at: usize, site: &mut Site<'_>) {
        (self.routines[at].1.body)(self.system, site);
    }
}
