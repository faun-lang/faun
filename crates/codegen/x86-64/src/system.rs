use crate::emitter::Emitter;
use crate::machine::Reg;

/// What the operating system does for a program, as code.
///
/// `rbx` is the system's, and no program changes it. An operation finds its operands in the
/// registers Linux's system calls take and leaves its result in `rax`. It
/// changes no other register but `rcx` and `r11`, unless its [`Operation`]
/// says so.
pub trait System {
    /// The number of a routine that only passes words to the system and
    /// returns a word, for [`Operation::Numbered`].
    fn number(&self, routine: &str) -> Option<u64>;

    /// Writes what runs before the program.
    fn start(&mut self, uses: ProgramUses, out: &mut Emitter);

    fn perform(&mut self, operation: Operation, out: &mut Emitter);

    /// Ends the program with the low byte of `rdi` as its status.
    fn exit(&mut self, out: &mut Emitter);

    /// Writes the routines that the rest calls, after all other code.
    fn finish(&mut self, out: &mut Emitter);

    /// The byte where the program's start records whether the processor has
    /// FMA3, from [`crate::fma_slot`], where the program asks.
    fn fma_slot(&self) -> Option<faun_machine::ir::DataId> {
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

/// A negative result is an error the host module understands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// Writes `rdx` bytes at `rsi` to `rdi`. Returns how many were written.
    WriteFd,
    /// Reads up to `rdx` bytes from `rdi` into `rsi`. Returns how many.
    ReadFd,
    CloseFd,
    /// Opens the path at `rsi`, changing `rdi`, `rdx` and `r10`.
    OpenAt {
        length: Reg,
        flags: Reg,
        mode: Reg,
    },
    /// Fills `rsi` bytes at `rdi`, changing `rdx`. Returns how many.
    Random,
    /// Reads the clock `rdi` in nanoseconds, as a C function call would.
    Clock,
    /// Sleeps until the clock `rdi` reads `rax` nanoseconds, changing `rdx`,
    /// `rsi` and `r10`.
    Sleep,
    /// Returns the address of `rsi` new bytes of memory, changing `rdi`,
    /// `rdx`, `r8`, `r9` and `r10`.
    Grow,
    EpollWait,
    Numbered(u64),
}
