use faun_core::ir::FunctionId;
use faun_core::targets::code::Label;

use crate::emitter::Emitter;
use crate::machine::Reg;

/// What the operating system does for a program, as code.
///
/// A program starts as Linux starts one, with the argument count at `rsp` and
/// the arguments' addresses above it. An operation finds its operands in the
/// registers Linux's system calls take and leaves its result in `rax`. It
/// changes no other register but `rcx` and `r11`, unless its [`Operation`]
/// says so.
pub trait System {
    /// The number of a routine that only passes words to the system and
    /// returns a word, for [`Operation::Numbered`].
    fn number(&self, routine: &str) -> Option<u64>;

    /// Writes what runs before the program. Returns how many bytes it leaves
    /// on the stack below the argument count.
    fn start(&mut self, start: &Start<'_>, out: &mut Emitter) -> u32;

    fn perform(&mut self, operation: Operation, out: &mut Emitter);

    /// Ends the program with the low byte of `rdi` as its status.
    fn exit(&mut self, out: &mut Emitter);

    /// Writes the routines that the rest calls, after all other code.
    fn finish(&mut self, out: &mut Emitter);
}

/// What a [`System`] knows of the program it starts.
#[derive(Debug)]
pub struct Start<'a> {
    pub uses: ProgramUses,
    pub(crate) functions: &'a [Option<Label>],
}

impl Start<'_> {
    /// Where to call a function that has a body, with its arguments in `rdi`,
    /// `rsi`, `rdx`, `rcx`, `r8` and `r9` and its first result in `rax`. It
    /// keeps only `rbx`, `rsp` and the registers C keeps.
    ///
    /// # Panics
    /// If the function has no body.
    #[must_use]
    pub fn label(&self, function: FunctionId) -> Label {
        self.functions[function.index()].expect("a function with a body")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each says whether the program needs one thing at its start"
)]
pub struct ProgramUses {
    pub arguments: bool,
    pub clock: bool,
    /// Only recursion can run out of stack.
    pub recursion: bool,
    pub writes: bool,
}

/// A negative result is an error the host module understands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// Writes `rdx` bytes at `rsi` to standard output, changing `rdi`.
    Write,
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
    /// Returns a byte of standard input plus one in `rdx`, or zero at its end,
    /// changing `rsi` and `rdi`.
    ReadByte,
    EpollWait,
    Numbered(u64),
}
