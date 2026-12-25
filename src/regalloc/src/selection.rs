//! Instruction selection for the targets with a register file: one
//! selector, entered at [`select`], which a target describes itself to
//! through [`Machine`].

mod addresses;
mod arguments;
mod constants;
mod float_bits;
mod in_turn;
mod room;
mod rounds;
mod select;
mod sums;
mod thread;

pub use float_bits::{Bitwise, FloatBits};
pub use room::stack_argument_room;
pub use select::{Machine, Selected, Selection, Selector, owner_of, select, source_function, vreg};

use barb::index::{Pool, Range};
use faun_machine::ir::natural::Run;
use faun_machine::ir::{DataId, Direction, FunctionId, Line, Offset, Width};

use crate::FunctionId as Owner;
use crate::registers::{BlockId, InstId, OperandSpec, Rounds, Terminator, VReg};

/// What an instruction does. `Target` holds the opcodes one target alone
/// selects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opcode<X> {
    Constant,
    DataAddress,
    /// Its second operand where its first is one, and its third where it is
    /// zero.
    Select,
    /// The address of a frame slot, whose offset in the function's locals
    /// its immediate gives in bytes.
    FrameAddress,
    Add,
    Subtract,
    /// Saturating subtraction at the width of its operands.
    Monus,
    Multiply,
    MultiplyHigh,
    Divide,
    Modulo,
    And,
    Or,
    Xor,
    /// This and `ShiftDown` shift by a distance smaller than the word.
    ShiftUp,
    ShiftDown,
    RotateLeft,
    CountBits,
    Equal,
    Below,
    Load,
    Store,
    Convert,
    Shift,
    Call,
    /// Reads a stack argument from the caller's outgoing area.
    LoadIncoming,
    /// Writes a stack result to the caller's outgoing area.
    StoreIncoming,
    /// Reads a stack result after a call.
    LoadOutgoing,
    /// A call result after the first, in the result register at the index
    /// its immediate gives.
    CallResult,
    /// Writes a stack argument before a call.
    StoreOutgoing,
    /// The natural runtime's loop over runs of digits.
    Digits,
    /// A copy or a fill of a run of bytes, which a target selecting it
    /// writes out as moves, a loop or a string instruction.
    Block,
    Float,
    FloatNotAbove,
    /// [`faun_machine::ir::Op::Truncate`], whose immediate gives the
    /// pattern's bits.
    Truncate,
    Target(X),
}

impl<X> Opcode<X> {
    /// Whether it reads or writes a stack slot of a call's area.
    #[must_use]
    pub const fn is_call_area_access(self) -> bool
    where
        X: Copy,
    {
        matches!(
            self,
            Self::LoadOutgoing | Self::StoreOutgoing | Self::LoadIncoming | Self::StoreIncoming
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Immediate {
    None,
    Integer(u64),
    Data(DataId),
    Bits(u16),
    /// A load or store's register operand after its base and value, if
    /// present, is an index shifted left by `scale`.
    Memory {
        width: Width,
        offset: Offset,
        scale: u8,
    },
    Shift {
        direction: Direction,
        by: u8,
        bits: u16,
    },
    /// The sum of a base, an index shifted left by `scale` and `plus`, in
    /// `bits`.
    Sum {
        scale: u8,
        plus: i32,
        bits: u16,
    },
    Rotate {
        bits: u16,
        by: Option<u8>,
    },
    Function(Callee),
    Run(Run),
    Block(faun_machine::ir::block::Block),
    Float(barb::float::Float),
    Count(barb::BitCount),
    /// A word slot in a call's area, where overflow arguments precede
    /// overflow results.
    Slot(u32),
}

impl Immediate {
    /// Whether it is an access of a word or half of one, whose value a
    /// register of either bank may hold.
    #[must_use]
    pub const fn fits_either_bank(self) -> bool {
        matches!(
            self,
            Self::Memory {
                width: Width::Word | Width::Bits32,
                ..
            }
        )
    }

    /// How many operands of the call it is of travel in vector registers.
    #[must_use]
    pub const fn float_arguments(self) -> usize {
        match self {
            Self::Function(callee) => callee.floats,
            _ => 0,
        }
    }
}

/// A function a call enters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Callee {
    pub function: FunctionId,
    pub lends: Lends,
    /// How many of its operands, the first ones, travel in vector registers.
    pub floats: usize,
    /// The words of its caller's outgoing area it may write: its stack
    /// arguments and the room any function it becomes takes, then its
    /// stack results.
    pub area: u32,
}

/// What of its caller's frame a call passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lends {
    Nothing,
    /// The address of a frame slot: a jump in place of the call would pop
    /// the frame the callee reads, so the call stays a call.
    Frame,
}

impl Callee {
    /// A call of `function` that lends nothing and passes and returns all
    /// it does in registers.
    #[must_use]
    pub const fn new(function: FunctionId) -> Self {
        Self {
            function,
            lends: Lends::Nothing,
            floats: 0,
            area: 0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inst<X> {
    pub opcode: Opcode<X>,
    pub result: Option<VReg>,
    pub operands: Range,
    pub immediate: Immediate,
    /// Where source wrote what the instruction is for.
    pub at: Line,
}

impl<X> Inst<X> {
    /// The function of the program it calls.
    #[must_use]
    pub fn calls(&self) -> Option<Owner> {
        match self.immediate {
            Immediate::Function(callee) => Some(Owner::at(callee.function.index())),
            _ => None,
        }
    }

    /// The value it writes a whole number to, and the number.
    #[must_use]
    pub const fn constant(&self) -> Option<(VReg, u64)> {
        match (&self.opcode, self.immediate, self.result) {
            (Opcode::Constant, Immediate::Integer(number), Some(result)) => Some((result, number)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Function {
    pub source: Owner,
    pub entry: BlockId,
    pub stack_params: usize,
    pub stack_results: usize,
    /// How many bytes its locals take: the slots of its frame operations.
    pub locals: u32,
}

#[derive(Debug)]
pub struct BlockDraft<R: 'static> {
    pub owner: Owner,
    pub params: Vec<VReg>,
    pub param_specs: Vec<OperandSpec<R>>,
    pub instructions: Vec<InstId>,
    pub terminator: Option<Terminator<R>>,
    pub rounds: Rounds,
}

/// A program's selected instructions while its blocks are still open.
#[derive(Debug)]
pub struct Draft<X, R: 'static> {
    /// The width in bits of each virtual register.
    pub widths: Vec<u16>,
    pub operands: Vec<VReg>,
    pub instructions: Pool<InstId, Inst<X>>,
    pub blocks: Pool<BlockId, BlockDraft<R>>,
    pub functions: Vec<Function>,
    /// Where source wrote what is being selected: the line of each
    /// instruction emitted meanwhile.
    pub writing: Line,
}

impl<X, R> Draft<X, R> {
    /// A program that has nothing selected, for virtual registers of these
    /// widths.
    #[must_use]
    pub fn new(widths: Vec<u16>) -> Self {
        Self {
            widths,
            operands: Vec::new(),
            instructions: Pool::default(),
            blocks: Pool::default(),
            functions: Vec::new(),
            writing: Line::default(),
        }
    }
}

pub fn append<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range {
    let range = Range::of(pool.len(), values.len());
    pool.extend_from_slice(values);
    range
}
