//! The instructions a target selects before its registers are allocated,
//! and the rewrites of them that read no target: [`Draft::thread`],
//! [`Draft::rematerialize`] and [`Draft::sink_conditions`].

mod constants;
mod thread;

use barb::index::{Pool, Range};
use faun_core::ir::natural::Run;
use faun_core::ir::{DataId, Direction, FunctionId, Offset, Width};

use crate::FunctionId as Owner;
use crate::registers::{BlockId, InstId, OperandSpec, Terminator, VReg};

/// What the rewrites here read of a target's opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Constant,
    Equal,
    Below,
    Convert,
    /// Writes a call's stack argument or a return's stack result, and so
    /// stays just before its call or return.
    CallAreaStore,
    Other,
}

pub trait Opcode: Copy {
    /// Writes its [`Immediate::Integer`] to its result.
    const CONSTANT: Self;

    fn kind(self) -> Kind;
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
    Rotate {
        bits: u16,
        by: Option<u8>,
    },
    Function(FunctionId),
    Run(Run),
    Float(barb::float::Float),
    Count(barb::BitCount),
    /// A word slot in a call's area, where overflow arguments precede
    /// overflow results.
    Slot(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inst<O> {
    pub opcode: O,
    pub result: Option<VReg>,
    pub operands: Range,
    pub immediate: Immediate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Function {
    pub source: Owner,
    pub entry: BlockId,
    pub stack_params: usize,
    pub stack_results: usize,
    /// Whether a program reaches it only on a rarely taken path.
    pub cold: bool,
}

#[derive(Debug)]
pub struct BlockDraft<R: 'static> {
    pub owner: Owner,
    pub params: Vec<VReg>,
    pub param_specs: Vec<OperandSpec<R>>,
    pub instructions: Vec<InstId>,
    pub terminator: Option<Terminator<R>>,
}

/// A program's selected instructions while its blocks are still open.
#[derive(Debug)]
pub struct Draft<O, R: 'static> {
    /// The width in bits of each virtual register.
    pub widths: Vec<u16>,
    pub operands: Vec<VReg>,
    pub instructions: Pool<InstId, Inst<O>>,
    pub blocks: Pool<BlockId, BlockDraft<R>>,
    pub functions: Vec<Function>,
}

pub fn append<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range {
    let range = Range::of(pool.len(), values.len());
    pool.extend_from_slice(values);
    range
}
