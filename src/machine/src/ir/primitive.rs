//! The operations left after legalization. Targets borrow argument lists
//! directly from the program, including the initial values of loops.

use super::block::Block;
use super::{
    Alignment, At, Binary, DataId, Direction, FunctionId, Offset, Op, Program, RegionId, Relation,
    ValueId, Width,
};

/// An instruction with its variable-length operands resolved. See [`Op`]
/// for the semantics of each operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primitive<'a> {
    Constant {
        value: u64,
    },
    AddressOf(DataId),
    Binary {
        op: Binary,
        left: ValueId,
        right: ValueId,
    },
    Compare {
        relation: Relation,
        left: ValueId,
        right: ValueId,
    },
    Load {
        width: Width,
        address: ValueId,
        offset: Offset,
    },
    Store {
        width: Width,
        address: ValueId,
        offset: Offset,
        value: ValueId,
    },
    Shift {
        direction: Direction,
        value: ValueId,
        by: u16,
    },
    Convert {
        value: ValueId,
    },
    Call {
        function: FunctionId,
        args: &'a [ValueId],
        at: At,
    },
    Frame {
        bytes: u32,
        align: Alignment,
    },
    Select {
        condition: ValueId,
        then: ValueId,
        otherwise: ValueId,
    },
    Float {
        float: barb::float::Float,
        operands: &'a [ValueId],
    },
    Count {
        count: barb::BitCount,
        value: ValueId,
    },
    SwapBytes {
        bits: u16,
        value: ValueId,
    },
    Truncate {
        format: barb::float::Format,
        value: ValueId,
    },
    If {
        condition: ValueId,
        then_region: RegionId,
        else_region: RegionId,
    },
    Block {
        block: Block,
        operands: &'a [ValueId],
    },
    Loop {
        initial: &'a [ValueId],
        body: RegionId,
    },
}

impl Program {
    /// Returns the target-facing form of an operation in this program.
    /// Only operations that legalization must replace return `None`.
    #[must_use]
    #[inline]
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive projection of the instruction set"
    )]
    pub fn primitive(&self, op: Op) -> Option<Primitive<'_>> {
        Some(match op {
            Op::AddressOf(data) => Primitive::AddressOf(data),
            Op::Constant { value } => Primitive::Constant { value },
            Op::Binary { op, left, right } => Primitive::Binary { op, left, right },
            Op::Compare {
                relation,
                left,
                right,
            } => Primitive::Compare {
                relation,
                left,
                right,
            },
            Op::Load {
                width,
                address,
                offset,
            } => Primitive::Load {
                width,
                address,
                offset,
            },
            Op::Store {
                width,
                address,
                offset,
                value,
            } => Primitive::Store {
                width,
                address,
                offset,
                value,
            },
            Op::Shift {
                direction,
                value,
                by,
            } => Primitive::Shift {
                direction,
                value,
                by,
            },
            Op::Convert { value } => Primitive::Convert { value },
            Op::Call { function, args, at } => Primitive::Call {
                function,
                args: self.values(args),
                at,
            },
            Op::Frame { bytes, align } => Primitive::Frame { bytes, align },
            Op::Select {
                condition,
                then,
                otherwise,
            } => Primitive::Select {
                condition,
                then,
                otherwise,
            },
            Op::Float { float, operands } => Primitive::Float {
                float,
                operands: self.values(operands),
            },
            Op::Count { count, value } => Primitive::Count { count, value },
            Op::SwapBytes { bits, value } => Primitive::SwapBytes { bits, value },
            Op::Truncate { format, value } => Primitive::Truncate { format, value },
            Op::If {
                condition,
                then_region,
                else_region,
            } => Primitive::If {
                condition,
                then_region,
                else_region,
            },
            Op::Block { block, operands } => Primitive::Block {
                block,
                operands: self.values(operands),
            },
            Op::Loop { initial, body } => Primitive::Loop {
                initial: self.values(initial),
                body,
            },
            Op::NaturalConstant(_)
            | Op::Cell { .. }
            | Op::CellTag { .. }
            | Op::CellField { .. }
            | Op::Known(_)
            | Op::BufferEmpty { .. }
            | Op::BufferPush { .. }
            | Op::BufferAppend { .. }
            | Op::BufferReplace { .. }
            | Op::BufferMove { .. }
            | Op::BufferPrepend { .. }
            | Op::BufferExtend { .. }
            | Op::BufferConcat { .. }
            | Op::BufferReserve { .. }
            | Op::BufferDifference { .. }
            | Op::BufferRepeat { .. }
            | Op::BufferRoom { .. }
            | Op::BufferAt { .. }
            | Op::BufferField { .. }
            | Op::Keep { .. }
            | Op::Claim { .. }
            | Op::Release { .. } => return None,
        })
    }
}
