use crate::layout::order;
use crate::registers::{Block, BlockId, Code, Function, Terminator, VReg};
use crate::{FunctionId, Register};
use barb::index::{Pool, Range};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Reg;

impl Register for Reg {
    fn number(self) -> u8 {
        0
    }
}

enum To {
    Jump(usize),
    Branch(usize, usize),
    Return,
}

fn terminator(to: &To) -> Terminator<Reg> {
    match *to {
        To::Jump(target) => Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        },
        To::Branch(then_target, else_target) => Terminator::Branch {
            condition: VReg::at(0),
            allowed: crate::RegSet::EMPTY,
            then_target: BlockId::at(then_target),
            then_args: Range::EMPTY,
            else_target: BlockId::at(else_target),
            else_args: Range::EMPTY,
        },
        To::Return => Terminator::Return {
            values: Range::EMPTY,
            registers: &[],
            becomes: None,
        },
    }
}

fn code(blocks: &[To]) -> Code<Reg> {
    Code {
        values: 1,
        operands: Vec::new(),
        instructions: Pool::default(),
        specs: Vec::new(),
        order: Vec::new(),
        block_params: Vec::new(),
        block_param_specs: Vec::new(),
        blocks: blocks
            .iter()
            .map(|to| Block {
                owner: FunctionId::at(0),
                params: Range::EMPTY,
                instructions: Range::EMPTY,
                terminator: terminator(to),
            })
            .collect(),
        functions: vec![Function {
            source: FunctionId::at(0),
            entry: BlockId::at(0),
        }],
        registers: vec![Reg],
        copy_scratch: None,
        rare: Vec::new(),
        rounds: Vec::new(),
        calls: None,
    }
}

fn indices(order: &[BlockId]) -> Vec<usize> {
    order.iter().map(|block| block.index()).collect()
}

/// A loop tested where it goes round: the arm going round is put before
/// the head, and the arm leaving after the branch.
#[test]
fn arm_going_round_precedes_head() {
    let code = code(&[
        To::Jump(1),
        To::Branch(2, 3),
        To::Jump(1),
        To::Jump(4),
        To::Return,
    ]);
    assert_eq!(indices(&order(&code)), [0, 2, 1, 3, 4]);
}

/// A loop tested where it begins: the head follows the block going round,
/// and the arm leaving follows the head.
#[test]
fn head_test_follows_block_going_round() {
    let code = code(&[
        To::Jump(1),
        To::Branch(2, 3),
        To::Jump(4),
        To::Branch(5, 6),
        To::Return,
        To::Jump(7),
        To::Jump(7),
        To::Jump(1),
    ]);
    assert_eq!(indices(&order(&code)), [0, 3, 4, 5, 6, 7, 1, 2]);
}

/// A head that does not test and a join going round: nothing is gained by
/// moving either.
#[test]
fn loop_without_test_stays() {
    let code = code(&[
        To::Jump(1),
        To::Branch(2, 3),
        To::Jump(4),
        To::Jump(4),
        To::Branch(1, 5),
        To::Return,
    ]);
    assert_eq!(indices(&order(&code)), [0, 1, 2, 3, 4, 5]);
}
