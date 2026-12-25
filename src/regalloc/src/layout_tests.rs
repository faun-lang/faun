use crate::layout::order;
use crate::registers::{Block, BlockId, Code, Function, Inst, Terminator, VReg};
use crate::{FunctionId, Register};
use barb::index::{Pool, Range};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reg {
    Only,
    Scratch,
}

impl Register for Reg {
    fn number(self) -> u8 {
        match self {
            Self::Only => 0,
            Self::Scratch => 1,
        }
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
        registers: vec![Reg::Only],
        copy_scratch: Reg::Scratch,
        deferred: Vec::new(),
        rounds: Vec::new(),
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
/// and the arm leaving, with what it goes on to, follows the head.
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
    assert_eq!(indices(&order(&code)), [0, 3, 5, 6, 7, 1, 2, 4]);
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

/// The arms within an arm go before the other arm and where both meet.
#[test]
fn arms_stay_whole() {
    let code = code(&[
        To::Branch(1, 2),
        To::Branch(4, 5),
        To::Jump(3),
        To::Return,
        To::Jump(6),
        To::Jump(6),
        To::Jump(3),
    ]);
    assert_eq!(indices(&order(&code)), [0, 1, 4, 5, 6, 2, 3]);
}

/// A loop left from within it goes before what follows it, whichever arm
/// leaves.
#[test]
fn loop_stays_whole() {
    for leaving in [To::Branch(2, 5), To::Branch(5, 2)] {
        let code = code(&[
            To::Jump(1),
            leaving,
            To::Return,
            To::Jump(1),
            To::Return,
            To::Jump(3),
        ]);
        assert_eq!(indices(&order(&code)), [0, 5, 3, 1, 2, 4]);
    }
}

/// `code` with one instruction in each of `blocks`, reading a value where
/// the flag beside it says so.
fn with_instructions(mut code: Code<Reg>, blocks: &[(usize, bool)]) -> Code<Reg> {
    code.operands.push(VReg::at(0));
    for &(block, reads) in blocks {
        let id = code.instructions.push(Inst {
            operands: Range::of(0, usize::from(reads)),
            result: Some(VReg::at(0)),
            specs: Range::EMPTY,
            scratch: crate::RegSet::EMPTY,
            clobbers: crate::RegSet::EMPTY,
            calls: None,
        });
        code.blocks[BlockId::at(block)].instructions = Range::of(code.order.len(), 1);
        code.order.push(id);
    }
    code
}

/// A read or a constant: the read goes on to where they meet, and jumps
/// over nothing.
#[test]
fn constant_arm_precedes_the_arm_that_reads() {
    let arms = || code(&[To::Branch(1, 2), To::Jump(3), To::Jump(3), To::Return]);
    let read_first = with_instructions(arms(), &[(1, true), (2, false)]);
    assert_eq!(indices(&order(&read_first)), [0, 2, 1, 3]);
    let constant_first = with_instructions(arms(), &[(1, false), (2, true)]);
    assert_eq!(indices(&order(&constant_first)), [0, 1, 2, 3]);
}

/// Nothing says which of two arms alike is taken more, so they stay.
#[test]
fn arms_alike_stay() {
    for reads in [true, false] {
        let arms = code(&[To::Branch(1, 2), To::Jump(3), To::Jump(3), To::Return]);
        let alike = with_instructions(arms, &[(1, reads), (2, reads)]);
        assert_eq!(indices(&order(&alike)), [0, 1, 2, 3]);
    }
}
