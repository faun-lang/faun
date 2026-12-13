use super::block::{Native, Placement, Words, expand_blocks};
use super::evaluate::{self, Config, RejectHost};
use super::{Op, Program};
use crate::programs::blocks;
use num_bigint::BigUint;

fn returned(program: &Program, word_bits: u16) -> BigUint {
    let config = Config {
        word_bits,
        fuel: 10_000_000,
        ..Config::default()
    };
    let evaluation = evaluate::evaluate(program, program.entry(), &[], config, &mut RejectHost)
        .expect("the cases to run");
    evaluation.returned().expect("a returned status")[0].clone()
}

fn has_blocks(program: &Program) -> bool {
    program.ops.iter().any(|op| matches!(op, Op::Block { .. }))
}

#[test]
fn runs_every_case_as_its_meaning_says() {
    assert_eq!(returned(&blocks::checked(), 64), BigUint::ZERO);
}

#[test]
fn writes_out_every_case_as_loops_at_each_word() {
    for word_bits in [16, 32, 64] {
        for words in [Words::Anywhere { word_bits }, Words::Aligned { word_bits }] {
            let expanded = expand_blocks(&blocks::checked(), Native::Nothing, words);
            assert!(!has_blocks(&expanded));
            super::validate(&expanded).expect("a valid expansion");
            assert_eq!(returned(&expanded, word_bits), BigUint::ZERO, "{words:?}");
        }
    }
}

#[test]
fn keeps_copies_and_fills_for_a_target_that_selects_them() {
    let words = Words::Anywhere { word_bits: 64 };
    let expanded = expand_blocks(&blocks::checked(), Native::Moves(Placement::Inline), words);
    let kept = expanded
        .ops
        .iter()
        .filter(|op| matches!(op, Op::Block { block, .. } if block.writes()));
    assert!(kept.count() > 0);
    assert!(
        !expanded
            .ops
            .iter()
            .any(|op| matches!(op, Op::Block { block, .. } if !block.writes()))
    );
    assert_eq!(returned(&expanded, 64), BigUint::ZERO);
}

#[test]
fn rejects_a_disjoint_copy_whose_runs_overlap() {
    use super::Class;
    use super::block::{Block, BlockKind, Overlap};
    let (mut program, main) = Program::new("main");
    let run = program.global(&[0; 16]);
    program.define(main, |b, _| {
        let from = b.address_of(run);
        let at = b.convert(Class::Word, from);
        let one = b.constant(Class::Word, 1);
        let to = b.binary(super::Binary::Add, at, one);
        let to = b.convert(Class::Address, to);
        let bytes = b.constant(Class::Word, 4);
        b.block(
            Block::new(BlockKind::Copy(Overlap::Disjoint)),
            &[from, to, bytes],
        );
        b.ret(&[one]);
    });
    let config = Config::default();
    assert!(evaluate::evaluate(&program, main, &[], config, &mut RejectHost).is_err());
}

#[test]
fn expanding_a_search_keeps_the_result_and_later_values() {
    use super::Class;
    use super::block::{Block, BlockKind, Match};

    let (mut program, main) = Program::new("main");
    let bytes = program.global(&[1, 2, 3]);
    program.define(main, |b, _| {
        let start = b.address_of(bytes);
        let count = b.constant(Class::Word, 3);
        let byte = b.constant(Class::fixed(8), 2);
        let found = b
            .block(
                Block::new(BlockKind::Find(Match::Equal)),
                &[start, count, byte],
            )
            .unwrap();
        let more = b.constant(Class::Word, 5);
        let sum = b.binary(super::Binary::Add, found, more);
        b.ret(&[sum]);
    });
    let root = program.function(main).body().unwrap();
    let expanded = expand_blocks(&program, Native::Nothing, Words::Anywhere { word_bits: 64 });
    super::validate(&expanded).unwrap();
    assert_eq!(expanded.function(main).body(), Some(root));
    assert_eq!(
        program.walk(root).next_back(),
        expanded.walk(root).next_back()
    );
    assert_eq!(returned(&expanded, 64), BigUint::from(6_u8));
}
