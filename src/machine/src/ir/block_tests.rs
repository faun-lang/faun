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
    for program in [blocks::checked(), blocks::searched()] {
        assert_eq!(returned(&program, 64), BigUint::ZERO);
    }
}

#[test]
fn writes_out_every_case_as_loops_at_each_word() {
    for program in [blocks::checked(), blocks::searched()] {
        for word_bits in [16, 32, 64] {
            for words in [Words::Anywhere { word_bits }, Words::Aligned { word_bits }] {
                let expanded = expand_blocks(&program, Native::NOTHING, words);
                assert!(!has_blocks(&expanded));
                super::validate(&expanded).expect("a valid expansion");
                assert_eq!(returned(&expanded, word_bits), BigUint::ZERO, "{words:?}");
            }
        }
    }
}

#[test]
fn keeps_copies_and_fills_for_a_target_that_selects_them() {
    let words = Words::Anywhere { word_bits: 64 };
    let expanded = expand_blocks(&blocks::checked(), Native::moving(Placement::Inline), words);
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
fn keeps_searches_and_writes_out_comparisons_for_a_target_that_selects_searches() {
    use super::block::BlockKind;
    let words = Words::Anywhere { word_bits: 64 };
    let native = Native::moves_and_searches(Placement::Inline);
    let expanded = expand_blocks(&blocks::checked(), native, words);
    let kinds: Vec<_> = expanded
        .ops
        .iter()
        .filter_map(|op| match op {
            Op::Block { block, .. } => Some(block.kind),
            _ => None,
        })
        .collect();
    assert!(kinds.iter().any(|kind| matches!(kind, BlockKind::Find(_))));
    assert!(
        !kinds
            .iter()
            .any(|kind| matches!(kind, BlockKind::Difference | BlockKind::Equal))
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
        let count = b.constant(Class::fixed(8), 3);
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
    let expanded = expand_blocks(&program, Native::NOTHING, Words::Anywhere { word_bits: 64 });
    super::validate(&expanded).unwrap();
    assert_eq!(expanded.function(main).body(), Some(root));
    assert_eq!(
        program.walk(root).next_back(),
        expanded.walk(root).next_back()
    );
    assert_eq!(returned(&expanded, 64), BigUint::from(6_u8));
}

#[test]
fn equal_compares_the_final_partial_word_without_reading_past_the_end() {
    use super::Class;
    use super::block::{Block, BlockKind};

    for len in [0_usize, 1, 3, 4, 5, 7, 8, 9, 15, 16, 17, 23, 32, 33] {
        for changed in [0, len / 2, len.saturating_sub(1), len] {
            let (mut program, main) = Program::new("main");
            let mut bytes = vec![42; len];
            let left = program.global(&bytes);
            if changed < len {
                bytes[changed] = 7;
            }
            let right = program.global(&bytes);
            program.define(main, |b, _| {
                let first = b.address_of(left);
                let second = b.address_of(right);
                let count = b.constant(Class::Word, u64::try_from(len).unwrap());
                let equal = b
                    .block(Block::new(BlockKind::Equal), &[first, second, count])
                    .unwrap();
                b.ret(&[equal]);
            });
            for word_bits in [32, 64] {
                let expanded =
                    expand_blocks(&program, Native::NOTHING, Words::Anywhere { word_bits });
                super::validate(&expanded).unwrap();
                assert_eq!(
                    returned(&expanded, word_bits),
                    BigUint::from(u8::from(changed == len)),
                    "{word_bits} bits, {len} bytes, changed {changed}"
                );
            }
        }
    }
}

#[test]
fn copies_a_word_in_one_piece() {
    use super::Class;
    use super::block::{Block, BlockKind, Overlap};

    for word_bits in [16, 32, 64] {
        let (mut program, main) = Program::new("main");
        let source = program.global(&[42; 8]);
        let destination = program.global(&[0; 8]);
        program.define(main, |b, _| {
            let from = b.address_of(source);
            let to = b.address_of(destination);
            let bytes = b.constant(Class::Word, u64::from(word_bits / 8));
            let copy = Block::new(BlockKind::Copy(Overlap::Disjoint));
            b.block(copy, &[from, to, bytes]);
            b.ret(&[bytes]);
        });
        let words = Words::Anywhere { word_bits };
        let expanded = expand_blocks(&program, Native::moving(Placement::Inline), words);
        let ops = &expanded.ops;
        assert_eq!(
            ops.iter()
                .filter(|op| matches!(op, Op::Load { .. }))
                .count(),
            1
        );
        assert_eq!(
            ops.iter()
                .filter(|op| matches!(op, Op::Store { .. }))
                .count(),
            1
        );
    }
}

#[test]
fn word_search_finds_the_first_match_including_the_overlapping_tail() {
    use super::block::{BlockKind, Match};
    let among = |test: fn(u8) -> bool| {
        BlockKind::Find(Match::Among(barb::ByteSet::of(test).expect("a set")))
    };
    for word_bits in [32, 64] {
        for kind in [
            among(|byte| byte == b'!' || byte == 255),
            among(|byte| byte < 42 || byte == b'+' || byte > 127),
            BlockKind::Find(Match::Above),
            BlockKind::Find(Match::Equal),
            BlockKind::Difference,
        ] {
            for len in 0..=17 {
                for first in 0..=len {
                    assert_eq!(
                        search_result(kind, word_bits, len, first),
                        BigUint::from(first),
                        "{kind:?} {word_bits} {len}"
                    );
                }
            }
        }
    }
}

fn search_result(
    kind: super::block::BlockKind,
    word_bits: u16,
    len: usize,
    first: usize,
) -> BigUint {
    use super::{
        Class, WordWidth,
        block::{Block, BlockKind, Match, expand_owned},
    };
    let (mut p, main) = Program::new("main");
    p.bind_word(WordWidth::new(word_bits)).unwrap();
    let mut bytes = vec![42; len];
    let other = p.global(&bytes);
    bytes[first..].fill(255);
    let data = p.global(&bytes);
    p.define(main, |b, _| {
        let start = b.address_of(data);
        let count = b.constant(Class::fixed(8), u64::try_from(len).unwrap());
        let args = match kind {
            BlockKind::Difference => [start, b.address_of(other), count],
            BlockKind::Find(matching) => {
                let key = match matching {
                    Match::Above => 127,
                    Match::Equal => 255,
                    Match::Among(_) => 0,
                    Match::Pair => 0xffff,
                };
                let [_, _, class] = Block::new(kind).operand_classes();
                [start, count, b.constant(class, key)]
            }
            _ => unreachable!(),
        };
        let found = b.block(Block::new(kind), &args).unwrap();
        b.ret(&[found]);
    });
    expand_owned(
        &mut p,
        Native::NOTHING,
        Words::Anywhere { word_bits },
        barb::Counts::ALL,
    );
    super::validate(&p).unwrap();
    returned(&p, word_bits)
}

/// The copy has a length of exactly five, and it is written as loops. Their
/// counters must have the class of a word. If they had the length's class, a
/// later pass would treat them as always five.
#[test]
fn counts_a_copy_of_a_known_count_in_words() {
    use super::block::{Block, BlockKind, Overlap};
    use super::{Class, Width};

    let exactly = Class::Bounded(barb::Bounds::at(5));
    let (mut program, main) = Program::new("main");
    let bytes = program.global(&[1, 2, 3, 4, 5, 0, 0, 0, 0, 0]);
    program.define(main, |b, _| {
        let start = b.address_of(bytes);
        let five = b.constant(Class::Word, 5);
        let from = b.convert(Class::Word, start);
        let to = b.binary(super::Binary::Add, from, five);
        let to = b.convert(Class::Address, to);
        let count = b.constant(exactly, 5);
        b.block(
            Block::new(BlockKind::Copy(Overlap::DisjointShort)),
            &[start, to, count],
        );
        let last = b.load(Width::Byte, to, super::Offset::Bytes(4));
        b.ret(&[last]);
    });
    for words in [
        Words::Anywhere { word_bits: 64 },
        Words::Aligned { word_bits: 64 },
    ] {
        let expanded = expand_blocks(&program, Native::NOTHING, words);
        super::validate(&expanded).unwrap();
        let counted = (0..expanded.values_count())
            .map(super::ValueId::at)
            .filter(|&value| expanded.class(value) == exactly)
            .count();
        assert_eq!(counted, 1, "only the count is of its class");
        assert_eq!(returned(&expanded, 64), BigUint::from(5_u8));
    }
}
