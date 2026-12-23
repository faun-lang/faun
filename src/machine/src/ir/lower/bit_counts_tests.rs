//! A count wider than a word reads every word of what it counts, however
//! few bits the value is known to fit.

use num_bigint::BigUint;

use super::{CountMethod, CountPlan, bits_counted};
use crate::ir::evaluate::{self, RejectHost};
use crate::ir::split_tests::program;
use crate::ir::{Class, Layout, split, validate};

/// The `count` of `value`, which is known to fit `known` bits, as the
/// machine `plan` is for computes it.
fn counted(count: barb::BitCount, plan: CountPlan, known: u16, value: u64) -> BigUint {
    let (whole, test) = program(&[Class::fixed(known)], &[Class::fixed(7)], |b, args| {
        vec![bits_counted(b, count, args[0], plan)]
    });
    let mut words = split(&whole, plan.word, plan.word);
    words
        .bind_layout(Layout {
            word_bits: plan.word,
        })
        .expect("a layout the program allows");
    validate(&words).unwrap_or_else(|error| panic!("{count} of {known} bits: {error}"));
    let config = evaluate::Config {
        word_bits: plan.word,
        ..evaluate::Config::default()
    };
    evaluate::evaluate(&words, test, &[value.into()], config, &mut RejectHost)
        .expect("an evaluation")
        .returned()
        .expect("a count")[0]
        .clone()
}

#[test]
fn counts_value_known_narrower_at_count_width() {
    let counts = [
        barb::Count::Ones,
        barb::Count::LeadingZeros,
        barb::Count::TrailingZeros,
    ];
    for (word, bits) in [(16, 32), (16, 64), (32, 64)] {
        for method in [CountMethod::Native, CountMethod::Software] {
            for count in counts {
                let count = barb::BitCount { count, bits };
                for known in [1, 8, word] {
                    let top = 1 << (known - 1);
                    for value in [0, 1, top, top | 1, (top << 1) - 1] {
                        let value = value & ((top << 1) - 1);
                        assert_eq!(
                            counted(count, CountPlan { word, method }, known, value),
                            count.calculate(value).into(),
                            "{count} of {value:#x} on {word}-bit words"
                        );
                    }
                }
            }
        }
    }
}
