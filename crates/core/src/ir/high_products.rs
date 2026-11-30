//! The high word of a product of two words, written as the products of
//! their halves where a target has no instruction multiplying two words
//! into two.
//!
//! A natural's digits are multiplied a word by a word, and the runtime asks
//! for the product's two words as a product at the word and its high word.
//! A target with such an instruction answers both from it; one without has
//! the high word worked out of the halves of each, a word holding any
//! product of two halves.

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Op, Program, ValueId};

/// `program` with each high word of a product written as the products of
/// halves of words `word_bits` wide.
#[must_use]
pub fn expand_high_products(program: &Program, word_bits: u16) -> Program {
    let asked = program.ops.iter().any(|op| {
        matches!(
            op,
            Op::Binary {
                op: Binary::MulHigh,
                ..
            }
        )
    });
    if !asked {
        return program.clone();
    }
    rewrite::rebuild(program, &mut Halves { word_bits })
}

struct Halves {
    word_bits: u16,
}

impl Pass for Halves {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Binary {
            op: Binary::MulHigh,
            left,
            right,
        } = op
        else {
            return false;
        };
        let (x, y) = (rebuild.value(left), rebuild.value(right));
        let high = super::digits::high_of_halves(b, x, y, self.word_bits);
        rebuild.stands_for(results[0], high);
        true
    }
}
