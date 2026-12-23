//! The high word of a product of two words, written as the products of
//! their halves where a target has no instruction multiplying two words
//! into two.
//!
//! A natural's digits are multiplied a word by a word, and the runtime asks
//! for the product's two words as its high word and then its product at the
//! word. A target with such an instruction answers both from it; one without
//! has the high word evaluated of the halves of each, a word holding any
//! product of two halves, which evaluates the low word too: a product of
//! the same two words after it is that.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Op, Program, ValueId};

/// `program` with each high word of a product written as the products of
/// halves of words `word_bits` wide.
#[must_use]
pub fn expand_high_products(program: &Program, word_bits: u16) -> Program {
    let needed = program.ops.iter().any(|op| {
        matches!(
            op,
            Op::Binary {
                op: Binary::MulHigh,
                ..
            }
        )
    });
    if !needed {
        return program.clone();
    }
    rewrite::rebuild(
        program,
        &mut Halves {
            word_bits,
            lows: HashMap::default(),
        },
    )
}

struct Halves {
    word_bits: u16,
    /// The low word each pair of words' high word evaluated, by the pair
    /// as rewritten.
    lows: HashMap<(ValueId, ValueId), ValueId>,
}

impl Pass for Halves {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Binary { op, left, right } = op else {
            return false;
        };
        let (x, y) = (rebuild.value(left), rebuild.value(right));
        match op {
            Binary::MulHigh => {
                let super::digits::WideProduct { low, high } =
                    super::digits::mul_halves(b, x, y, self.word_bits);
                self.lows.insert((x, y), low);
                rebuild.stands_for(results[0], high);
                true
            }
            // Only a product at the word is the low word.
            Binary::Mul if b.class(x) == super::Class::Word && b.class(y) == super::Class::Word => {
                let Some(&low) = self.lows.get(&(x, y)) else {
                    return false;
                };
                rebuild.stands_for(results[0], low);
                true
            }
            _ => false,
        }
    }
}
