//! Computes the high word of a product from the products of half words, for a
//! target without an instruction for it.
//!
//! The runtime multiplies naturals one word at a time. For each pair of words
//! it reads the high word of the product, and then the low word. Some targets
//! have an instruction that gives both. On the others, this pass splits each
//! word in half, because a word can hold the product of two halves. This also
//! gives the low word, so a later multiplication of the same two words reuses
//! it.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Op, Program, ValueId};

/// Rewrites each high product in `program`. `word_bits` is the width of the
/// target's word.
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
    /// The low word of each product computed so far. The key is the pair of
    /// factors, as values of the new program.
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
            // A product in a narrower class isn't the low word.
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
