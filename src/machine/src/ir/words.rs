//! Finds naturals that are known to fit in one machine word.

use std::collections::BTreeMap;

use super::{Class, Op, Program, ValueId};

/// The number or constant that equals a natural.
#[derive(Clone, Copy)]
pub(super) enum Word {
    Scalar(ValueId),
    Constant(u64),
}

/// Returns the naturals that are converted from a number of at most a word, or
/// are constants that fit in one.
pub(super) fn word_values(source: &Program, word_bits: u16) -> BTreeMap<ValueId, Word> {
    let mut words = BTreeMap::new();
    // The constants that aren't naturals. A natural converted from one is
    // recorded as the constant itself.
    let mut constants = BTreeMap::new();
    for body in source.functions().iter().filter_map(super::Function::body) {
        for (op, results) in source.walk_within(body) {
            let [result] = results[..] else {
                continue;
            };
            if source.class(result) != Class::Natural {
                if let Op::Constant { value } = *op {
                    constants.insert(result, value);
                }
                continue;
            }
            match *op {
                Op::Convert { value } if let Some(&constant) = constants.get(&value) => {
                    words.insert(result, Word::Constant(constant));
                }
                Op::Convert { value }
                    if source.class(value) == Class::Word
                        || source
                            .class(value)
                            .width()
                            .is_some_and(|bits| bits <= word_bits) =>
                {
                    words.insert(result, Word::Scalar(value));
                }
                Op::Constant { value } if value.bit_width() <= u32::from(word_bits) => {
                    words.insert(result, Word::Constant(value));
                }
                _ => {}
            }
        }
    }
    words
}
