//! Naturals known to fit one machine word, and where the word is.

use std::collections::BTreeMap;

use super::{Class, Op, Program, ValueId};

/// The scalar or literal that exactly represents a natural.
#[derive(Clone, Copy)]
pub(super) enum Word {
    Scalar(ValueId),
    Constant(u64),
}

/// Every natural a program makes from a scalar or knows as a word-sized
/// constant, by the value that is it.
pub(super) fn word_values(source: &Program, word_bits: u16) -> BTreeMap<ValueId, Word> {
    let mut words = BTreeMap::new();
    // Each word written as a constant, so a natural made from one is known
    // as that constant rather than as the word holding it.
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
