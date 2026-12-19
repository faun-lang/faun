//! A branch that answers the fields of one packed word from one arm and
//! constants from the other answers the word instead, and its fields are
//! read from the word after the branch.
//!
//! A record packed into one word, read as `list.get(i).ok_or(default)`,
//! lowers to an arm that takes every field out of the word and one that
//! answers the default's fields. Every field is then held apart past the
//! join, read or not. Answering the word, and the default packed into a
//! constant, holds one value there, and each field costs only where a later
//! pass places its read.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::common::keeps_memory;
use super::definitions::Definitions;
use super::model::{Exit, Terminator};
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Direction, Op, Program, RegionId, ValueId, Width};

/// A field taken from `word`: `bits` wide from bit `shift` up.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Field {
    word: ValueId,
    shift: u16,
    bits: u16,
    /// The class the arm answered the field at.
    class: Class,
}

/// One branch to rewrite: which of its results are fields of one word, and
/// what each arm answers in their place.
struct Join {
    /// The places of the results read from the word, each with its field.
    fields: Vec<(usize, Field)>,
    /// The arm answering the word.
    word_arm: RegionId,
    /// The word every field of the other arm's constants packs into.
    packed: u64,
}

/// `source` with each branch that answers the fields of one word from one
/// arm and constants from the other answering the word, if any does.
#[must_use]
pub(super) fn packed_joins(source: &Program, word_bits: u16) -> Option<Program> {
    let definitions = source.definitions();
    let mut joins = HashMap::default();
    for region in source.regions.ids() {
        let mut read: Option<HashSet<ValueId>> = None;
        for (op, results) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
                && let Some(join) =
                    join(source, &definitions, [then_region, else_region], word_bits)
            {
                let read = read.get_or_insert_with(|| read_directly(source, region));
                let deferred = join
                    .fields
                    .iter()
                    .filter(|&&(at, _)| !read.contains(&results[at]))
                    .count();
                if deferred >= DEFERRED {
                    joins.insert(then_region, join);
                }
            }
        }
    }
    if joins.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(source, &mut Rejoin { joins }))
}

/// How many fields the branch must answer that nothing reads before a
/// later branch's arms, for answering the word to pay. Answering a word
/// whose fields are all read straight after the branch only moves where
/// they are taken out, and holds the word beside them: deltablue's
/// constraint walk ran 1% more instructions for it.
const DEFERRED: usize = 2;

/// The values `region` reads itself, and not in the arms or loops it holds.
fn read_directly(source: &Program, region: RegionId) -> HashSet<ValueId> {
    let mut read: HashSet<ValueId> = source
        .walk(region)
        .flat_map(|(op, _)| source.operands(op))
        .collect();
    read.extend(source.outgoing(region).iter().copied());
    read
}

/// The rewrite of the branch with arms `arms`, where one answers at least
/// two fields of one word, and the other constants that fit them.
fn join(
    source: &Program,
    definitions: &Definitions<'_>,
    arms: [RegionId; 2],
    word_bits: u16,
) -> Option<Join> {
    let yields = arms.map(|arm| {
        let terminator = source.region(arm).terminator?;
        (terminator.exit == Exit::Yield).then(|| source.values(terminator.values))
    });
    let [Some(then_values), Some(else_values)] = yields else {
        return None;
    };
    if then_values.len() < 2 {
        return None;
    }
    [(0, then_values, else_values), (1, else_values, then_values)]
        .into_iter()
        .find_map(|(word_arm, words, constants)| {
            let fields: Vec<(usize, Field, u64)> = words
                .iter()
                .zip(constants)
                .enumerate()
                .filter_map(|(at, (&value, &constant))| {
                    let field = field(source, definitions, arms[word_arm], value, word_bits)?;
                    let Some(Op::Constant { value: number }) = definitions.op(constant) else {
                        return None;
                    };
                    (number >> field.bits == 0 || field.bits >= 64).then_some((at, field, number))
                })
                .collect();
            let word = most_common_word(&fields)?;
            let fields: Vec<_> = fields.into_iter().filter(|f| f.1.word == word).collect();
            let packed = pack(&fields)?;
            Some(Join {
                fields: fields
                    .into_iter()
                    .map(|(at, field, _)| (at, field))
                    .collect(),
                word_arm: arms[word_arm],
                packed,
            })
        })
}

/// The word that at least two of `fields` are taken from, the most if
/// several are.
fn most_common_word(fields: &[(usize, Field, u64)]) -> Option<ValueId> {
    let mut counts: HashMap<ValueId, usize> = HashMap::default();
    for &(_, field, _) in fields {
        *counts.entry(field.word).or_default() += 1;
    }
    let (word, count) = counts
        .into_iter()
        .max_by_key(|&(word, count)| (count, std::cmp::Reverse(word.index())))?;
    (count >= 2).then_some(word)
}

/// The word holding each field's constant in its place, where the fields
/// agree on every bit they share.
fn pack(fields: &[(usize, Field, u64)]) -> Option<u64> {
    let mut packed = 0u64;
    for &(_, field, number) in fields {
        packed |= number.checked_shl(u32::from(field.shift))?;
    }
    fields
        .iter()
        .all(|&(_, field, number)| extract(packed, field) == number)
        .then_some(packed)
}

fn extract(word: u64, field: Field) -> u64 {
    let shifted = word.checked_shr(u32::from(field.shift)).unwrap_or(0);
    if field.bits >= 64 {
        shifted
    } else {
        shifted & ((1 << field.bits) - 1)
    }
}

/// The field of a word that `value` is, where `arm` takes it out of one:
/// a conversion to a narrower class of the word or of the word shifted
/// down, or a narrower load of where `arm` loads the word from.
fn field(
    source: &Program,
    definitions: &Definitions<'_>,
    arm: RegionId,
    value: ValueId,
    word_bits: u16,
) -> Option<Field> {
    let class = source.class(value);
    let bits = class.width().filter(|&bits| bits < word_bits)?;
    if !matches!(class, Class::Bounded(bounds) if bounds.low == 0) || source.fitted.contains(&value)
    {
        return None;
    }
    let is_word = |value: ValueId| source.class(value) == Class::Word;
    match definitions.op(value)? {
        Op::Convert { value: converted } if is_word(converted) => {
            let (word, shift) = match definitions.op(converted) {
                Some(Op::Shift {
                    direction: Direction::Down,
                    value: word,
                    by,
                }) if is_word(word) && by < word_bits => (word, by),
                _ => (converted, 0),
            };
            Some(Field {
                word,
                shift,
                bits,
                class,
            })
        }
        Op::Load {
            width,
            address,
            offset,
        } if width != Width::Word && bits == 8 * width.bytes(word_bits) => {
            let word = loaded_word(source, arm, value, (address, offset))?;
            Some(Field {
                word,
                shift: 0,
                bits,
                class,
            })
        }
        _ => None,
    }
}

/// A word `arm` loads from where `narrow` is loaded, with nothing between
/// the two loads that could write there. Every target is little-endian, so
/// the narrow load is the word's lowest bits.
fn loaded_word(
    source: &Program,
    arm: RegionId,
    narrow: ValueId,
    (address, offset): (ValueId, super::Offset),
) -> Option<ValueId> {
    let mut word = None;
    for (&op, results) in source.walk(arm) {
        if results.contains(&narrow) {
            return word;
        }
        match op {
            Op::Load {
                width: Width::Word,
                address: from,
                offset: at,
            } if from == address && at == offset => word = Some(results[0]),
            op if !keeps_memory(op) => word = None,
            _ => {}
        }
    }
    None
}

struct Rejoin {
    joins: HashMap<RegionId, Join>,
}

impl Pass for Rejoin {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = op
        else {
            return false;
        };
        let Some(join) = self.joins.remove(&then_region) else {
            return false;
        };
        let source = rebuild.source();
        let taken = |at: usize| join.fields.iter().any(|&(place, _)| place == at);
        let mut classes: Vec<Class> = (0..results.len())
            .filter(|&at| !taken(at))
            .map(|at| source.class(results[at]))
            .collect();
        classes.push(Class::Word);
        let pass = std::cell::RefCell::new(&mut *self);
        let arm = |b: &mut Builder, region: RegionId| {
            for (op, results) in source.walk(region) {
                let mut pass = pass.borrow_mut();
                if !pass.op(rebuild, b, *op, results) {
                    rebuild.copy(b, *op, results, &mut **pass);
                }
            }
            answer(rebuild, b, &join, region);
        };
        let fresh = b.if_(
            rebuild.value(condition),
            &classes,
            |b| arm(b, then_region),
            |b| arm(b, else_region),
        );
        read_fields(rebuild, b, &join, results, &fresh);
        true
    }
}

/// Leave `arm` answering what it answered but the fields, and then the
/// word, or the constant the other arm's fields pack into.
fn answer(rebuild: &Rebuild<'_>, b: &mut Builder, join: &Join, arm: RegionId) {
    let source = rebuild.source();
    let terminator: Terminator = source.region(arm).terminator.expect("an arm yields");
    let values = source.values(terminator.values);
    let mut answered: Vec<ValueId> = (0..values.len())
        .filter(|&at| !join.fields.iter().any(|&(place, _)| place == at))
        .map(|at| rebuild.value(values[at]))
        .collect();
    answered.push(if arm == join.word_arm {
        rebuild.value(join.fields[0].1.word)
    } else {
        b.constant(Class::Word, join.packed)
    });
    b.leave(Exit::Yield, &answered);
}

/// Name each of `results` by what the rewritten branch answers, `fresh`,
/// reading each field from the word it answers last.
fn read_fields(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    join: &Join,
    results: &[ValueId],
    fresh: &[ValueId],
) {
    let word = *fresh.last().expect("the word answered");
    let mut kept = fresh.iter();
    for (at, &result) in results.iter().enumerate() {
        match join.fields.iter().find(|&&(place, _)| place == at) {
            Some(&(_, field)) => {
                let read = read_field(b, word, field);
                let class = rebuild.source().class(result);
                rebuild.stands_for(result, b.fit_word(class, read));
            }
            None => rebuild.stands_for(result, *kept.next().expect("a kept result")),
        }
    }
}

fn read_field(b: &mut Builder, word: ValueId, field: Field) -> ValueId {
    let shifted = if field.shift == 0 {
        word
    } else {
        b.shift(Class::Word, Direction::Down, word, field.shift)
    };
    b.convert(field.class, shifted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Offset, test_support::returned, validate};

    /// A program returning the sum of three fields of a word in the image,
    /// or of `defaults` where `taken` is zero: two in its low and high
    /// bytes, read by a narrow load and by a shift, and one a constant
    /// conversion of the word. Only a later branch's arm reads the fields
    /// but the first.
    fn fields_or_defaults(taken: u64, defaults: [u64; 3]) -> (Program, super::super::FunctionId) {
        let (mut p, main) = Program::new("main");
        let data = p.global(&0x5a00_0000_0000_0312_u64.to_le_bytes());
        p.define(main, |b, _| {
            let condition = b.constant(Class::Word, taken);
            let classes = [Class::fixed(8), Class::fixed(16), Class::fixed(4)];
            let fields = b.if_(
                condition,
                &classes,
                |b| {
                    let fields = taken_out(b, data);
                    b.yield_(&fields);
                },
                |b| {
                    let constants: Vec<_> = defaults
                        .into_iter()
                        .zip(classes)
                        .map(|(value, class)| {
                            let word = b.constant(Class::Word, value);
                            b.convert(class, word)
                        })
                        .collect();
                    b.yield_(&constants);
                },
            );
            let summed = b.if_(
                condition,
                &[Class::Word],
                |b| {
                    let sum = sum(b, &fields);
                    b.yield_(&[sum]);
                },
                |b| b.yield_(&[fields[0]]),
            );
            b.ret(&summed);
        });
        (p, main)
    }

    /// The low byte of the word at `data`, its top byte, and its low four
    /// bits.
    fn taken_out(b: &mut Builder, data: super::super::DataId) -> [ValueId; 3] {
        let address = b.address_of(data);
        let word = b.load(Width::Word, address, Offset::Bytes(0));
        let low = b.load_as(Width::Byte, address, Offset::Bytes(0), Class::fixed(8));
        let shifted = b.shift(Class::Word, Direction::Down, word, 56);
        let high = b.convert(Class::fixed(16), shifted);
        let nibble = b.convert(Class::fixed(4), word);
        [low, high, nibble]
    }

    fn sum(b: &mut Builder, fields: &[ValueId]) -> ValueId {
        let words: Vec<_> = fields.iter().map(|&f| b.convert(Class::Word, f)).collect();
        words[1..].iter().fold(words[0], |sum, &word| {
            b.binary(super::super::Binary::Add, sum, word)
        })
    }

    fn branch_results(p: &Program, main: super::super::FunctionId) -> Vec<Class> {
        let body = p.function(main).body().unwrap();
        p.walk(body)
            .find(|(op, _)| matches!(op, Op::If { .. }))
            .map(|(_, results)| results.iter().map(|&r| p.class(r)).collect())
            .unwrap()
    }

    #[test]
    fn answers_the_word_and_reads_its_fields_after_the_branch() {
        for taken in [0, 1] {
            let (p, main) = fields_or_defaults(taken, [0x17, 200, 7]);
            validate(&p).unwrap();
            let expected = returned(&p, main);
            let rejoined = packed_joins(&p, 64).expect("the fields are one word's");
            validate(&rejoined)
                .unwrap_or_else(|e| panic!("{e}\n{}\n{}", p.render(), rejoined.render()));
            assert_eq!(returned(&rejoined, main), expected);
            assert_eq!(branch_results(&rejoined, main), [Class::Word]);
        }
    }

    #[test]
    fn keeps_fields_whose_constants_do_not_fit_or_disagree() {
        // 300 fits neither the byte nor the word's top byte, and 9 is not
        // the low bits of 0x17.
        let (p, main) = fields_or_defaults(1, [300, 200, 7]);
        let rejoined = packed_joins(&p, 64).expect("two fields are one word's");
        assert_eq!(
            branch_results(&rejoined, main),
            [Class::fixed(8), Class::Word]
        );
        for defaults in [[300, 300, 7], [0x17, 200, 9]] {
            let (p, _) = fields_or_defaults(1, defaults);
            assert!(packed_joins(&p, 64).is_none());
        }
    }

    /// Fields all read straight after the branch are left as they are.
    #[test]
    fn keeps_fields_read_straight_after_the_branch() {
        let (mut p, main) = Program::new("main");
        let data = p.global(&0x0312_u64.to_le_bytes());
        p.define(main, |b, _| {
            let condition = b.constant(Class::Word, 1);
            let classes = [Class::fixed(8), Class::fixed(4)];
            let fields = b.if_(
                condition,
                &classes,
                |b| {
                    let address = b.address_of(data);
                    let word = b.load(Width::Word, address, Offset::Bytes(0));
                    let shifted = b.shift(Class::Word, Direction::Down, word, 8);
                    let high = b.convert(Class::fixed(8), shifted);
                    let nibble = b.convert(Class::fixed(4), word);
                    b.yield_(&[high, nibble]);
                },
                |b| {
                    let zero = b.constant(Class::fixed(8), 0);
                    let one = b.constant(Class::fixed(4), 1);
                    b.yield_(&[zero, one]);
                },
            );
            let sum = sum(b, &fields);
            b.ret(&[sum]);
        });
        validate(&p).unwrap();
        assert!(packed_joins(&p, 64).is_none());
    }
}
