//! A natural a branch found below a small number, read as that number in
//! the arm the branch took.
//!
//! A natural is a number or an object, so each conversion of one to a word
//! asks which, and each comparison of two asks of both. Under `at < len`,
//! where `len` is a number below half a word, `at` is below it too, so it
//! is a number there and never an object:
//!
//! ```text
//! if at < len then             if at < len then
//!   x = convert at to word        small = convert at to 0..len-1, fitted
//!   y = at + 1                    x = convert small to word
//!                                 y = (convert small to natural) + 1
//! ```
//!
//! In that arm `at` is read as the number the branch proved it is, which a
//! target holds unboxed: converting it to a word takes nothing off, and
//! converting it back to a natural only tags it. A conversion there of the
//! natural to a range as wide as the number is of the number, and a
//! comparison of two naturals that are both numbers converted is of the
//! numbers.
//!
//! Only `less than` holding says the value is small; failing, it says the
//! value is at least the bound, which may be an object.

mod caps;
mod truncate;
use std::collections::BTreeSet;

use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// `source` with each natural read as a number in the arms of the branches
/// that proved it below half a word, for a target whose word is
/// `word_bits` wide, if any such arm reads one.
#[must_use]
pub(super) fn guarded_naturals(source: &Program, word_bits: u16) -> Option<Program> {
    let definitions = source.definitions();
    let mut guards = HashMap::default();
    let mut shortcuts = HashMap::default();
    for (op, outs) in source.regions.ids().flat_map(|region| source.walk(region)) {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        else {
            continue;
        };
        if word_bits == 64
            && let &[out] = outs
            && source.class(out) == Class::Natural
            && let Some(shortcut) =
                truncate::Shortcut::read(source, &definitions, condition, else_region)
        {
            shortcuts.insert(then_region, shortcut);
        }
        let mut found = found_small(source, &definitions, condition, word_bits);
        found.retain(|guard| reads(source, then_region, guard.value));
        if !found.is_empty() {
            guards.insert(then_region, found);
        }
    }
    let sums = caps::find(source, &definitions, &mut shortcuts);
    (!guards.is_empty() || !shortcuts.is_empty()).then(|| {
        rewrite::rebuild(
            source,
            &mut Narrow {
                sums,
                shortcuts,
                guards,
            },
        )
    })
}

/// A natural an arm finds below a number, and the class of what it can be
/// there.
#[derive(Clone, Copy)]
struct Guard {
    value: ValueId,
    class: Class,
}

/// What `condition` proves where it holds, being one test or several that
/// must all hold.
fn found_small(
    source: &Program,
    definitions: &Definitions<'_>,
    condition: ValueId,
    word_bits: u16,
) -> Vec<Guard> {
    let mut found = Vec::new();
    let mut tests = vec![condition];
    while let Some(test) = tests.pop() {
        match definitions.op(test) {
            Some(Op::Binary {
                op: Binary::And,
                left,
                right,
            }) => tests.extend([right, left]),
            _ => found.extend(guard(source, definitions, test, word_bits)),
        }
    }
    found
}

/// What one test proves where it holds: that a natural is less than a
/// constant or than a number whose class is bounded, below half a word.
fn guard(
    source: &Program,
    definitions: &Definitions<'_>,
    condition: ValueId,
    word_bits: u16,
) -> Option<Guard> {
    let Some(Op::Compare {
        relation: Relation::Less,
        left,
        right,
    }) = definitions.op(condition)
    else {
        return None;
    };
    if source.class(left) != Class::Natural {
        return None;
    }
    let bound = definitions
        .number(right)
        .or_else(|| match definitions.op(right)? {
            Op::Convert { value } => source.class(value).facts()?.high,
            _ => None,
        })?;
    let most = bound.checked_sub(1)?;
    (most < super::natural::half(word_bits)).then_some(Guard {
        value: left,
        class: Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(most),
        }),
    })
}

/// Whether anything in `region`, or in a region inside it, reads `value`.
fn reads(source: &Program, region: RegionId, value: ValueId) -> bool {
    let terminator = source.region(region).terminator;
    terminator.is_some_and(|terminator| source.values(terminator.values).contains(&value))
        || source.walk(region).any(|(op, _)| {
            source.operands(op).any(|operand| operand == value)
                || match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => reads(source, then_region, value) || reads(source, else_region, value),
                    Op::Loop { body, .. } => reads(source, body, value),
                    _ => false,
                }
        })
}

/// Each natural an arm finds small, with the arm and each region inside it:
/// there it is never an object, so a claim of it is nothing.
pub(super) fn small_within(source: &Program, word_bits: u16) -> BTreeSet<(RegionId, ValueId)> {
    let definitions = source.definitions();
    source
        .ops
        .iter()
        .filter_map(|op| match *op {
            Op::If {
                condition,
                then_region,
                ..
            } => Some((then_region, condition)),
            _ => None,
        })
        .flat_map(|(arm, condition)| {
            let found = found_small(source, &definitions, condition, word_bits);
            found.into_iter().map(move |guard| (arm, guard))
        })
        .flat_map(|(arm, guard)| {
            regions_within(source, arm).map(move |region| (region, guard.value))
        })
        .collect()
}

/// `region` and every region inside it.
fn regions_within(p: &Program, region: RegionId) -> impl Iterator<Item = RegionId> + '_ {
    std::iter::once(region).chain(p.walk_within(region).flat_map(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => vec![then_region, else_region],
        Op::Loop { body, .. } => vec![body],
        _ => Vec::new(),
    }))
}

struct Narrow {
    sums: rustc_hash::FxHashSet<ValueId>,
    shortcuts: HashMap<RegionId, truncate::Shortcut>,
    /// The naturals each arm finds small, by the arm.
    guards: HashMap<RegionId, Vec<Guard>>,
}

impl Pass for Narrow {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::If { then_region, .. } => self.narrow_if(rebuild, b, op, then_region, results),
            Op::Binary { op, left, right } if self.sums.contains(&results[0]) => {
                let a = b.convert(Class::Word, rebuild.value(left));
                let d = b.convert(Class::Word, rebuild.value(right));
                let sum = b.binary_at(Class::Word, op, a, d);
                let natural = b.convert(Class::Natural, sum);
                rebuild.stands_for(results[0], natural);
                true
            }
            Op::Convert { value } => {
                let class = rebuild.source().class(results[0]);
                let Some(number) = bounded(b, rebuild.value(value))
                    .filter(|&number| b.class(number).fits(class, b.word()))
                else {
                    return false;
                };
                let converted = b.convert(class, number);
                rebuild.stands_for(results[0], converted);
                true
            }
            Op::Compare {
                relation: relation @ (Relation::Less | Relation::Equal),
                left,
                right,
            } => {
                let (Some(left), Some(right)) = (
                    number(b, rebuild.value(left)),
                    number(b, rebuild.value(right)),
                ) else {
                    return false;
                };
                let compared = b.compare(relation, left, right);
                rebuild.stands_for(results[0], compared);
                true
            }
            _ => false,
        }
    }
}

impl Narrow {
    fn narrow_if(
        &mut self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        first: RegionId,
        results: &[ValueId],
    ) -> bool {
        if let Some(shortcut) = self.shortcuts.remove(&first) {
            shortcut.emit(r, b, op, results[0], self);
            return true;
        }
        if !self.guards.contains_key(&first) {
            return false;
        }
        let Op::If {
            condition,
            else_region,
            ..
        } = op
        else {
            unreachable!()
        };
        let fresh = self.branch(r, b, condition, [first, else_region], results);
        r.stand(results, &fresh);
        true
    }

    /// The branch, with its guarded naturals read as numbers in the arm
    /// that proved them so.
    fn branch(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        [then_region, else_region]: [RegionId; 2],
        results: &[ValueId],
    ) -> Vec<ValueId> {
        let guards = self.guards[&then_region].clone();
        let pass = std::cell::RefCell::new(self);
        b.if_(
            rebuild.value(condition),
            &rebuild.classes(results),
            |b| {
                let was: Vec<_> = (guards.iter())
                    .map(|guard| rebuild.standing(guard.value))
                    .collect();
                for &Guard { value, class } in &guards {
                    let current = rebuild.value(value);
                    // A natural an arm around this one already found small is
                    // that number, narrowed further.
                    let number = b.converted_from(current).filter(|&number| {
                        matches!(b.class(number), Class::Word | Class::Bounded(_))
                    });
                    let small = b.fit_word(class, number.unwrap_or(current));
                    let natural = b.convert(Class::Natural, small);
                    rebuild.restand(value, Some(natural));
                }
                rebuild.region(b, then_region, &[], &mut **pass.borrow_mut());
                for (guard, was) in guards.iter().zip(was) {
                    rebuild.restand(guard.value, was);
                }
            },
            |b| rebuild.region(b, else_region, &[], &mut **pass.borrow_mut()),
        )
    }
}

/// The bounded number a natural was converted from, if it was.
fn bounded(b: &Builder, value: ValueId) -> Option<ValueId> {
    if b.class(value) != Class::Natural {
        return None;
    }
    b.converted_from(value)
        .filter(|&number| matches!(b.class(number), Class::Bounded(_)))
}

/// The word a natural is, where it is a constant or a number converted
/// that a word holds.
pub(super) fn number(b: &mut Builder, value: ValueId) -> Option<ValueId> {
    if b.class(value) != Class::Natural {
        return None;
    }
    if let Some(constant) = b.constant_through(value) {
        return Some(b.constant(Class::Word, constant));
    }
    let original = b.converted_from(value)?;
    let class = b.class(original);
    (matches!(class, Class::Word | Class::Bounded(_)) && class.fits(Class::Word, b.word()))
        .then(|| b.convert(Class::Word, original))
}
