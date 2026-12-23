//! Bits returned by a branch on another bit, computed without the branch.
//!
//! Comparing two booleans, or negating one, lowers to a match on each:
//!
//! ```text
//! if a then b else (if b then 0 else 1)     a ^ b ^ 1
//! if a then 1 else 0                        a
//! ```
//!
//! Which way such a branch goes depends on the data as much as its result
//! does, so it is often mispredicted. An exclusive or tests nothing. One bit
//! chosen by another to be a constant or a third bit is left alone: a branch
//! that follows can be reached from the first without computing the bit.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{
    Binary, Builder, Class, Definitions, Op, Program, Rebuild, RegionId, Relation, ValueId,
};

/// How many matches a bit is followed through.
const DEPTH: u8 = 6;

/// One bit, or its opposite.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Literal {
    of: ValueId,
    flipped: bool,
}

/// A result that is one bit or the exclusive or of two, and its opposite
/// where `flipped`.
#[derive(Clone, Copy)]
pub(super) struct Bit {
    of: ValueId,
    with: Option<ValueId>,
    flipped: bool,
}

impl Bit {
    pub(super) fn reads(self) -> impl Iterator<Item = ValueId> {
        [Some(self.of), self.with].into_iter().flatten()
    }

    /// The bit, at `class`.
    pub(super) fn write(self, rebuild: &Rebuild<'_>, b: &mut Builder, class: Class) -> ValueId {
        let bit = Class::fixed(1);
        let mut held = b.convert(bit, rebuild.value(self.of));
        if let Some(with) = self.with {
            let with = b.convert(bit, rebuild.value(with));
            held = b.binary_at(bit, Binary::Xor, held, with);
        }
        if self.flipped {
            let one = b.constant(bit, 1);
            held = b.binary_at(bit, Binary::Xor, held, one);
        }
        b.convert(class, held)
    }
}

/// The results in `regions` that are bits, by the result. One that is only
/// another bit is found where nothing in `tested` holds it: what a later
/// branch tests is better reached from the first branch.
pub(super) fn bits(
    program: &Program,
    defined: &Definitions<'_>,
    regions: &[RegionId],
    tested: &HashSet<ValueId>,
) -> HashMap<ValueId, Bit> {
    let mut found = HashMap::default();
    for (op, results) in regions.iter().flat_map(|&region| program.walk(region)) {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        else {
            continue;
        };
        let &[result] = results else { continue };
        if program.class(result) != Class::fixed(1) {
            continue;
        }
        let bits = Bits { program, defined };
        let Some(bit) = bits.of(condition, [then_region, else_region]) else {
            continue;
        };
        let within = bits.within([then_region, else_region]);
        if (bit.with.is_some() || !tested.contains(&result))
            && within.is_some_and(|within| bit.reads().all(|read| !within.contains(&read)))
        {
            found.insert(result, bit);
        }
    }
    found
}

struct Bits<'a> {
    program: &'a Program,
    defined: &'a Definitions<'a>,
}

impl Bits<'_> {
    /// What an `If` returns, where its arms return a bit and its opposite.
    fn of(&self, condition: ValueId, arms: [RegionId; 2]) -> Option<Bit> {
        let test = self.test(condition, DEPTH)?;
        let [then, otherwise] = self.returned(arms)?;
        if let (Some(then), Some(otherwise)) = (self.number(then), self.number(otherwise)) {
            return (then != otherwise).then_some(Bit {
                of: test.of,
                with: None,
                flipped: test.flipped != (then == 0),
            });
        }
        let [then, otherwise] = [then, otherwise].map(|value| self.literal(value, DEPTH));
        let (then, otherwise) = then.zip(otherwise)?;
        // The test is one where the first arm is taken, so the result is the
        // second arm's bit flipped by it.
        (then.of == otherwise.of && then.flipped != otherwise.flipped).then_some(Bit {
            of: test.of,
            with: Some(then.of),
            flipped: test.flipped != otherwise.flipped,
        })
    }

    fn returned(&self, arms: [RegionId; 2]) -> Option<[ValueId; 2]> {
        let [then, otherwise] = arms.map(|arm| match self.program.yielded(arm) {
            Some(&[value]) => Some(value),
            _ => None,
        });
        Some([then?, otherwise?])
    }

    fn number(&self, value: ValueId) -> Option<u64> {
        match self.defined.op(value)? {
            Op::Constant { value } => Some(value),
            _ => None,
        }
    }

    /// The bit an `If` on `condition` tests.
    fn test(&self, condition: ValueId, depth: u8) -> Option<Literal> {
        if self.program.class(condition) == Class::fixed(1) {
            return self.literal(condition, depth);
        }
        let Op::Compare {
            relation,
            left,
            right,
        } = self.defined.op(condition)?
        else {
            return None;
        };
        let whole = Literal {
            of: condition,
            flipped: false,
        };
        let expected = self.number(right);
        if relation != Relation::Equal || self.program.class(left) != Class::fixed(1) {
            return Some(whole);
        }
        match (expected, depth.checked_sub(1)) {
            (Some(expected @ 0..=1), Some(depth)) => {
                let bit = self.literal(left, depth)?;
                Some(Literal {
                    flipped: bit.flipped != (expected == 0),
                    ..bit
                })
            }
            _ => Some(whole),
        }
    }

    /// The bit `value` is.
    fn literal(&self, value: ValueId, depth: u8) -> Option<Literal> {
        let whole = Literal {
            of: value,
            flipped: false,
        };
        let Some(depth) = depth.checked_sub(1) else {
            return Some(whole);
        };
        match self.defined.op(value) {
            Some(Op::Convert { value: compared })
                if matches!(self.defined.op(compared), Some(Op::Compare { .. })) =>
            {
                self.test(compared, depth)
            }
            Some(Op::If {
                condition,
                then_region,
                else_region,
            }) => Some(
                self.of_constants(condition, [then_region, else_region], depth)
                    .unwrap_or(whole),
            ),
            _ => Some(whole),
        }
    }

    fn of_constants(&self, condition: ValueId, arms: [RegionId; 2], depth: u8) -> Option<Literal> {
        let [then, otherwise] = self.returned(arms)?.map(|value| self.number(value));
        let test = self.test(condition, depth)?;
        match (then?, otherwise?) {
            (1, 0) => Some(test),
            (0, 1) => Some(Literal {
                flipped: !test.flipped,
                ..test
            }),
            _ => None,
        }
    }

    /// What the arms compute, where they only compute bits: they are left
    /// out once the result is written without them.
    fn within(&self, arms: [RegionId; 2]) -> Option<HashSet<ValueId>> {
        let mut within = HashSet::default();
        let mut waiting = arms.to_vec();
        while let Some(region) = waiting.pop() {
            for (op, results) in self.program.walk(region) {
                match *op {
                    Op::Constant { .. } | Op::Compare { .. } | Op::Convert { .. } => {}
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => waiting.extend([then_region, else_region]),
                    _ => return None,
                }
                within.extend(results);
            }
        }
        Some(within)
    }
}
