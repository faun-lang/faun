//! Shortens the conversion of a float to a natural if the float is small and
//! not negative.
//!
//! The conversion tests the exponent, the magnitude and the sign before it
//! truncates. This module follows such an input through those branches. If the
//! path only truncates the input, one test and a truncation replace it. The
//! original code still runs for negative, exceptional and very large values.
use super::{
    Builder, Class, Definitions, HashMap, Narrow, Op, Program, Rebuild, RegionId, Relation, ValueId,
};
use crate::ir::Direction;
use barb::float::Format;

#[derive(Clone, Copy)]
pub(super) struct Shortcut {
    input: ValueId,
    field: Field,
    pub(super) bounded: bool,
    format: Format,
}

/// The original test of the exponent, which only the slow path needs. It
/// compares the low bits of the shifted input.
#[derive(Clone, Copy)]
struct Field {
    by: u16,
    mask: u64,
    test: u64,
    condition: ValueId,
}

impl Field {
    fn read(p: &Program, defs: &Definitions<'_>, condition: ValueId) -> Option<(ValueId, Self)> {
        let Op::Compare {
            relation: Relation::Equal,
            mut left,
            right,
        } = defs.op(condition)?
        else {
            return None;
        };
        let test = p.constant_value(right)?;
        let mut mask = u64::MAX;
        for _ in 0..3 {
            let Some(Op::Convert { value }) = defs.op(left) else {
                break;
            };
            mask = mask.min(limit(p.class(left)));
            left = value;
        }
        let Op::Shift {
            direction: Direction::Down,
            value: input,
            by,
        } = defs.op(left)?
        else {
            return None;
        };
        mask = mask.min(limit(p.class(left)));
        Some((
            input,
            Self {
                by,
                mask,
                test,
                condition,
            },
        ))
    }

    fn compare(self, b: &mut Builder, input: ValueId) -> ValueId {
        let shifted = b.shift(Class::Word, Direction::Down, input, self.by);
        let mask = b.constant(Class::Word, self.mask);
        let field = b.binary(super::super::Binary::And, shifted, mask);
        let test = b.constant(Class::Word, self.test);
        b.compare(Relation::Equal, field, test)
    }
}

impl Shortcut {
    pub(super) fn read(
        p: &Program,
        defs: &Definitions<'_>,
        condition: ValueId,
        finite: RegionId,
    ) -> Option<Self> {
        let (input, field) = Field::read(p, defs, condition)?;
        let format = match p.class(input).width()? {
            64 => Format::Binary64,
            32 => Format::Binary32,
            _ => return None,
        };
        let high = format.power_of_two(63) - 1;
        if high.checked_shr(field.by.into())? >= field.test {
            return None;
        }
        let mut path = Path::new(p, format);
        path.facts.insert(input, Fact::Input);
        matches!(path.follow(finite)?, Fact::Whole).then_some(Self {
            input,
            field,
            bounded: false,
            format,
        })
    }

    pub(super) fn emit(
        self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        out: ValueId,
        pass: &mut Narrow,
    ) {
        let input = r.value(self.input);
        let limit = b.constant(
            Class::fixed(self.format.bits()),
            self.format.power_of_two(63),
        );
        let small = b.compare(Relation::Less, input, limit);
        let class = if self.bounded {
            Class::fixed(63)
        } else {
            Class::Natural
        };
        let result = b.if_(
            small,
            &[class],
            |b| {
                let whole = b.truncate(self.format, input);
                let value = b.convert(class, whole);
                b.yield_(&[value]);
            },
            |b| {
                let old = r.standing(self.field.condition);
                r.stands_for(self.field.condition, self.field.compare(b, input));
                r.copy(b, op, &[out], pass);
                r.restand(self.field.condition, old);
                let value = r.value(out);
                let slow = if self.bounded {
                    inline(b, value)
                } else {
                    value
                };
                b.yield_(&[slow]);
            },
        )[0];
        r.stands_for(out, b.convert(Class::Natural, result));
    }
}

fn limit(class: Class) -> u64 {
    super::super::model::wrap(class, u64::MAX)
}

#[derive(Clone, Copy)]
enum Fact {
    Input,
    Whole,
    AtMost(u64),
    Test(bool),
}

struct Path<'a> {
    p: &'a Program,
    format: Format,
    facts: HashMap<ValueId, Fact>,
    remaining: usize,
}

impl<'a> Path<'a> {
    fn new(p: &'a Program, format: Format) -> Self {
        // Limits the compile time and the depth of nested branches.
        Self {
            p,
            format,
            facts: HashMap::default(),
            remaining: 24,
        }
    }
    fn high(&self, fact: Fact) -> Option<u64> {
        match fact {
            Fact::Input => Some(self.format.power_of_two(63) - 1),
            Fact::Whole => Some(u64::MAX >> 1),
            Fact::AtMost(n) => Some(n),
            Fact::Test(_) => None,
        }
    }

    fn follow(&mut self, region: RegionId) -> Option<Fact> {
        for (&op, outs) in self.p.walk(region) {
            self.remaining = self.remaining.checked_sub(1)?;
            let &[out] = outs else { return None };
            let fact = match op {
                Op::Compare {
                    relation,
                    left,
                    right,
                } if self.high(*self.facts.get(&left)?)? < self.p.constant_value(right)? => {
                    Fact::Test(match relation {
                        Relation::Less => true,
                        Relation::Equal => false,
                        Relation::FloatNotAbove(_) => return None,
                    })
                }
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    let Fact::Test(yes) = *self.facts.get(&condition)? else {
                        return None;
                    };
                    self.follow(if yes { then_region } else { else_region })?
                }
                _ => self.number(op, out)?,
            };
            self.facts.insert(out, fact);
        }
        let &[result] = self.p.yielded(region)? else {
            return None;
        };
        self.facts.get(&result).copied()
    }
    fn number(&self, op: Op, out: ValueId) -> Option<Fact> {
        Some(match op {
            Op::Constant { value } => Fact::AtMost(value),
            Op::Convert { value } => {
                let fact = *self.facts.get(&value)?;
                if self.high(fact)? > limit(self.p.class(out)) {
                    return None;
                }
                fact
            }
            Op::Shift {
                direction: Direction::Down,
                value,
                by,
            } => Fact::AtMost(
                self.high(*self.facts.get(&value)?)?
                    .checked_shr(by.into())?,
            ),
            Op::Truncate { format, value }
                if format == self.format && matches!(self.facts.get(&value), Some(Fact::Input)) =>
            {
                Fact::Whole
            }
            _ => return None,
        })
    }
}

fn inline(b: &mut Builder, value: ValueId) -> ValueId {
    let class = Class::fixed(63);
    let largest = b.constant(Class::Natural, super::caps::LARGE);
    let small = b.compare(Relation::Less, value, largest);
    b.if_(
        small,
        &[class],
        |b| {
            let number = b.fit_word(class, value);
            b.yield_(&[number]);
        },
        |b| {
            let cap = b.constant(class, super::caps::LARGE);
            b.yield_(&[cap]);
        },
    )[0]
}
