//! A natural whose digits are taken off: `n % 10` and `n / 10` in each round.
//!
//! ```text
//! loop (n, ..)                  (rest, block) = divided n
//!                               loop (rest, block, ..)
//!   if n < 10 then ..             if block == 1 & rest != 0 then
//!   else                            (rest, block) = divided rest
//!     d = n % 10                  if block < 10 then ..
//!     continue(n / 10, ..)        else
//!                                   d = block % 10
//!                                   continue(rest, block / 10, ..)
//!
//!                               divided n =
//!                                 if n fits a word then (0, n)
//!                                 else (n / 10^18, 10^18 + n % 10^18)
//! ```
//!
//! Where `rest` is 0, `block` is the natural. Otherwise it is the digits
//! divided off and not taken yet, with a 1 before them that says how many
//! they are. It is then at least the base, as the natural is, so the body
//! finds the same of either where it asks whether the last digit is left.

use rustc_hash::FxHashMap as HashMap;

use super::{
    Binary, Builder, Class, Digits, Exit, FEWEST_DIGITS, FunctionId, LongDigits, Op, Reader, Reads,
    Rebuild, RegionId, Terminator, ValueId, Written, upto,
};
use crate::ir::Relation;
use crate::ir::definitions::Definitions;

#[derive(Clone)]
pub(super) struct Plan {
    at: usize,
    base: u64,
    /// The base to the power of how many digits a block has.
    scale: u64,
    /// The most a natural that fits its handle can be.
    most_small: u64,
    /// What the body computes of the natural.
    parts: HashMap<ValueId, Part>,
}

#[derive(Clone, Copy)]
enum Part {
    /// The natural over the base, which is the next natural.
    Quotient,
    /// The digit, below the base.
    Digit,
    Test(Test),
}

/// The natural compared with a number up to the base, which comes out the
/// same for each number from the base up.
#[derive(Clone, Copy)]
struct Test {
    relation: Relation,
    number: u64,
    is_natural_first: bool,
}

impl Test {
    /// What the test finds of a natural that is at least `base`, if that says.
    const fn of_long(self, base: u64) -> Option<bool> {
        match self.relation {
            Relation::Less if self.is_natural_first && self.number <= base => Some(false),
            Relation::Less if !self.is_natural_first && self.number < base => Some(true),
            Relation::Equal if self.number < base => Some(false),
            _ => None,
        }
    }
}

impl Part {
    fn of(definitions: &Definitions<'_>, natural: ValueId, base: u64, op: Op) -> Option<Self> {
        let by_base = |right| definitions.number(right) == Some(base);
        match op {
            Op::Binary { op, left, right } if left == natural && by_base(right) => match op {
                Binary::Div => Some(Self::Quotient),
                Binary::Mod => Some(Self::Digit),
                _ => None,
            },
            Op::Compare {
                relation,
                left,
                right,
            } => {
                let is_natural_first = left == natural;
                let other = if is_natural_first { right } else { left };
                let test = Test {
                    relation,
                    number: definitions.number(other)?,
                    is_natural_first,
                };
                test.of_long(base).map(|_| Self::Test(test))
            }
            _ => None,
        }
    }
}

/// The number that each next natural is the natural divided by.
fn base(digits: &Digits<'_>) -> Option<u64> {
    let mut base = None;
    for next in digits.passed().filter(|&next| next != digits.natural) {
        let Op::Binary {
            op: Binary::Div,
            left,
            right,
        } = digits.definitions.op(next)?
        else {
            return None;
        };
        let by = digits.definitions.number(right)?;
        if left != digits.natural || *base.get_or_insert(by) != by {
            return None;
        }
    }
    base.filter(|&base| base >= 2)
}

/// The arms in the body that no natural of at least `base` takes, by the
/// tests among `parts`.
fn untaken(
    digits: &Digits<'_>,
    parts: &HashMap<ValueId, Part>,
    base: u64,
) -> Option<Vec<RegionId>> {
    let mut untaken = Vec::new();
    for op in digits.source().every(digits.body) {
        if let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
            && let Some(Part::Test(test)) = parts.get(&condition)
        {
            let is_taken = test.of_long(base)?;
            untaken.push(if is_taken { else_region } else { then_region });
        }
    }
    Some(untaken)
}

impl Plan {
    pub(super) fn of(digits: &Digits<'_>) -> Option<Self> {
        let Digits { body, natural, .. } = *digits;
        let base = base(digits)?;
        let scale = scale(base, digits.most_small())?;

        let source = digits.source();
        let mut parts = HashMap::default();
        for (op, results) in source.walk_within(body) {
            if source.operands(op).any(|read| read == natural)
                && let Some(part) = Part::of(digits.definitions, natural, base, *op)
            {
                parts.insert(results[0], part);
            }
        }
        let untaken = untaken(digits, &parts, base)?;
        let is_sound = Reads::of(source, body, natural, &untaken)
            .found
            .iter()
            .all(|read| {
                let is_part =
                    matches!(read.by, Reader::Op(results) if parts.contains_key(&results[0]));
                !read.place.is_nested && is_part || digits.passes(read, natural)
            });
        let is_quotient = |value| matches!(parts.get(&value), Some(Part::Quotient));
        (is_sound
            && parts
                .keys()
                .all(|&part| !is_quotient(part) || digits.is_only_passed(part)))
        .then(|| Self {
            at: digits.at,
            base,
            scale,
            most_small: digits.most_small(),
            parts,
        })
    }

    pub(super) fn write(
        self,
        pass: &mut LongDigits,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        Written {
            initial,
            body,
            results,
        }: Written<'_>,
    ) {
        let block = upto(self.most_small);
        let mut held = rebuild.held(body);
        held.push(block);
        let mut start = rebuild.args(initial);
        // One that fits its handle then has all its digits in the first block.
        let divide = pass.divide(b, &self);
        let first = State::of(&b.call(divide, &[start[self.at]]));
        start[self.at] = first.rest;
        start.push(first.block);
        let fresh = b.loop_at(&held, &start, &rebuild.classes(results), |b, params| {
            let (block, params) = params.split_last().expect("a loop with a block");
            let state = State {
                rest: params[self.at],
                block: *block,
            };
            let state = self.filled(b, state, divide);
            let mut params = params.to_vec();
            params[self.at] = b.convert(Class::Natural, state.block);
            let round = super::Around::Taken(Round {
                plan: self.clone(),
                state,
                quotients: HashMap::default(),
            });
            pass.body(rebuild, b, body, &params, round);
        });
        rebuild.stand(results, &fresh);
    }

    /// Return a natural whose last block is taken as the number it is, or
    /// with another block divided off.
    fn divide(&self, b: &mut Builder, rest: ValueId) {
        let class = upto(self.most_small);
        // The most that fits its handle is taken as long, since only a test
        // against a number that fits one reads the handle alone.
        let limit = b.constant(Class::Natural, self.most_small);
        let is_short = b.compare(Relation::Less, rest, limit);
        let divided = b.if_(
            is_short,
            &[Class::Natural, class],
            |b| {
                let number = b.fit_word(class, rest);
                let none = b.constant(Class::Natural, 0);
                b.yield_(&[none, number]);
            },
            |b| {
                let by = b.constant(Class::Natural, self.scale);
                let quotient = b.binary(Binary::Div, rest, by);
                // The remainder is below a word, so the low words give it.
                let [low, whole] = [rest, quotient].map(|value| b.convert(Class::Word, value));
                let by = b.constant(Class::Word, self.scale);
                let whole = b.binary(Binary::Mul, whole, by);
                let digits = b.binary(Binary::Sub, low, whole);
                let block = b.binary(Binary::Add, digits, by);
                let block = b.fit_word(class, block);
                b.yield_(&[quotient, block]);
            },
        );
        b.ret(&divided);
    }

    /// `state`, with a block divided off where all its digits are taken.
    fn filled(&self, b: &mut Builder, state: State, divide: FunctionId) -> State {
        let kept = [state.rest, state.block];
        let class = upto(self.most_small);
        let classes = [Class::Natural, class];
        // Few rounds find a block of 1, so the rest is read in few.
        let empty = b.constant(class, 1);
        let is_empty = b.compare(Relation::Equal, state.block, empty);
        State::of(&b.if_(
            is_empty,
            &classes,
            |b| {
                let zero = b.constant(Class::Natural, 0);
                let is_last = b.compare(Relation::Equal, state.rest, zero);
                let filled = b.if_(
                    is_last,
                    &classes,
                    |b| b.yield_(&kept),
                    |b| {
                        let divided = b.call(divide, &[state.rest]);
                        b.yield_(&divided);
                    },
                );
                b.yield_(&filled);
            },
            |b| b.yield_(&kept),
        ))
    }
}

impl LongDigits {
    /// The routine that divides a block of `plan` off a natural.
    fn divide(&mut self, b: &mut Builder, plan: &Plan) -> FunctionId {
        *self.divide.entry(plan.scale).or_insert_with(|| {
            let returns = [Class::Natural, upto(plan.most_small)];
            let routine =
                b.define_routine("digits.divide", &[Class::Natural], &returns, |b, args| {
                    plan.divide(b, args[0]);
                });
            b.mark_cold(routine);
            routine
        })
    }
}

/// The base to the power of the most digits that fit up to `most` with a 1
/// before them.
fn scale(base: u64, most: u64) -> Option<u64> {
    let (mut scale, mut digits) = (1u64, 0);
    while let Some(next) = scale.checked_mul(base).filter(|&next| next <= most / 2) {
        scale = next;
        digits += 1;
    }
    (digits >= FEWEST_DIGITS).then_some(scale)
}

#[derive(Clone, Copy)]
struct State {
    rest: ValueId,
    block: ValueId,
}

impl State {
    /// The state an arm yields.
    const fn of(values: &[ValueId]) -> Self {
        Self {
            rest: values[0],
            block: values[1],
        }
    }
}

pub(super) struct Round {
    plan: Plan,
    state: State,
    /// The block each quotient written leaves.
    quotients: HashMap<ValueId, ValueId>,
}

impl Round {
    pub(super) fn op(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        results: &[ValueId],
    ) -> bool {
        let Some((&result, &part)) =
            (results.first()).and_then(|result| Some((result, self.plan.parts.get(result)?)))
        else {
            return false;
        };
        let block = self.state.block;
        let fresh = match part {
            Part::Quotient => {
                let by = b.constant(upto(self.plan.base), self.plan.base);
                let class = upto(self.plan.most_small);
                let quotient = b.binary_at(class, Binary::Div, block, by);
                self.quotients.insert(result, quotient);
                self.state.rest
            }
            Part::Digit => {
                let by = b.constant(upto(self.plan.base), self.plan.base);
                let digit = b.binary_at(upto(self.plan.most_small), Binary::Mod, block, by);
                let digit = b.fit_word(upto(self.plan.base - 1), digit);
                b.convert(Class::Natural, digit)
            }
            Part::Test(test) => {
                let number = b.constant(upto(test.number), test.number);
                let [left, right] = if test.is_natural_first {
                    [block, number]
                } else {
                    [number, block]
                };
                b.compare(test.relation, left, right)
            }
        };
        rebuild.stands_for(result, fresh);
        true
    }

    pub(super) fn values(&self, rebuild: &Rebuild<'_>, end: Terminator) -> Vec<ValueId> {
        let mut passed = rebuild.args(end.values);
        if end.exit == Exit::Continue {
            let next = rebuild.source().values(end.values)[self.plan.at];
            passed[self.plan.at] = self.state.rest;
            passed.push(*self.quotients.get(&next).unwrap_or(&self.state.block));
        }
        passed
    }
}
