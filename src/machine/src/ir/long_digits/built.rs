//! A natural built from its digits: `value * 10 + digit` in each round.
//!
//! ```text
//! loop (rest, value)                 loop (rest, value, low, scale)
//!   if rest is empty then value        if rest is empty then
//!   else                                 if scale == 1 then value
//!     continue(.., value * 10 + d)       else value * scale + low
//!                                      else if value < limit then
//!                                        continue(.., value * 10 + d, low, scale)
//!                                      else
//!                                        low = low * 10 + d
//!                                        scale = scale * 10
//!                                        if scale == 10^18 then
//!                                          continue(.., value * scale + low, 0, 1)
//!                                        else
//!                                          continue(.., value, low, scale)
//! ```
//!
//! The natural is `value * scale + low`. Below `limit`, the next one fits a
//! word and nothing is gathered. The digits are bounded, so `low` and `scale`
//! fit a word until the natural is multiplied. Only a round that is the
//! last may read the natural itself, since reading it costs that product.

use rustc_hash::FxHashMap as HashMap;

use super::{
    Binary, Builder, Class, Digits, Exit, FEWEST_DIGITS, FunctionId, LongDigits, Op, Reader, Reads,
    Rebuild, Replaced, Terminator, ValueId, Written, upto,
};
use crate::ir::Relation;

#[derive(Clone)]
pub(super) struct Plan {
    at: usize,
    natural: ValueId,
    base: u64,
    /// The base to the power of how many digits a word gathers.
    scale: u64,
    /// The most that many digits come to.
    most_low: u64,
    /// The most a natural that fits its handle can be.
    most_small: u64,
    /// The least natural whose next one may not fit its handle.
    limit: u64,
    /// The digit each next natural adds, if it adds one.
    steps: HashMap<ValueId, Option<ValueId>>,
    /// The products the steps add their digits to.
    products: Vec<ValueId>,
}

/// One digit put after a natural.
struct Step {
    base: u64,
    product: ValueId,
    digit: Option<ValueId>,
    most_digit: u64,
}

impl Step {
    fn of(digits: &Digits<'_>, next: ValueId) -> Option<Self> {
        let Op::Binary { op, left, right } = digits.definitions.op(next)? else {
            return None;
        };
        let sides = [(left, right), (right, left)];
        match op {
            Binary::Mul => sides.into_iter().find_map(|(natural, base)| {
                (natural == digits.natural).then_some(())?;
                Some(Self {
                    base: digits.definitions.number(base)?,
                    product: next,
                    digit: None,
                    most_digit: 0,
                })
            }),
            Binary::Add => sides.into_iter().find_map(|(product, digit)| {
                let most_digit = most(digits, digit)?;
                let step = Self::of(digits, product).filter(|step| step.digit.is_none())?;
                Some(Self {
                    digit: Some(digit),
                    most_digit,
                    ..step
                })
            }),
            _ => None,
        }
    }
}

/// The most the natural `digit` can be, where it is converted from a number.
fn most(digits: &Digits<'_>, digit: ValueId) -> Option<u64> {
    digits
        .definitions
        .number(digit)
        .or_else(|| match digits.definitions.op(digit)? {
            Op::Convert { value } => digits.source().class(value).facts()?.high,
            _ => None,
        })
}

impl Plan {
    pub(super) fn of(digits: &Digits<'_>) -> Option<Self> {
        let mut steps = HashMap::default();
        let mut products = Vec::new();
        let (mut base, mut most_digit) = (None, 0);
        for next in digits.passed().filter(|&next| next != digits.natural) {
            let step = Step::of(digits, next)?;
            if *base.get_or_insert(step.base) != step.base {
                return None;
            }
            most_digit = most_digit.max(step.most_digit);
            products.push(step.product);
            steps.insert(next, step.digit);
        }
        let base = base.filter(|&base| base >= 2)?;
        let room = digits.most_small().checked_sub(most_digit)?;
        let (scale, most_low) = gathered(base, most_digit, digits.most_small())?;
        let plan = Self {
            at: digits.at,
            natural: digits.natural,
            base,
            scale,
            most_low,
            most_small: digits.most_small(),
            limit: room / base + 1,
            steps,
            products,
        };
        plan.is_sound(digits).then_some(plan)
    }

    /// Whether nothing reads the natural between the first round and the
    /// last, but to put a digit after it.
    fn is_sound(&self, digits: &Digits<'_>) -> bool {
        let (source, body) = (digits.source(), digits.body);
        let is_step = |by: &Reader<'_>, among: &dyn Fn(ValueId) -> bool| matches!(by, Reader::Op(results) if among(results[0]));
        let natural_is_only_multiplied = Reads::of(source, body, self.natural, &[])
            .found
            .iter()
            .all(|read| {
                if read.place.is_nested {
                    return false;
                }
                !read.place.goes_on
                    || is_step(&read.by, &|value| self.products.contains(&value))
                    || digits.passes(read, self.natural)
            });
        natural_is_only_multiplied
            && self.steps.keys().all(|&next| digits.is_only_passed(next))
            && self.products.iter().all(|&product| {
                Reads::of(source, body, product, &[])
                    .found
                    .iter()
                    .all(|read| {
                        is_step(&read.by, &|value| self.steps.contains_key(&value))
                            || digits.passes(read, product)
                    })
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
        let (low, scale) = (upto(self.most_low), upto(self.scale / self.base));
        let mut held = rebuild.held(body);
        held.extend([low, scale]);
        let mut start = rebuild.args(initial);
        start.extend([b.constant(low, 0), b.constant(scale, 1)]);
        let append = pass.append(b, self.most_small);
        let fresh = b.loop_at(&held, &start, &rebuild.classes(results), |b, params| {
            let (params, gathered) = params.split_at(params.len() - 2);
            let gathered = Gathered {
                low: gathered[0],
                scale: gathered[1],
                append,
            };
            let round = super::Around::Built(Round {
                plan: self.clone(),
                gathered,
                next: HashMap::default(),
            });
            pass.body(rebuild, b, body, params, round);
        });
        rebuild.stand(results, &fresh);
    }
}

/// The base to the power of the most digits up to `most_digit` that a number
/// up to `most` gathers, and the most that they come to.
fn gathered(base: u64, most_digit: u64, most: u64) -> Option<(u64, u64)> {
    let (mut scale, mut low, mut digits) = (1u64, 0u64, 0);
    let wider = |scale: u64, low: u64| {
        let scale = scale.checked_mul(base)?;
        let low = low.checked_mul(base)?.checked_add(most_digit)?;
        (scale <= most && low <= most).then_some((scale, low))
    };
    while let Some(next) = wider(scale, low) {
        (scale, low) = next;
        digits += 1;
    }
    (digits >= FEWEST_DIGITS).then_some((scale, low))
}

/// The digits put after the natural since it was multiplied, and the base to
/// the power of how many they are.
#[derive(Clone, Copy)]
struct Gathered {
    low: ValueId,
    scale: ValueId,
    /// The routine that puts them after the natural.
    append: FunctionId,
}

pub(super) struct Round {
    plan: Plan,
    gathered: Gathered,
    /// What each step written gathered.
    next: HashMap<ValueId, Gathered>,
}

impl Round {
    pub(super) fn op(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        results: &[ValueId],
    ) -> bool {
        let Some(&result) = results.first() else {
            return false;
        };
        let Some(&digit) = self.plan.steps.get(&result) else {
            return self.plan.products.contains(&result);
        };
        let digit = digit.map(|digit| rebuild.value(digit));
        let natural = rebuild.value(self.plan.natural);
        let limit = b.constant(Class::Natural, self.plan.limit);
        let is_short = b.compare(Relation::Less, natural, limit);
        let next = b.if_(
            is_short,
            &[
                Class::Natural,
                upto(self.plan.most_low),
                upto(self.plan.scale / self.plan.base),
            ],
            |b| {
                let number = b.fit_word(upto(self.plan.limit - 1), natural);
                let next = self
                    .plan
                    .after(b, upto(self.plan.most_small), number, digit);
                let next = b.convert(Class::Natural, next);
                b.yield_(&[next, self.gathered.low, self.gathered.scale]);
            },
            |b| self.gather(b, natural, digit),
        );
        let gathered = Gathered {
            low: next[1],
            scale: next[2],
            append: self.gathered.append,
        };
        self.next.insert(result, gathered);
        rebuild.stands_for(result, next[0]);
        true
    }

    /// Yield the natural, and what is gathered with `digit` after it.
    fn gather(&self, b: &mut Builder, natural: ValueId, digit: Option<ValueId>) {
        let (low, scale) = (upto(self.plan.most_low), upto(self.plan.scale));
        let kept = upto(self.plan.scale / self.plan.base);
        let gathered = Gathered {
            // No step puts a digit after the natural where they come to 0.
            low: if self.plan.most_low == 0 {
                self.gathered.low
            } else {
                self.plan.after(b, low, self.gathered.low, digit)
            },
            scale: self.plan.after(b, scale, self.gathered.scale, None),
            append: self.gathered.append,
        };
        let full = b.constant(scale, self.plan.scale);
        let is_full = b.compare(Relation::Equal, gathered.scale, full);
        let next = b.if_(
            is_full,
            &[Class::Natural, low, kept],
            |b| {
                let natural = gathered.after(b, natural);
                let none = [b.constant(low, 0), b.constant(kept, 1)];
                b.yield_(&[natural, none[0], none[1]]);
            },
            |b| {
                let scale = b.fit_word(kept, gathered.scale);
                b.yield_(&[natural, gathered.low, scale]);
            },
        );
        b.yield_(&next);
    }

    /// Let the whole natural stand for it where `reads` says it is read.
    pub(super) fn whole(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        reads: impl Fn(ValueId) -> bool,
    ) -> Option<Replaced> {
        let natural = self.plan.natural;
        if !reads(natural) {
            return None;
        }
        let Gathered { scale, .. } = self.gathered;
        let before = rebuild.value(natural);
        let one = b.constant(b.class(scale), 1);
        let is_whole = b.compare(Relation::Equal, scale, one);
        let whole = b.if_(
            is_whole,
            &[Class::Natural],
            |b| b.yield_(&[before]),
            |b| {
                let whole = self.gathered.after(b, before);
                b.yield_(&[whole]);
            },
        )[0];
        rebuild.stands_for(natural, whole);
        Some(Replaced { natural, before })
    }

    pub(super) fn values(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        end: Terminator,
    ) -> Vec<ValueId> {
        let values = rebuild.source().values(end.values);
        if end.exit != Exit::Continue {
            let whole = self.whole(rebuild, b, |value| values.contains(&value));
            let passed = rebuild.args(end.values);
            if let Some(natural) = whole {
                natural.stand_again(rebuild);
            }
            return passed;
        }
        let gathered = self.next.get(&values[self.plan.at]);
        let Gathered { low, scale, .. } = *gathered.unwrap_or(&self.gathered);
        let mut passed = rebuild.args(end.values);
        passed.extend([low, scale]);
        passed
    }
}

impl Plan {
    /// `number * base + digit`, at `class`.
    fn after(
        &self,
        b: &mut Builder,
        class: Class,
        number: ValueId,
        digit: Option<ValueId>,
    ) -> ValueId {
        let base = b.constant(upto(self.base), self.base);
        let product = b.binary_at(class, Binary::Mul, number, base);
        let Some(digit) = digit else {
            return product;
        };
        let digit = b.convert(class, digit);
        b.binary_at(class, Binary::Add, product, digit)
    }
}

impl Gathered {
    /// `natural` with the gathered digits after it.
    fn after(self, b: &mut Builder, natural: ValueId) -> ValueId {
        b.call_one(self.append, &[natural, self.low, self.scale])
    }
}

impl LongDigits {
    /// The routine that computes `natural * scale + low`, where the last two
    /// are up to `most`.
    fn append(&mut self, b: &mut Builder, most: u64) -> FunctionId {
        *self.append.get_or_insert_with(|| {
            let params = [Class::Natural, upto(most), upto(most)];
            let routine =
                b.define_routine("digits.append", &params, &[Class::Natural], |b, args| {
                    let [low, scale] =
                        [args[1], args[2]].map(|value| b.convert(Class::Natural, value));
                    let product = b.binary(Binary::Mul, args[0], scale);
                    let whole = b.binary(Binary::Add, product, low);
                    b.ret(&[whole]);
                });
            b.mark_cold(routine);
            routine
        })
    }
}
