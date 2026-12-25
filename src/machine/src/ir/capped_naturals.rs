//! A natural a loop starts at any size and then only passes on small, held
//! as a number.
//!
//! A search from a position in a list may be asked to start past any end.
//! Only its first round can have a large natural, since the rounds after it
//! follow an index found below the length. Where the loop only asks whether
//! the natural is below a small number, or is one, all large naturals give
//! the same answers, so one number stands for them:
//!
//! ```text
//! loop(at = start):              loop(n = min(start, LARGE)):
//!   if at < len then               if n < len then
//!     i = fit at to 0..len-1         i = fit n to 0..len-1
//!     continue(natural(i + 1))       continue(i + 1)
//!   ...                            ...
//! ```
//!
//! `LARGE` is the largest number a natural holds without an object. A read
//! that needs the natural itself must be where a test proved it small.

use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::guarded_naturals::number;
use super::model::Terminator;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId};

/// `source` with each such natural held as a number, for a target whose
/// word is `word_bits` wide, if a loop has one.
#[must_use]
pub(super) fn capped_naturals(source: &Program, word_bits: u16) -> Option<Program> {
    let mut found = Found {
        source,
        definitions: source.definitions(),
        large: super::natural::half(word_bits) - 1,
        loops: HashMap::default(),
    };
    for body in source.functions().iter().filter_map(super::Function::body) {
        found.within(body);
    }
    let Found { large, loops, .. } = found;
    (!loops.is_empty()).then(|| {
        let mut pass = Capped {
            large,
            loops,
            within: Vec::new(),
        };
        rewrite::rebuild(source, &mut pass)
    })
}

struct Found<'a> {
    source: &'a Program,
    definitions: Definitions<'a>,
    large: u64,
    /// Which parameters of each loop to hold as numbers, by its body.
    loops: HashMap<RegionId, Vec<usize>>,
}

impl Found<'_> {
    /// Look at the loops in `region`, each after those inside it.
    fn within(&mut self, region: RegionId) {
        let source = self.source;
        for (op, _) in source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.within(then_region);
                    self.within(else_region);
                }
                Op::Loop { body, .. } => {
                    self.within(body);
                    let params = source.values(source.region(body).params);
                    let capped: Vec<_> = (0..params.len())
                        .filter(|&at| self.passes_on_small(body, at))
                        .filter(|&at| self.reads_small(body, params[at], Some(at)))
                        .collect();
                    if !capped.is_empty() {
                        self.loops.insert(body, capped);
                    }
                }
                _ => {}
            }
        }
    }

    /// Whether each round passes the natural at `at` on as it came or as a
    /// small number, and some round as a small number.
    fn passes_on_small(&self, body: RegionId, at: usize) -> bool {
        let param = self.source.values(self.source.region(body).params)[at];
        let rounds = self.source.exits(body, Exit::Continue);
        let mut next = rounds.iter().map(|round| round[at]);
        self.source.class(param) == Class::Natural
            && next.clone().any(|value| value != param)
            && next.all(|value| value == param || self.is_small(value))
    }

    /// Whether `value` is a natural known to be below `large`.
    fn is_small(&self, value: ValueId) -> bool {
        let converted = |value| match self.definitions.op(value)? {
            Op::Convert { value } => self.source.class(value).facts()?.high,
            _ => None,
        };
        let most = self.source.constant_value(value);
        most.or_else(|| converted(value))
            .is_some_and(|most| most < self.large)
    }

    /// Whether every read of `param` in `region` is the same for any two
    /// large naturals, or is where a test proved it small. A `Continue` may
    /// pass it on at `at`, where `region` is of its own loop.
    fn reads_small(&self, region: RegionId, param: ValueId, at: Option<usize>) -> bool {
        let source = self.source;
        let passed = |values: &[ValueId], kept: &[usize]| {
            let mut values = values.iter().enumerate();
            values.all(|(place, &value)| value != param || kept.contains(&place))
        };
        let leaves = source.region(region).terminator.is_none_or(|terminator| {
            let kept = at.filter(|_| terminator.exit == Exit::Continue);
            passed(source.values(terminator.values), kept.as_slice())
        });
        leaves
            && source.walk(region).all(|(op, results)| match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    condition != param
                        && (self.proves_small(condition, param)
                            || self.reads_small(then_region, param, at))
                        && self.reads_small(else_region, param, at)
                }
                Op::Loop { initial, body } => {
                    let kept = self.loops.get(&body).map_or(&[][..], Vec::as_slice);
                    passed(source.values(initial), kept) && self.reads_small(body, param, None)
                }
                Op::Compare {
                    relation: Relation::Less | Relation::Equal,
                    left,
                    right,
                } if left == param || right == param => {
                    self.is_small(if left == param { right } else { left })
                }
                Op::Convert { value } if value == param => self.fits_small(results[0]),
                _ => source.operands(op).all(|operand| operand != param),
            })
    }

    /// Whether `converted` is of a natural known to fit a small number there.
    fn fits_small(&self, converted: ValueId) -> bool {
        let most = self.source.class(converted).facts();
        let most = most.and_then(|facts| facts.high);
        self.source.fitted.contains(&converted) && most.is_some_and(|most| most < self.large)
    }

    /// Whether `condition` holds only where `param` is small.
    fn proves_small(&self, condition: ValueId, param: ValueId) -> bool {
        match self.definitions.op(condition) {
            Some(Op::Compare {
                relation: Relation::Less,
                left,
                right,
            }) => left == param && self.is_small(right),
            Some(Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            }) => {
                (left == param && self.is_small(right)) || (right == param && self.is_small(left))
            }
            _ => false,
        }
    }
}

struct Capped {
    large: u64,
    loops: HashMap<RegionId, Vec<usize>>,
    /// The parameters held as numbers in each loop around what is written.
    within: Vec<Vec<usize>>,
}

impl Capped {
    const fn class(&self) -> Class {
        Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(self.large),
        })
    }

    /// The number standing for `natural`, itself unless large.
    fn cap(&self, b: &mut Builder, natural: ValueId) -> ValueId {
        let class = self.class();
        if let Some(constant) = b.constant_through(natural) {
            return b.constant(class, constant.min(self.large));
        }
        if let Some(number) = b.converted_from(natural)
            && b.class(number).fits(class, b.word())
        {
            return b.convert(class, number);
        }
        let large = b.constant(class, self.large);
        let most = b.convert(Class::Natural, large);
        let is_below = b.compare(Relation::Less, natural, most);
        b.if_(
            is_below,
            &[class],
            |b| {
                let number = b.fit_word(class, natural);
                b.yield_(&[number]);
            },
            |b| b.yield_(&[large]),
        )[0]
    }
}

impl Pass for Capped {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Loop { initial, body } => {
                let capped = self.loops.get(&body).cloned().unwrap_or_default();
                let mut initial = rebuild.args(initial);
                for &at in &capped {
                    initial[at] = self.cap(b, initial[at]);
                }
                self.within.push(capped.clone());
                let fresh = b.loop_(&initial, &rebuild.classes(results), |b, params| {
                    let mut params = params.to_vec();
                    for at in capped {
                        params[at] = b.convert(Class::Natural, params[at]);
                    }
                    rebuild.region(b, body, &params, self);
                });
                self.within.pop();
                rebuild.stand(results, &fresh);
                true
            }
            Op::Compare {
                relation: relation @ (Relation::Less | Relation::Equal),
                left,
                right,
            } => {
                let left = number(b, rebuild.value(left));
                let right = number(b, rebuild.value(right));
                let Some((left, right)) = left.zip(right) else {
                    return false;
                };
                let compared = b.compare(relation, left, right);
                rebuild.stands_for(results[0], compared);
                true
            }
            _ => false,
        }
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let Some(capped) = self.within.last().filter(|capped| !capped.is_empty()) else {
            return false;
        };
        if terminator.exit != Exit::Continue {
            return false;
        }
        let mut values = rebuild.args(terminator.values);
        for &at in capped {
            values[at] = self.cap(b, values[at]);
        }
        b.leave_as(terminator, &values);
        true
    }
}
