//! A branch's results, as narrow as what its arms answer, and a loop's
//! parameters, as narrow as how they count.
//!
//! A class says what a value can be wherever it is read, and a branch's
//! result is given the class its lowering wrote, often a whole word. But
//! an arm under `v < c` that answers `v` answers less than `c`, and an arm
//! answering a constant answers just that: a read of at most `count` bytes
//! answers `if count < got then 0 else got`, which is at most `count`.
//! Each result whose arms all answer less than its class says gets the
//! class of what they answer, and each arm converts what it answers to
//! that class, a conversion that takes nothing off. A target then holds
//! the result, and what is worked out from it, as narrow as it can be.
//!
//! A loop parameter that counts down to zero, or up to a bound, or that
//! the loop passes on unchanged, from a start with a bound, gets the class of its range, by the rules of
//! [`super::bounds::highs`]; the loop starts and continues with each value
//! converted to it.

use rustc_hash::FxHashMap as HashMap;

use super::model::{Exit, Range, Terminator};
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, ValueId};

/// `source` with each branch's results narrowed to what its arms answer,
/// and each loop's parameters to how they count, if any can be.
///
/// A word is narrowed only to a bound it can hold: `word_bits` wide, or
/// where that is not known, as narrow as any target's word.
#[must_use]
pub(super) fn narrow_branches(source: &Program, word_bits: Option<u16>) -> Option<Program> {
    let definitions = source.definitions();
    let mut constants: Vec<Option<u64>> = (0..source.values_count())
        .map(|at| match definitions.op(ValueId::at(at)) {
            Some(Op::Constant { value }) => Some(value),
            _ => None,
        })
        .collect();
    let mut answered = vec![None; source.values_count()];
    for function in source.functions() {
        if let Some(body) = function.body() {
            answer_constants(source, body, &mut constants, &mut answered);
        }
    }
    let most = u64::MAX >> (64 - word_bits.unwrap_or(SMALLEST_WORD).min(64));
    let narrowed = narrowed_branches(source, &answered, most);
    if narrowed.is_empty() {
        return None;
    }
    let params = narrowed_params(source, &narrowed);
    Some(rewrite::rebuild(
        source,
        &mut Narrow {
            narrowed,
            constants,
            answered,
            loops: Vec::new(),
            params,
        },
    ))
}

/// For each loop parameter `narrowed` narrows, the class of one less than
/// it.
fn narrowed_params(
    source: &Program,
    narrowed: &HashMap<RegionId, Vec<Class>>,
) -> HashMap<ValueId, Class> {
    let mut params = HashMap::default();
    for (op, _) in source.regions.ids().flat_map(|region| source.walk(region)) {
        if let Op::Loop { body, .. } = *op
            && let Some(classes) = narrowed.get(&body)
        {
            let own = source.values(source.region(body).params);
            params.extend(
                own.iter()
                    .zip(classes)
                    .filter(|&(&param, &class)| class != source.class(param))
                    .filter_map(|(&param, &class)| Some((param, less_one(class)?))),
            );
        }
    }
    params
}

/// The classes of each branch's results, by its first arm, for each branch
/// with a result to narrow or answered as one constant, and of each loop's
/// parameters, by its body, for each loop with a parameter to narrow.
fn narrowed_branches(
    source: &Program,
    answered: &[Option<u64>],
    most: u64,
) -> HashMap<RegionId, Vec<Class>> {
    let (highs, params) = super::bounds::highs(source);
    let mut narrowed = HashMap::default();
    for (op, results) in source.regions.ids().flat_map(|region| source.walk(region)) {
        if let Op::Loop { body, .. } = *op {
            let own = source.values(source.region(body).params);
            let classes: Vec<Class> = own
                .iter()
                .map(|&param| narrower(source.class(param), params[param.index()], most))
                .collect();
            if classes
                .iter()
                .zip(own)
                .any(|(&class, &param)| class != source.class(param))
            {
                narrowed.insert(body, classes);
            }
            continue;
        }
        let Op::If { then_region, .. } = *op else {
            continue;
        };
        let classes: Vec<Class> = results
            .iter()
            .map(|&result| narrower(source.class(result), highs[result.index()], most))
            .collect();
        if results
            .iter()
            .any(|result| answered[result.index()].is_some())
            || classes
                .iter()
                .zip(results)
                .any(|(&class, &result)| class != source.class(result))
        {
            narrowed.insert(then_region, classes);
        }
    }
    narrowed
}

/// Note in `answered` each branch result that every arm answering it
/// answers as one constant, and in `constants` that it is that constant,
/// inner branches first.
fn answer_constants(
    source: &Program,
    region: RegionId,
    constants: &mut [Option<u64>],
    answered: &mut [Option<u64>],
) {
    for (op, results) in source.walk(region) {
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                answer_constants(source, then_region, constants, answered);
                answer_constants(source, else_region, constants, answered);
                let arms: Vec<&[ValueId]> = [then_region, else_region]
                    .into_iter()
                    .filter_map(|arm| source.region(arm).terminator)
                    .filter(|terminator| terminator.exit == Exit::Yield)
                    .map(|terminator| source.values(terminator.values))
                    .collect();
                for (at, &result) in results.iter().enumerate() {
                    let mut each = arms.iter().map(|values| constants[values[at].index()]);
                    let Some(Some(first)) = each.next() else {
                        continue;
                    };
                    if each.all(|number| number == Some(first)) {
                        constants[result.index()] = Some(first);
                        answered[result.index()] = Some(first);
                    }
                }
            }
            Op::Loop { body, .. } => answer_constants(source, body, constants, answered),
            _ => {}
        }
    }
}

/// The class of one less than a value of `class`, where that is not zero.
const fn less_one(class: Class) -> Option<Class> {
    match class {
        Class::Bounded(barb::Bounds { high, .. }) => {
            Some(Class::Bounded(barb::Bounds { low: 0, high }))
        }
        _ => None,
    }
}

/// `class` held to at most `high`, where that is narrower.
/// The bits of the narrowest word any target has.
const SMALLEST_WORD: u16 = 16;

/// `class` narrowed to at most `high`. A word whose bound is past `most`,
/// the greatest number a word holds, stays a word: a bound past it would
/// be wider than the word, not narrower.
fn narrower(class: Class, high: Option<u64>, most: u64) -> Class {
    let Some(high) = high else {
        return class;
    };
    match class {
        Class::Word if high <= most => Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(high),
        }),
        Class::Bounded(bounds)
            if bounds.high.is_none_or(|was| high < was) && bounds.low <= high =>
        {
            Class::Bounded(barb::Bounds {
                high: Some(high),
                ..bounds
            })
        }
        class => class,
    }
}

struct Narrow {
    /// The classes of each narrowed branch's results, by its first arm.
    narrowed: HashMap<RegionId, Vec<Class>>,
    /// Each value an instruction writes as a constant, or every arm of
    /// the branch writing it answers as one.
    constants: Vec<Option<u64>>,
    /// Each branch result every arm answers as one constant.
    answered: Vec<Option<u64>>,
    /// The classes of each loop being written, innermost last, where its
    /// parameters are narrowed.
    loops: Vec<Option<Vec<Class>>>,
    /// For each loop parameter narrowed, the class of one less than it.
    params: HashMap<ValueId, Class>,
}

impl Narrow {
    /// Write `region`, an arm of a narrowed branch, converting what it
    /// answers to `classes`.
    fn arm(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, region: RegionId, classes: &[Class]) {
        let source = rebuild.source();
        for (op, results) in source.walk(region) {
            if !self.op(rebuild, b, *op, results) {
                rebuild.copy(b, *op, results, self);
            }
        }
        let Some(terminator) = source.region(region).terminator else {
            return;
        };
        if terminator.exit != Exit::Yield {
            if !self.exit(rebuild, b, terminator) {
                b.leave(terminator.exit, &rebuild.args(terminator.values));
            }
            return;
        }
        let answered: Vec<ValueId> = source
            .values(terminator.values)
            .iter()
            .zip(classes)
            .map(|(&old, &class)| {
                let value = rebuild.value(old);
                if b.class(value) == class {
                    value
                } else if let Some(number) = self.constants[old.index()] {
                    b.constant(class, number)
                } else {
                    b.fit_word(class, value)
                }
            })
            .collect();
        b.leave(Exit::Yield, &answered);
    }
}

impl Narrow {
    /// A narrowed parameter less one is less than it, and only ever taken
    /// where it is not zero, so it fits the parameter's range from zero and
    /// the loop goes on with it as it stands.
    fn less_one(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        let Op::Binary {
            op: Binary::Sub,
            left,
            right,
        } = op
        else {
            return false;
        };
        let Some(&class) = self.params.get(&left) else {
            return false;
        };
        if self.constants[right.index()] != Some(1) {
            return false;
        }
        let one = b.constant(class, 1);
        let less = b.binary_at(class, Binary::Sub, rebuild.value(left), one);
        rebuild.stands_for(results[0], less);
        true
    }

    /// Write a loop, starting it with each value converted to its
    /// parameter's class. Every loop is written here, narrowed or not, so
    /// that a continue edge is known to be the innermost loop's.
    fn repeat(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let narrowed = self.narrowed.get(&body).cloned();
        let classes: Vec<Class> = narrowed.clone().unwrap_or_else(|| {
            source
                .values(source.region(body).params)
                .iter()
                .map(|&param| source.class(param))
                .collect()
        });
        let initial: Vec<ValueId> = rebuild
            .args(initial)
            .into_iter()
            .zip(source.values(initial))
            .zip(&classes)
            .map(|((value, &old), &class)| {
                if b.class(value) == class {
                    value
                } else if let Some(number) = self.constants[old.index()]
                    && narrowed.is_some()
                {
                    b.constant(class, number)
                } else if narrowed.is_some() {
                    b.fit_word(class, value)
                } else {
                    b.convert(class, value)
                }
            })
            .collect();
        self.loops.push(narrowed);
        let fresh = b.loop_(&initial, &rebuild.classes(results), |b, params| {
            rebuild.region(b, body, params, &mut *self);
        });
        self.loops.pop();
        rebuild.stand(results, &fresh);
    }
}

impl Pass for Narrow {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { initial, body } = op {
            self.repeat(rebuild, b, initial, body, results);
            return true;
        }
        if self.less_one(rebuild, b, op, results) {
            return true;
        }
        let Op::If {
            condition,
            then_region,
            else_region,
        } = op
        else {
            return false;
        };
        let Some(classes) = self.narrowed.get(&then_region).cloned() else {
            return false;
        };
        let fresh = {
            let pass = std::cell::RefCell::new(&mut *self);
            b.if_(
                rebuild.value(condition),
                &classes,
                |b| pass.borrow_mut().arm(rebuild, b, then_region, &classes),
                |b| pass.borrow_mut().arm(rebuild, b, else_region, &classes),
            )
        };
        // A result every arm answers as one constant is that constant.
        for ((&result, &value), &class) in results.iter().zip(&fresh).zip(&classes) {
            let now =
                self.answered[result.index()].map_or(value, |number| b.constant(class, number));
            rebuild.stands_for(result, now);
        }
        true
    }

    /// A narrowed loop continues with each value converted to its class.
    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let Some(Some(classes)) = self.loops.last() else {
            return false;
        };
        if terminator.exit != Exit::Continue {
            return false;
        }
        let values: Vec<ValueId> = rebuild
            .args(terminator.values)
            .into_iter()
            .zip(classes)
            .map(|(value, &class)| {
                if b.class(value) == class {
                    value
                } else {
                    b.fit_word(class, value)
                }
            })
            .collect();
        b.leave(Exit::Continue, &values);
        true
    }
}
