//! Narrows the results of branches and the parameters of loops.
//!
//! Lowering often gives a branch's result a whole word, even if its arms can
//! only return small numbers. For example, `if count < got then 0 else got` is
//! at most `count`. Such a result gets the class of the numbers that its arms
//! return, and each arm converts its value to that class. The conversion never
//! drops bits. The target can then keep the result, and values computed from
//! it, in narrower registers.
//!
//! A loop parameter is narrowed by the rules of [`super::bounds::highs`], if
//! it starts within a bound and then counts down to zero, counts up to a
//! bound, or stays unchanged. The loop's starting values and those of each
//! round are converted to the narrower class.

use rustc_hash::FxHashMap as HashMap;

use super::model::{Exit, Range, Terminator};
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, ValueId};

/// Narrows the branch results and loop parameters of `source`, or returns
/// `None` if there are none to narrow.
///
/// A word is only narrowed to a bound that fits in `word_bits`. If the word
/// size isn't known yet, the bound has to fit in the narrowest word of any
/// target.
#[must_use]
pub(super) fn narrow_branches(source: &Program, word_bits: Option<u16>) -> Option<Program> {
    let mut constants: Vec<Option<u64>> = (0..source.values_count())
        .map(|at| source.constant_value(ValueId::at(at)))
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

/// Returns the class of `x - 1` for each narrowed loop parameter `x`.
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

/// Returns the new classes of each branch and loop that changes. A branch is
/// identified by its first arm, and a loop by its body.
///
/// A branch is also included if both arms return the same constant.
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

/// Finds the branch results that are the same constant in every arm that
/// yields. They are recorded in `answered`, and also in `constants`, so that
/// an outer branch can use them.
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

/// Returns the class of `x - 1` for an `x` of `class` that isn't zero.
const fn less_one(class: Class) -> Option<Class> {
    match class {
        Class::Bounded(barb::Bounds { high, .. }) => {
            Some(Class::Bounded(barb::Bounds { low: 0, high }))
        }
        _ => None,
    }
}

/// The number of bits in the narrowest word of any target.
const SMALLEST_WORD: u16 = 16;

/// Limits `class` to at most `high`. A word stays a word if `high` is above
/// `most`, the largest number that fits in a word, since the bounded class
/// would be wider.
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
    /// The classes of each narrowed branch's results, by its first arm, and of
    /// each narrowed loop's parameters, by its body.
    narrowed: HashMap<RegionId, Vec<Class>>,
    /// The values known to be constants, including branch results that are the
    /// same constant in every arm.
    constants: Vec<Option<u64>>,
    /// The branch results that are the same constant in every arm.
    answered: Vec<Option<u64>>,
    /// For each loop being written, the innermost last, the classes of its
    /// parameters if they are narrowed.
    loops: Vec<Option<Vec<Class>>>,
    /// The class of `x - 1` for each narrowed loop parameter `x`.
    params: HashMap<ValueId, Class>,
}

impl Narrow {
    /// Writes an arm of a narrowed branch, and converts its results to
    /// `classes`.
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
                b.leave_as(terminator, &rebuild.args(terminator.values));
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
    /// Computes `x - 1` at a narrowed class for a narrowed parameter `x`.
    ///
    /// This is only ever computed where `x` isn't zero, so the result is in
    /// the range from zero to the parameter's bound. The loop can then pass it
    /// on without a conversion.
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

    /// Writes a loop and converts its starting values to the classes of its
    /// parameters.
    ///
    /// Loops that aren't narrowed are written here too, so that `self.loops`
    /// always ends with the innermost loop, which a `Continue` exit belongs
    /// to.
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
        let fresh = b.loop_at(
            &classes,
            &initial,
            &rebuild.classes(results),
            |b, params| {
                rebuild.region(b, body, params, &mut *self);
            },
        );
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
        for ((&result, &value), &class) in results.iter().zip(&fresh).zip(&classes) {
            let now =
                self.answered[result.index()].map_or(value, |number| b.constant(class, number));
            rebuild.stands_for(result, now);
        }
        true
    }

    /// Converts the values that a narrowed loop continues with.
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
