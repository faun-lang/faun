//! A branch's results, as narrow as what its arms answer.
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

use rustc_hash::FxHashMap as HashMap;

use super::model::{Exit, Terminator};
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Op, Program, RegionId, ValueId};

/// `source` with each branch's results narrowed to what its arms answer,
/// if any can be.
#[must_use]
pub(super) fn narrow_branches(source: &Program) -> Option<Program> {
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
    let narrowed = narrowed_branches(source, &answered);
    if narrowed.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(
        source,
        &mut Narrow {
            narrowed,
            constants,
            answered,
        },
    ))
}

/// The classes of each branch's results, by its first arm, for each branch
/// with a result to narrow or answered as one constant.
fn narrowed_branches(source: &Program, answered: &[Option<u64>]) -> HashMap<RegionId, Vec<Class>> {
    let highs = super::bounds::branch_highs(source);
    let mut narrowed = HashMap::default();
    for (op, results) in source.regions.ids().flat_map(|region| source.walk(region)) {
        let Op::If { then_region, .. } = *op else {
            continue;
        };
        let classes: Vec<Class> = results
            .iter()
            .map(|&result| narrower(source.class(result), highs[result.index()]))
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

/// `class` held to at most `high`, where that is narrower.
fn narrower(class: Class, high: Option<u64>) -> Class {
    let Some(high) = high else {
        return class;
    };
    match class {
        Class::Word => Class::Bounded(barb::Bounds {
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

impl Pass for Narrow {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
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

    fn exit(&mut self, _rebuild: &Rebuild<'_>, _b: &mut Builder, _terminator: Terminator) -> bool {
        false
    }
}
