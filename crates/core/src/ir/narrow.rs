//! A natural joined from arms that each hold a narrower number, held as
//! narrow as the arms hold it.
//!
//! Lowering holds a value at the class its type's layout gives it, and a
//! tuple's fields have one layout for every tuple of that type in the
//! program: deflate's search answers a length and a distance, both below a
//! few hundred thousand, as a pair of naturals, because pairs of naturals
//! elsewhere hold anything. So where an arm answers a pair of numbers it
//! has bounded, each is made a natural to leave the arm, and read back as
//! a word where the pair is destructured, a test of whether it names an
//! object on the way and a call to read one out where it does. In a loop
//! that is a call the allocator has to keep every register clear for.
//!
//! Where every arm of an `if` answers a number of a known class, or a
//! natural made from one, its answer is held at the class that admits
//! what each arm's does, and made a natural after the `if` only where
//! something reads it as one. Read back as a narrower class, it is
//! converted from the narrow answer, and the natural goes unread. A loop
//! is the same, its `Break`s the arms: the search's chain walk leaves with
//! its best match, which the arms after it take apart.
//!
//! This runs before legalization, which is where a natural becomes a
//! handle and the claims it holds are counted; a number made a natural
//! after the `if` rather than in each arm holds the same claims, which is
//! none, as every number it was made from is a word.

use std::cell::RefCell;

use barb::Bounds;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Exit, Op, Program, Range, RegionId, Terminator, ValueId};

/// `source` with each natural an `if` answers from narrower numbers held
/// as narrow as they are.
#[must_use]
pub(super) fn narrow(source: &Program) -> Program {
    let found = Found::of(source);
    if found.bounds.iter().all(Option::is_none) && found.least.iter().all(Option::is_none) {
        return source.clone();
    }
    rewrite::rebuild(
        source,
        &mut Narrow {
            found,
            bounded: vec![None; source.values_count()],
            arms: Vec::new(),
            loops: Vec::new(),
        },
    )
}

/// What each natural an `if` answers is held at instead, and what wrote
/// each value, for following a natural to the number it was made from.
struct Found {
    bounds: Vec<Option<Bounds>>,
    /// What each natural an `if` answers as the lesser of two numbers is
    /// held at instead: the class of the one a machine already holds.
    least: Vec<Option<Class>>,
    writers: Vec<Option<Op>>,
}

impl Found {
    fn of(source: &Program) -> Self {
        let mut found = Self {
            bounds: vec![None; source.values_count()],
            least: vec![None; source.values_count()],
            writers: vec![None; source.values_count()],
        };
        for function in source.functions() {
            if let Some(body) = function.body() {
                found.region(source, body);
            }
        }
        found
    }

    /// Decide every `if` and loop in `region`, those within one before it,
    /// since an arm may answer what an inner one does.
    fn region(&mut self, source: &Program, region: RegionId) {
        for (op, results) in source.walk(region) {
            match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.region(source, then_region);
                    self.region(source, else_region);
                    let branches: Vec<_> = [then_region, else_region]
                        .into_iter()
                        .filter_map(|arm| leaving(source, arm, Exit::Yield))
                        .collect();
                    self.decide(source, &branches, results);
                    if let [then, otherwise] = branches.as_slice() {
                        self.lesser(source, condition, [then, otherwise], results);
                    }
                }
                Op::Loop { body, .. } => {
                    self.region(source, body);
                    self.decide(source, &breaks(source, body), results);
                }
                _ => {}
            }
            for &result in results {
                self.writers[result.index()] = Some(*op);
            }
        }
    }

    /// Hold each natural answered as one of `results` says at what every
    /// one of them answers it from, where each does from a number.
    fn decide(&mut self, source: &Program, branches: &[Vec<ValueId>], results: &[ValueId]) {
        for (at, &result) in results.iter().enumerate() {
            if source.class(result) != Class::Natural {
                continue;
            }
            let branch_bounds: Option<Vec<Bounds>> = branches
                .iter()
                .map(|values| self.number(source, values[at]))
                .collect();
            let joined = branch_bounds.and_then(|all| all.into_iter().reduce(Bounds::or));
            // A class as wide as a word wraps where it is evaluated, which
            // a natural never does; nothing here is evaluated, but nothing
            // here needs one that wide either.
            if let Some(joined) = joined
                && joined.width().is_some_and(|bits| bits < 64)
            {
                self.bounds[result.index()] = Some(joined);
            }
        }
    }

    /// Hold each natural the `if` on `condition` answers as the lesser of
    /// the two it compares -- the first where it is less, the second
    /// otherwise -- at the class of one held as a number, which the lesser
    /// is no more than: a list's length and a count taken or dropped, the
    /// count a natural of any size and the length a word.
    fn lesser(
        &mut self,
        source: &Program,
        condition: ValueId,
        [then, otherwise]: [&[ValueId]; 2],
        results: &[ValueId],
    ) {
        let Some(Op::Compare {
            relation: super::Relation::Less,
            left,
            right,
        }) = self.writers[condition.index()]
        else {
            return;
        };
        for (at, &result) in results.iter().enumerate() {
            let narrowed = self.bounds[result.index()].is_some();
            if narrowed || source.class(result) != Class::Natural {
                continue;
            }
            if (then[at], otherwise[at]) != (left, right) {
                continue;
            }
            self.least[result.index()] = [left, right]
                .into_iter()
                .find_map(|value| self.machine(source, value));
        }
    }

    /// The class a machine holds `value` at, where it is a natural made
    /// from a word or a number, or one itself.
    fn machine(&self, source: &Program, value: ValueId) -> Option<Class> {
        let class = match (source.class(value), self.writers[value.index()]) {
            (Class::Natural, Some(Op::Convert { value })) => source.class(value),
            (class, _) => class,
        };
        matches!(class, Class::Word | Class::Bounded(_)).then_some(class)
    }

    /// What `value` is known to be, where it is a number, or a natural
    /// made from one or answered as one.
    fn number(&self, source: &Program, value: ValueId) -> Option<Bounds> {
        match source.class(value) {
            Class::Bounded(bounds) => Some(bounds),
            Class::Natural => {
                self.bounds[value.index()].or_else(|| match self.writers[value.index()]? {
                    Op::Convert { value } => source.class(value).facts(),
                    Op::Constant { value } => Some(Bounds::at(value)),
                    _ => None,
                })
            }
            _ => None,
        }
    }
}

/// What `region` forwards where it leaves by `exit`.
fn leaving(source: &Program, region: RegionId, exit: Exit) -> Option<Vec<ValueId>> {
    let leaves = source.region(region).terminator?;
    (leaves.exit == exit).then(|| source.values(leaves.values).to_vec())
}

/// What each `Break` of the loop of `body` answers: those in its arms,
/// and not those of a loop within it, which leave that loop.
fn breaks(source: &Program, body: RegionId) -> Vec<Vec<ValueId>> {
    let mut found = Vec::new();
    let mut regions = vec![body];
    while let Some(region) = regions.pop() {
        for (op, _) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                regions.extend([then_region, else_region]);
            }
        }
        found.extend(leaving(source, region, Exit::Break));
    }
    found
}

/// The rewrite: each such `if` or loop answering the narrow number, and
/// what read its natural reading that made after it.
struct Narrow {
    found: Found,
    /// What the new program holds each narrowed answer as, narrow.
    bounded: Vec<Option<ValueId>>,
    /// For each `if` being written, innermost last, the class each answer
    /// its arms give is held at where it is narrowed.
    arms: Vec<Vec<Option<Class>>>,
    /// The same for each loop being written and what it leaves with.
    loops: Vec<Vec<Option<Class>>>,
}

impl Pass for Narrow {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.branch(rebuild, b, condition, [then_region, else_region], results);
                true
            }
            Op::Loop { initial, body } => {
                self.looped(rebuild, b, initial, body, results);
                true
            }
            Op::Convert { value } if reads_back(rebuild, results[0]) => {
                let Some(narrow) = self.bounded[value.index()] else {
                    return false;
                };
                let class = rebuild.source().class(results[0]);
                rebuild.stands_for(results[0], b.convert(class, narrow));
                true
            }
            _ => false,
        }
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let classes = match terminator.exit {
            Exit::Yield => self.arms.last(),
            Exit::Break => self.loops.last(),
            Exit::Continue | Exit::Return => None,
        };
        let Some(classes) = classes.filter(|classes| classes.iter().any(Option::is_some)) else {
            return false;
        };
        let source = rebuild.source();
        let values: Vec<ValueId> = source
            .values(terminator.values)
            .iter()
            .zip(classes.clone())
            .map(|(&old, class)| {
                class.map_or_else(
                    || rebuild.value(old),
                    |class| self.bounded_at(rebuild, b, old, class),
                )
            })
            .collect();
        if terminator.exit == Exit::Yield {
            b.yield_(&values);
        } else {
            b.break_(&values);
        }
        true
    }
}

/// Whether what a conversion writes is something other than a natural,
/// which is what reading a narrowed answer back is.
fn reads_back(rebuild: &Rebuild<'_>, result: ValueId) -> bool {
    rebuild.source().class(result) != Class::Natural
}

struct ResultPlan {
    narrowed: Vec<Option<Class>>,
    classes: Vec<Class>,
}

impl Narrow {
    /// The `if` on `condition` with `arms`, each narrowed answer held
    /// narrow and made a natural after it.
    fn branch(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) {
        let ResultPlan { narrowed, classes } = self.result_plan(rebuild.source(), results);
        self.arms.push(narrowed.clone());
        let condition = rebuild.value(condition);
        let fresh = {
            // Both arms walk with this pass, one after the other.
            let pass = RefCell::new(&mut *self);
            b.if_(
                condition,
                &classes,
                |b| rebuild.region(b, arms[0], &[], &mut **pass.borrow_mut()),
                |b| rebuild.region(b, arms[1], &[], &mut **pass.borrow_mut()),
            )
        };
        self.arms.pop();
        self.record_results(rebuild, b, results, &fresh, &narrowed);
    }

    /// The loop of `body` started with `initial`, each narrowed answer it
    /// leaves with held narrow and made a natural after it.
    fn looped(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let ResultPlan { narrowed, classes } = self.result_plan(source, results);
        // A loop iterates at the classes it was written with.
        let params = source.values(source.region(body).params);
        let initial: Vec<ValueId> = rebuild
            .args(initial)
            .into_iter()
            .zip(params)
            .map(|(value, &param)| {
                let class = source.class(param);
                if b.class(value) == class {
                    value
                } else {
                    b.convert(class, value)
                }
            })
            .collect();
        self.loops.push(narrowed.clone());
        let fresh = b.loop_(&initial, &classes, |b, params| {
            rebuild.region(b, body, params, self);
        });
        self.loops.pop();
        self.record_results(rebuild, b, results, &fresh, &narrowed);
    }

    /// Which of `results` are narrowed, to what, and the class each is
    /// answered at.
    fn result_plan(&self, source: &Program, results: &[ValueId]) -> ResultPlan {
        let narrowed: Vec<Option<Class>> = results
            .iter()
            .map(|&result| {
                self.found.bounds[result.index()]
                    .map(Class::Bounded)
                    .or_else(|| self.found.least[result.index()])
            })
            .collect();
        let classes = results
            .iter()
            .zip(&narrowed)
            .map(|(&result, class)| class.unwrap_or_else(|| source.class(result)))
            .collect();
        ResultPlan { narrowed, classes }
    }

    /// Say what stands for each of `results`, answered as `fresh`: a
    /// narrowed one, made a natural.
    fn record_results(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        results: &[ValueId],
        fresh: &[ValueId],
        narrowed: &[Option<Class>],
    ) {
        for ((&was, &now), class) in results.iter().zip(fresh).zip(narrowed) {
            if class.is_some() {
                self.bounded[was.index()] = Some(now);
                rebuild.stands_for(was, b.convert(Class::Natural, now));
            } else {
                rebuild.stands_for(was, now);
            }
        }
    }

    /// The number `old`, a natural an arm answers, held at `class`.
    fn bounded_at(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        old: ValueId,
        class: Class,
    ) -> ValueId {
        let source = rebuild.source();
        let number = match (source.class(old), self.found.writers[old.index()]) {
            (Class::Bounded(_), _) => rebuild.value(old),
            _ if let Some(bounded) = self.bounded[old.index()] => bounded,
            (_, Some(Op::Convert { value })) => rebuild.value(value),
            (_, Some(Op::Constant { value })) => return b.constant(class, value),
            // The lesser of two compared, answered where it is no more than
            // the other, so it fits where the other does.
            _ => rebuild.value(old),
        };
        if b.class(number) == class {
            number
        } else {
            b.convert(class, number)
        }
    }
}
