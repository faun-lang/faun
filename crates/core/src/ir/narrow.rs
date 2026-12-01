//! A natural joined from arms that each hold a narrower number, held as
//! narrow as the arms hold it.
//!
//! Lowering holds a value at the class its type's layout gives it, and a
//! tuple's fields have one layout for every tuple of that type in the
//! program: deflate's search answers a length and a distance, both below a
//! few hundred thousand, as a pair of naturals, because pairs of naturals
//! elsewhere hold anything. So where an arm answers a pair of numbers it
//! has bounded, each is made a natural to leave the arm, and read back as
//! a word where the pair is taken apart, a test of whether it names an
//! object on the way and a call to read one out where it does. In a loop
//! that is a call the allocator has to keep every register clear for.
//!
//! Where every arm of an `if` answers a number of a known class, or a
//! natural made from one, its answer is held at the class that admits
//! what each arm's does, and made a natural after the `if` only where
//! something reads it as one. Read back as a narrower class, it is
//! converted from the narrow answer, and the natural goes unread.
//!
//! This runs before legalization, which is where a natural becomes a
//! handle and the claims it holds are counted; a number made a natural
//! after the `if` rather than in each arm holds the same claims, which is
//! none, as every number it was made from is a word.

use std::cell::RefCell;

use barb::Bounds;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Exit, Op, Program, RegionId, Terminator, ValueId};

/// `source` with each natural an `if` answers from narrower numbers held
/// as narrow as they are.
#[must_use]
pub(super) fn narrow(source: &Program) -> Program {
    let found = Found::of(source);
    if found.bounds.iter().all(Option::is_none) {
        return source.clone();
    }
    rewrite::rebuild(
        source,
        &mut Narrow {
            found,
            held: vec![None; source.values_count()],
            arms: Vec::new(),
        },
    )
}

/// What each natural an `if` answers is held at instead, and what wrote
/// each value, for following a natural to the number it was made from.
struct Found {
    bounds: Vec<Option<Bounds>>,
    writers: Vec<Option<Op>>,
}

impl Found {
    fn of(source: &Program) -> Self {
        let mut found = Self {
            bounds: vec![None; source.values_count()],
            writers: vec![None; source.values_count()],
        };
        for function in source.functions() {
            if let Some(body) = function.body() {
                found.region(source, body);
            }
        }
        found
    }

    /// Decide every `if` in `region`, those within an arm before the `if`
    /// whose arm it is, since an arm may answer what an inner one does.
    fn region(&mut self, source: &Program, region: RegionId) {
        for (op, results) in source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(source, then_region);
                    self.region(source, else_region);
                    self.decide(source, [then_region, else_region], results);
                }
                Op::Loop { body, .. } => self.region(source, body),
                _ => {}
            }
            for &result in results {
                self.writers[result.index()] = Some(*op);
            }
        }
    }

    /// Hold each natural the `if` of `arms` answers at what every arm that
    /// answers anything answers it from, where each does from a number.
    fn decide(&mut self, source: &Program, arms: [RegionId; 2], results: &[ValueId]) {
        for (at, &result) in results.iter().enumerate() {
            if source.class(result) != Class::Natural {
                continue;
            }
            let answered: Option<Vec<Bounds>> = arms
                .iter()
                .filter_map(|&arm| answer(source, arm, at))
                .map(|value| self.number(source, value))
                .collect();
            let joined = answered.and_then(|all| all.into_iter().reduce(Bounds::or));
            // A class as wide as a word wraps where it is worked out, which
            // a natural never does; nothing here is worked out, but nothing
            // here needs one that wide either.
            if let Some(joined) = joined
                && joined.width().is_some_and(|bits| bits < 64)
            {
                self.bounds[result.index()] = Some(joined);
            }
        }
    }

    /// What `value` is known to be, where it is a number, or a natural
    /// made from one or answered as one.
    fn number(&self, source: &Program, value: ValueId) -> Option<Bounds> {
        match source.class(value) {
            Class::Held(bounds) => Some(bounds),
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

/// What `arm` answers in place `at`, where it answers anything.
fn answer(source: &Program, arm: RegionId, at: usize) -> Option<ValueId> {
    let exit = source.region(arm).terminator?;
    (exit.exit == Exit::Yield).then(|| source.values(exit.values)[at])
}

/// The rewrite: each such `if` answering the narrow number, and what read
/// its natural reading that made after it.
struct Narrow {
    found: Found,
    /// What the new program holds each narrowed answer as, narrow.
    held: Vec<Option<ValueId>>,
    /// For each `if` being written, innermost last, the class each answer
    /// its arms give is held at where it is narrowed.
    arms: Vec<Vec<Option<Class>>>,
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
            Op::Convert { value } if reads_back(rebuild, results[0]) => {
                let Some(narrow) = self.held[value.index()] else {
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
        if terminator.exit != Exit::Yield {
            return false;
        }
        let Some(classes) = self.arms.last() else {
            return false;
        };
        if classes.iter().all(Option::is_none) {
            return false;
        }
        let source = rebuild.source();
        let values: Vec<ValueId> = source
            .values(terminator.values)
            .iter()
            .zip(classes.clone())
            .map(|(&old, class)| {
                class.map_or_else(
                    || rebuild.value(old),
                    |class| self.held_at(rebuild, b, old, class),
                )
            })
            .collect();
        b.yield_(&values);
        true
    }
}

/// Whether what a conversion writes is something other than a natural,
/// which is what reading a narrowed answer back is.
fn reads_back(rebuild: &Rebuild<'_>, result: ValueId) -> bool {
    rebuild.source().class(result) != Class::Natural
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
        let source = rebuild.source();
        let narrowed: Vec<Option<Class>> = results
            .iter()
            .map(|&result| self.found.bounds[result.index()].map(Class::Held))
            .collect();
        let classes: Vec<Class> = results
            .iter()
            .zip(&narrowed)
            .map(|(&result, class)| class.unwrap_or_else(|| source.class(result)))
            .collect();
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
        for ((&was, now), class) in results.iter().zip(fresh).zip(narrowed) {
            if class.is_some() {
                self.held[was.index()] = Some(now);
                rebuild.stands_for(was, b.convert(Class::Natural, now));
            } else {
                rebuild.stands_for(was, now);
            }
        }
    }

    /// The number `old`, a natural an arm answers, held at `class`.
    fn held_at(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        old: ValueId,
        class: Class,
    ) -> ValueId {
        let source = rebuild.source();
        let number = match (source.class(old), self.found.writers[old.index()]) {
            (Class::Held(_), _) => rebuild.value(old),
            _ if let Some(held) = self.held[old.index()] => held,
            (_, Some(Op::Convert { value })) => rebuild.value(value),
            (_, Some(Op::Constant { value })) => return b.constant(class, value),
            _ => unreachable!("a narrowed answer is a number in every arm"),
        };
        if b.class(number) == class {
            number
        } else {
            b.convert(class, number)
        }
    }
}
