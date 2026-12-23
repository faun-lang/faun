//! Parameters and results that are one constant whichever way they are
//! reached, read as that constant.
//!
//! A list that is never taken apart from its front starts at the first
//! element of its buffer wherever it goes: what makes it says so, and every
//! loop, branch and call it goes through hands that nought on. Followed one
//! loop at a time, a call within hides it, and a function calling itself
//! hides its own. So each parameter and each result of the whole program is
//! taken to be the first constant found reaching it until another value is
//! found reaching it too.
//!
//! This runs once the program is legalized, when where a list starts is a
//! word like any other.

use super::rewrite::{self, Pass, Rebuild};
use super::unread_params::reshapable;
use super::{Builder, Exit, FunctionId, Op, Program, RegionId, Terminator, ValueId};

/// What a value is known to be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// Nothing found yet: nothing reaching it has been seen.
    Open,
    /// This constant, whatever reaches it.
    Always(u64),
    Varies,
}

impl Known {
    const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Open, known) | (known, Self::Open) => known,
            (Self::Always(a), Self::Always(b)) if a == b => self,
            _ => Self::Varies,
        }
    }
}

/// `source` with each such parameter and result read as its constant, or
/// `None` where there is none.
#[must_use]
pub(crate) fn agreed(source: &Program) -> Option<Program> {
    let mut facts = Facts::of(source);
    while facts.sweep() {}
    let constants: Vec<Option<u64>> = facts
        .values
        .iter()
        .enumerate()
        .map(|(at, &known)| match known {
            Known::Always(number) if facts.reached[at] => Some(number),
            _ => None,
        })
        .collect();
    constants
        .iter()
        .any(Option::is_some)
        .then(|| rewrite::rebuild(source, &mut Agreed { constants }))
}

/// What has been found so far.
struct Facts<'a> {
    source: &'a Program,
    values: Vec<Known>,
    /// Whether each value is a parameter or result other values reach, which
    /// is not a constant already.
    reached: Vec<bool>,
    /// What each function answers.
    results: Vec<Vec<Known>>,
    /// Whether this sweep has found anything new.
    changed: bool,
}

/// Where the values a region leaves with go.
#[derive(Clone, Copy)]
struct Leaving<'a> {
    /// The function returned from.
    function: FunctionId,
    /// The results of the branch yielded to.
    yielded: &'a [ValueId],
    /// The parameters of the loop around, for another round.
    continued: &'a [ValueId],
    /// The results of that loop.
    broken: &'a [ValueId],
}

impl<'a> Facts<'a> {
    fn of(source: &'a Program) -> Self {
        let results = source
            .functions
            .iter()
            .map(|function| {
                let count = source.signature(function.returns.classes()).len();
                let body = function.body();
                vec![body.map_or(Known::Varies, |_| Known::Open); count]
            })
            .collect();
        let mut values = vec![Known::Open; source.values_count()];
        for (id, function) in source.functions.iter_enumerated() {
            if let Some(body) = function.body()
                && !reshapable(source, id)
            {
                for &param in source.values(source.region(body).params) {
                    values[param.index()] = Known::Varies;
                }
            }
        }
        Self {
            source,
            values,
            reached: vec![false; source.values_count()],
            results,
            changed: false,
        }
    }

    /// Follow every value once more. Whether anything new was found.
    fn sweep(&mut self) -> bool {
        self.changed = false;
        for (function, declared) in self.source.functions.iter_enumerated() {
            if let Some(body) = declared.body() {
                let leaving = Leaving {
                    function,
                    yielded: &[],
                    continued: &[],
                    broken: &[],
                };
                self.region(body, leaving);
            }
        }
        self.changed
    }

    /// Note that `known` reaches `value`.
    fn reach(&mut self, value: ValueId, known: Known) {
        let was = self.values[value.index()];
        let now = was.meet(known);
        self.reached[value.index()] = true;
        self.values[value.index()] = now;
        self.changed |= now != was;
    }

    /// Note that each of `by` reaches the value in its place in `values`.
    fn reach_all(&mut self, values: &[ValueId], by: &[ValueId]) {
        for (&value, &by) in values.iter().zip(by) {
            self.reach(value, self.values[by.index()]);
        }
    }

    /// Note that `function` is called with `args`.
    fn enter(&mut self, function: FunctionId, args: &[ValueId]) {
        if let Some(body) = self.source.function(function).body() {
            self.reach_all(self.params(body), args);
        }
    }

    /// Note that `function` can answer `by`.
    fn answer(&mut self, function: FunctionId, by: &[Known]) {
        for (result, &known) in self.results[function.index()].iter_mut().zip(by) {
            let now = result.meet(known);
            self.changed |= now != *result;
            *result = now;
        }
    }

    fn params(&self, region: RegionId) -> &'a [ValueId] {
        self.source.values(self.source.region(region).params)
    }

    fn region(&mut self, region: RegionId, leaving: Leaving<'a>) {
        let source = self.source;
        for (op, results) in source.walk(region) {
            self.op(op, results, leaving);
        }
        if let Some(terminator) = source.region(region).terminator {
            self.leave(terminator, leaving);
        }
    }

    fn op(&mut self, op: &Op, results: &'a [ValueId], leaving: Leaving<'a>) {
        match *op {
            Op::Constant { value } => self.values[results[0].index()] = Known::Always(value),
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                for arm in [then_region, else_region] {
                    let yielded = results;
                    self.region(arm, Leaving { yielded, ..leaving });
                }
            }
            Op::Loop { initial, body } => {
                let continued = self.params(body);
                self.reach_all(continued, self.source.values(initial));
                let leaving = Leaving {
                    continued,
                    broken: results,
                    ..leaving
                };
                self.region(body, leaving);
            }
            Op::Call { function, args, .. } => {
                self.enter(function, self.source.values(args));
                for (at, &result) in results.iter().enumerate() {
                    self.reach(result, self.results[function.index()][at]);
                }
            }
            _ => {
                for result in results {
                    self.values[result.index()] = Known::Varies;
                }
            }
        }
    }

    fn leave(&mut self, Terminator { exit, values }: Terminator, leaving: Leaving<'a>) {
        let values = self.source.values(values);
        match exit {
            Exit::Yield => self.reach_all(leaving.yielded, values),
            Exit::Continue => self.reach_all(leaving.continued, values),
            Exit::Break => self.reach_all(leaving.broken, values),
            Exit::Return => {
                let known: Vec<_> = values
                    .iter()
                    .map(|value| self.values[value.index()])
                    .collect();
                self.answer(leaving.function, &known);
            }
            Exit::TailCall(called) => {
                self.enter(called, values);
                let known = self.results[called.index()].clone();
                self.answer(leaving.function, &known);
            }
        }
    }
}

/// The rewrite: what reads such a parameter or result reads a constant,
/// and pruning takes out what nothing reads any more.
struct Agreed {
    constants: Vec<Option<u64>>,
}

impl Agreed {
    /// What the program now reads for each of `old`, written as `new`.
    fn read(
        &self,
        source: &Program,
        b: &mut Builder,
        old: &[ValueId],
        new: &[ValueId],
    ) -> Vec<ValueId> {
        old.iter()
            .zip(new)
            .map(|(&was, &now)| {
                self.constants[was.index()]
                    .filter(|_| !source.class(was).is_object())
                    .map_or(now, |number| b.constant(source.class(was), number))
            })
            .collect()
    }
}

impl Pass for Agreed {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let source = rebuild.source();
        match op {
            Op::Loop { initial, body } => {
                let start = super::steady::started(rebuild, b, initial, body);
                let params = source.values(source.region(body).params);
                let fresh = b.loop_(&start, &rebuild.classes(results), |b, now| {
                    let own = self.read(source, b, params, now);
                    rebuild.region(b, body, &own, self);
                });
                rebuild.stand(results, &fresh);
            }
            Op::If { .. } | Op::Call { .. } => rebuild.copy(b, op, results, &mut *self),
            _ => return false,
        }
        let fresh: Vec<_> = results
            .iter()
            .map(|&result| rebuild.value(result))
            .collect();
        let own = self.read(source, b, results, &fresh);
        rebuild.stand(results, &own);
        true
    }

    fn enter(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        let source = rebuild.source();
        let body = source.functions[function].body().expect("an entered body");
        self.read(source, b, source.values(source.region(body).params), params)
    }
}
