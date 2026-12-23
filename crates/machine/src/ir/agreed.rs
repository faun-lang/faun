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
//! [`agreed`] runs once the program is legalized, when where a list starts
//! is a word like any other. [`agreed_params`] runs before any loop is
//! written out, so that one going through a table every call passes is one
//! of a few known rounds.
//!
//! A list held in another list has its start in memory, where legalization
//! leaves nothing to tell what was written there. So legalization asks
//! [`agreed_fields`] of the program it is given. Only a few operations write
//! a list's elements, each to a buffer of one type, and a field that all of
//! them write as one constant into buffers of that type is read as it.

use rustc_hash::FxHashMap as HashMap;

use super::reuse::tail_loop;
use super::rewrite::{self, Pass, Rebuild};
use super::unread_params::reshapable;
use super::{
    Builder, Class, Exit, FunctionId, KnownId, KnownLeaf, Op, Program, RegionId, ShapeId,
    Terminator, TypeId, ValueId,
};

/// What is the same whenever the program runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Constant {
    Number(u64),
    /// An object laid out in the image.
    Object(KnownId),
}

/// What a value is known to be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// Nothing found yet: nothing reaching it has been seen.
    Open,
    /// This constant, whatever reaches it.
    Always(Constant),
    Varies,
}

impl Known {
    fn meet(self, other: Self) -> Self {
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
    let constants = agreed_fields(source);
    constants
        .iter()
        .any(Option::is_some)
        .then(|| rewrite::rebuild(source, &mut Agreed { constants }))
}

/// `source` with each parameter every call passes one constant read as it,
/// and each result every return answers with one, or `None` where there is
/// none.
///
/// Legalization finds the start and the length of a list a loop grows beside
/// its buffer. So what a loop carries stays, and so do the start and the
/// length of a list passed in a buffer that is not one constant. It knows a
/// recursive map or builder by its parameters all starting its loop, so
/// those stay too.
#[must_use]
pub(super) fn agreed_params(source: &Program) -> Option<Program> {
    let agreed = agreed_fields(source);
    let mut constants = vec![None; agreed.len()];
    for (id, function) in source.functions.iter_enumerated() {
        if let Some(body) = function.body()
            && !loops_over_itself(source, id, body)
        {
            let params = source.values(source.region(body).params);
            settle(source, &agreed, params, &mut constants);
        }
    }
    for (op, &results) in source.ops.iter().zip(&source.results) {
        if matches!(op, Op::Call { .. }) {
            settle(source, &agreed, source.values(results), &mut constants);
        }
    }
    constants
        .iter()
        .any(Option::is_some)
        .then(|| rewrite::rebuild(source, &mut Agreed { constants }))
}

/// Whether the function `id` only starts a loop with its parameters, and
/// calls itself in it.
fn loops_over_itself(source: &Program, id: FunctionId, body: RegionId) -> bool {
    tail_loop(source, body).is_some()
        && source
            .walk_within(body)
            .any(|(op, _)| matches!(*op, Op::Call { function, .. } if function == id))
}

/// Take what `values`, passed or answered together, are `agreed` to be into
/// `constants`, but for the start and the length of a list that varies.
fn settle(
    source: &Program,
    agreed: &[Option<Constant>],
    values: &[ValueId],
    constants: &mut [Option<Constant>],
) {
    let mut kept = 0_u32;
    for &value in values {
        let constant = agreed[value.index()];
        if matches!(source.class(value), Class::Buffer(_)) {
            kept = if constant.is_none() { 2 } else { 0 };
        } else if kept > 0 {
            kept -= 1;
            continue;
        }
        constants[value.index()] = constant;
    }
}

/// The constant each read of a field of a list's elements reads, by the value
/// read, where whatever wrote that field wrote one constant.
#[must_use]
pub(super) fn agreed_fields(source: &Program) -> Vec<Option<Constant>> {
    if takes_objects(source) {
        return vec![None; source.values_count()];
    }
    Facts::of(source).constants()
}

/// Whether anything outside the program gives it a cell or a buffer, whose
/// elements nothing in it wrote.
fn takes_objects(source: &Program) -> bool {
    let objects = |classes| {
        source
            .signature(classes)
            .iter()
            .any(|class| class.is_object())
    };
    source.functions.iter_enumerated().any(|(id, function)| {
        id == source.entry() && objects(function.params)
            || function.body().is_none() && objects(function.returns.classes())
    })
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
    /// What is written to each field of the elements in buffers of a type.
    fields: HashMap<(TypeId, usize), Known>,
    /// The same of the program's static lists, which name a shape alone.
    statics: HashMap<(ShapeId, usize), Known>,
    /// Whether this sweep has found anything new.
    changed: bool,
}

fn static_fields(source: &Program) -> HashMap<(ShapeId, usize), Known> {
    let mut fields = HashMap::default();
    for object in source
        .known
        .pool
        .iter()
        .filter(|object| object.tag.is_none())
    {
        let width = source.shaped(object.shape).len();
        for (at, leaf) in object.leaves.iter().enumerate() {
            let known = match leaf {
                KnownLeaf::Number(number) => Known::Always(Constant::Number(number)),
                KnownLeaf::Object(id) => Known::Always(Constant::Object(id)),
                KnownLeaf::Natural(_) => Known::Varies,
            };
            let field = fields
                .entry((object.shape, at % width))
                .or_insert(Known::Open);
            *field = field.meet(known);
        }
    }
    fields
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
            fields: HashMap::default(),
            statics: static_fields(source),
            changed: false,
        }
    }

    /// The constant each parameter, result and field read is, where it is
    /// always one.
    fn constants(mut self) -> Vec<Option<Constant>> {
        while self.sweep() {}
        self.values
            .iter()
            .zip(&self.reached)
            .map(|(&known, &reached)| match known {
                Known::Always(constant) if reached => Some(constant),
                _ => None,
            })
            .collect()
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
            Op::Constant { value } => {
                self.values[results[0].index()] = Known::Always(Constant::Number(value));
            }
            Op::Known(id) => {
                self.values[results[0].index()] = Known::Always(Constant::Object(id));
            }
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
            _ if self.list(op, results) => {}
            _ => {
                for result in results {
                    self.values[result.index()] = Known::Varies;
                }
            }
        }
    }

    /// Follow what `op` reads of a list's elements, or writes to them.
    /// Whether that is all it answers.
    fn list(&mut self, op: &Op, results: &[ValueId]) -> bool {
        let (operands, before_fields, keeps_start) = match *op {
            Op::BufferField {
                buffer,
                index,
                shape,
                ..
            } => {
                self.reach(results[0], self.field(buffer, shape, index));
                return true;
            }
            // What is written through an address says nothing of itself.
            Op::BufferAt { buffer, shape, .. } => {
                for at in 0..self.source.shaped(shape).len() {
                    self.write_field(buffer, at, Known::Varies);
                }
                return false;
            }
            Op::BufferRepeat { operands, .. } => (operands, 1, false),
            Op::BufferPush { operands, .. } => (operands, 3, false),
            Op::BufferAppend { operands, .. } => (operands, 3, true),
            Op::BufferReplace { operands, .. } | Op::BufferReserve { operands, .. } => {
                (operands, 4, true)
            }
            _ => return false,
        };
        let operands = self.source.values(operands);
        self.write(results[0], &operands[before_fields..]);
        if keeps_start {
            self.values[results[0].index()] = Known::Varies;
            self.keep_start(results[1], operands[1]);
        }
        keeps_start
    }

    /// A list grown or changed in place starts where it did, and one copied
    /// first starts at zero.
    fn keep_start(&mut self, result: ValueId, start: ValueId) {
        self.reach(result, Known::Always(Constant::Number(0)));
        self.reach(result, self.values[start.index()]);
    }

    /// What is written to the field `index` of `buffer`'s elements.
    fn field(&self, buffer: ValueId, shape: ShapeId, index: u32) -> Known {
        let index = usize::try_from(index).expect("a field of a shape");
        let held = self.held_as(buffer);
        let written = held.iter().map(|&ty| self.fields.get(&(ty, index)));
        written
            .chain([self.statics.get(&(shape, index))])
            .flatten()
            .fold(Known::Open, |all, &known| all.meet(known))
    }

    /// The types `buffer` may have been built as.
    fn held_as(&self, buffer: ValueId) -> Vec<TypeId> {
        let class = self.source.class(buffer);
        let ty = class.object_type().expect("a buffer has a type");
        self.source.types.members(&ty).to_vec()
    }

    fn write(&mut self, buffer: ValueId, fields: &[ValueId]) {
        for (at, field) in fields.iter().enumerate() {
            self.write_field(buffer, at, self.values[field.index()]);
        }
    }

    fn write_field(&mut self, buffer: ValueId, at: usize, known: Known) {
        for ty in self.held_as(buffer) {
            let field = self.fields.entry((ty, at)).or_insert(Known::Open);
            let now = field.meet(known);
            self.changed |= now != *field;
            *field = now;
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
    constants: Vec<Option<Constant>>,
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
                let class = source.class(was);
                match self.constants[was.index()] {
                    Some(Constant::Number(number)) if !class.is_object() => {
                        b.constant(class, number)
                    }
                    Some(Constant::Object(id)) => b.push_known(id, class),
                    _ => now,
                }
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
