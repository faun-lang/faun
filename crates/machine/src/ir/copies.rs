//! What is always one constant, or always another value, read as it.
//!
//! Lowering hands a program's values on through loops, branches and calls
//! which often leave them as they were: a record of settings every round of a
//! loop carries, a field a walk answers as it was passed, the nought at which
//! a list never taken apart from its front starts. Read from where it was
//! made, such a value is made once, takes no register to carry, and crosses
//! no call, once pruning takes out what nothing reads any more.
//!
//! Each parameter and each result of the whole program is taken to be the
//! first constant or earlier value found reaching it, until another is found
//! reaching it too: a call or a loop within would otherwise hide the value,
//! and a function calling itself would hide its own.
//!
//! Some values are left as they are though: see [`stand_apart`].
//!
//! A list held in another list has its start in memory, where legalization
//! leaves nothing to tell what was written there. So legalization asks
//! [`agreed_fields`] of the program it is given. Only a few operations write
//! a list's elements, each to a buffer of one type, and a field that all of
//! them write as one constant into buffers of that type is read as it.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::Replacements;
use super::{
    Binary, Class, Exit, FunctionId, KnownLeaf, Op, Program, RegionId, ShapeId, Terminator, TypeId,
    ValueId,
};

/// `program` with each parameter and result that is always one constant or
/// one earlier value read as that, and without what nothing reads.
#[must_use]
pub(crate) fn read_copies(mut program: Program) -> Program {
    let copies = Facts::found(&program, false).copies();
    let mut constants = HashMap::default();
    let mut first = Vec::new();
    let mut kept = Replacements::default();
    for (value, home, known) in copies {
        let same = match known {
            Known::Value(same) => same,
            Known::Constant(number) => *constants
                .entry((home, program.class(value), number))
                .or_insert_with_key(|&(_, class, number)| {
                    let constant = program.mint_constant(class, number);
                    first.push((home, constant));
                    constant
                }),
            Known::Open | Known::Varies => unreachable!("a copy is of something"),
        };
        kept.record(value, same);
    }
    kept.read_instead(&mut program);
    super::rewrite::begin_with(&mut program, first);
    super::prune(program)
}

/// Which values are read as nothing written before them but a constant.
///
/// What a branch answers whose other arm leaves the loop's round or the
/// function tells later passes what the last round hands on. Until a program
/// is legalized, the other arm also gives up the claims of what it does not
/// hand on, a loop holds the claims on what it carries, and an address is
/// all that is left of what held one.
fn stand_apart(source: &Program) -> Vec<bool> {
    let holds_claims = source.layout.is_none();
    let mut apart: Vec<_> = (source.classes.iter())
        .map(|class| holds_claims && matches!(class, Class::Address | Class::Frame(_)))
        .collect();
    for (op, &results) in source.ops.iter().zip(&source.results) {
        match *op {
            Op::Loop { body, .. } if holds_claims => {
                for run in [source.region(body).params, results] {
                    for &value in source.values(run) {
                        let class = source.class(value);
                        apart[value.index()] |= class.is_object() || class == Class::Natural;
                    }
                }
            }
            Op::If {
                then_region,
                else_region,
                ..
            } if [then_region, else_region]
                .iter()
                .any(|&arm| source.yielded(arm).is_none()) =>
            {
                for &value in source.values(results) {
                    apart[value.index()] = true;
                }
            }
            _ => {}
        }
    }
    apart
}

/// The constant each read of a field of a list's elements reads, by the value
/// read, where whatever wrote that field wrote one constant.
#[must_use]
pub(super) fn agreed_fields(source: &Program) -> Vec<Option<u64>> {
    let mut constants = vec![None; source.values_count()];
    for (value, _, known) in Facts::found(source, !takes_objects(source)).copies() {
        if let Known::Constant(number) = known {
            constants[value.index()] = Some(number);
        }
    }
    constants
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

/// What a value is known to be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// Nothing found yet: nothing reaching it has been seen.
    Open,
    /// This constant, whatever reaches it.
    Constant(u64),
    /// This value, which may be the value itself.
    Value(ValueId),
    Varies,
}

impl Known {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Open, known) | (known, Self::Open) => known,
            _ if self == other => self,
            _ => Self::Varies,
        }
    }

    /// What another function, or a list's elements, can know of this.
    const fn anywhere(self) -> Self {
        match self {
            Self::Value(_) => Self::Varies,
            _ => self,
        }
    }
}

/// What a value is known to be a copy of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Copied {
    /// As far back as it can be followed, which is what a function answers.
    first: Known,
    /// No further back than a value that stands apart, whose own claim a
    /// copy then gives up rather than one from before the loop.
    near: Known,
}

impl Copied {
    const fn alike(known: Known) -> Self {
        Self {
            first: known,
            near: known,
        }
    }

    fn map(self, change: impl Fn(Known) -> Known) -> Self {
        Self {
            first: change(self.first),
            near: change(self.near),
        }
    }

    fn meet(self, other: Self) -> Self {
        Self {
            first: self.first.meet(other.first),
            near: self.near.meet(other.near),
        }
    }
}

/// What has been found so far.
struct Facts<'a> {
    source: &'a Program,
    /// What each value is as far as is known, itself where it is no copy.
    values: Vec<Copied>,
    /// See [`stand_apart`].
    apart: Vec<bool>,
    /// What has been found reaching each parameter or result since it was
    /// last settled.
    reaching: Vec<Copied>,
    /// The region each parameter or result is written in, which is no
    /// constant already.
    homes: Vec<Option<RegionId>>,
    /// When each value was written, in the order a sweep goes.
    written: Vec<u32>,
    now: u32,
    /// What each function answers, as a constant or one of its parameters.
    answers: Vec<Vec<Known>>,
    /// What is written to each field of the elements in buffers of a type.
    fields: HashMap<(TypeId, usize), Known>,
    /// The same of the program's static lists, which name a shape alone.
    statics: HashMap<(ShapeId, usize), Known>,
    /// Whether what a list's elements read is what was written. Before
    /// legalization settles how they are stored it may not be: a short list
    /// held in an element starts where that lies.
    follows_fields: bool,
    /// What each value that is a sum adds.
    sums: Vec<Option<[ValueId; 2]>>,
    /// What each round of a loop passes the next, by the loop's body.
    rounds: HashMap<RegionId, Vec<Vec<ValueId>>>,
    /// Whether all that is found holds, so that more may be built on it.
    holds: bool,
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
                KnownLeaf::Number(number) => Known::Constant(number),
                KnownLeaf::Natural(_) | KnownLeaf::Object(_) => Known::Varies,
            };
            let field = fields
                .entry((object.shape, at % width))
                .or_insert(Known::Open);
            *field = field.meet(known);
        }
    }
    fields
}

/// Where the values a region leaves with go, but those it returns.
#[derive(Clone, Copy)]
struct Leaving<'a> {
    /// The results of the branch yielded to.
    yielded: &'a [ValueId],
    /// The results of that loop.
    broken: &'a [ValueId],
}

impl<'a> Facts<'a> {
    /// Follow every value until nothing new is found. What is known of a
    /// value only grows less at first, since each sweep starts from what the
    /// last found and asks again what reaches it.
    ///
    /// What holds then may miss what a loop hands itself unchanged: a start
    /// first taken for a constant reaches the next round as that, though it
    /// is found to vary. So sweeps go on from there, and what is known of a
    /// value only grows.
    fn found(source: &'a Program, follows_fields: bool) -> Self {
        let mut facts = Self {
            source,
            values: vec![Copied::alike(Known::Open); source.values_count()],
            apart: stand_apart(source),
            reaching: vec![Copied::alike(Known::Open); source.values_count()],
            homes: vec![None; source.values_count()],
            written: vec![0; source.values_count()],
            now: 0,
            answers: (source.functions.iter())
                .map(|function| {
                    let unseen = function.body().map_or(Known::Varies, |_| Known::Open);
                    vec![unseen; function.returns.classes().len()]
                })
                .collect(),
            fields: HashMap::default(),
            statics: static_fields(source),
            follows_fields,
            sums: sums(source),
            rounds: (source.ops.iter())
                .filter_map(|op| match *op {
                    Op::Loop { body, .. } => Some((body, source.exits(body, Exit::Continue))),
                    _ => None,
                })
                .collect(),
            holds: false,
            changed: true,
        };
        for holds in [false, true] {
            facts.holds = holds;
            facts.changed = true;
            while std::mem::take(&mut facts.changed) {
                facts.sweep();
            }
        }
        facts
    }

    fn sweep(&mut self) {
        self.now = 0;
        for (id, function) in self.source.functions.iter_enumerated() {
            if let Some(body) = function.body() {
                self.function(id, body);
            }
        }
    }

    /// Each parameter, result and field read that is a copy, with the region
    /// it is written in and what it is a copy of.
    fn copies(&self) -> Vec<(ValueId, RegionId, Known)> {
        let copy = |(at, home): (usize, &Option<RegionId>)| {
            let value = ValueId::at(at);
            let known = self.values[at].near;
            let found = known != Known::Open && known != Known::Value(value);
            found.then_some((value, (*home)?, known))
        };
        self.homes.iter().enumerate().filter_map(copy).collect()
    }

    fn function(&mut self, function: FunctionId, body: RegionId) {
        for &param in self.params(body) {
            self.home(param, Some(body));
            let known = if self.source.is_reshapable(function) {
                self.reaching(param)
            } else {
                Copied::alike(Known::Varies)
            };
            self.settle(param, known);
        }
        let mut answers = vec![Known::Open; self.answers[function.index()].len()];
        let leaving = Leaving {
            yielded: &[],
            broken: &[],
        };
        self.region(body, leaving, &mut answers);
        let params = self.params(body);
        for answer in &mut answers {
            if matches!(answer, Known::Value(value) if !params.contains(value)) {
                *answer = Known::Varies;
            }
        }
        self.changed |= self.answers[function.index()] != answers;
        self.answers[function.index()] = answers;
    }

    fn home(&mut self, value: ValueId, home: Option<RegionId>) {
        self.written[value.index()] = self.now;
        self.homes[value.index()] = home;
    }

    /// What reaches `value` since this was last asked.
    fn reaching(&mut self, value: ValueId) -> Copied {
        std::mem::replace(
            &mut self.reaching[value.index()],
            Copied::alike(Known::Open),
        )
    }

    /// Note that `known` is all that reaches `value`, written just now. What
    /// was made after that is out of its reach.
    fn settle(&mut self, value: ValueId, known: Copied) {
        let mut known = known.map(|known| self.within_reach(value, known));
        if self.apart[value.index()] && matches!(known.near, Known::Value(_)) {
            known.near = Known::Value(value);
        }
        let before = self.values[value.index()];
        if self.holds {
            let itself = Known::Value(value);
            let better = |old, new| match new {
                Known::Open => old,
                _ if old == itself => new,
                _ => old,
            };
            known = Copied {
                first: better(before.first, known.first),
                near: better(before.near, known.near),
            };
        }
        self.changed |= before != known;
        self.values[value.index()] = known;
    }

    /// `known` where `value` can be read as it, and itself where not.
    fn within_reach(&self, value: ValueId, known: Known) -> Known {
        let class = self.source.class(value);
        let copied = match known {
            Known::Open => true,
            Known::Constant(_) => !class.is_object(),
            Known::Value(same) => {
                self.written[same.index()] < self.written[value.index()]
                    && self.source.class(same).whole_width() == class.whole_width()
            }
            Known::Varies => false,
        };
        if copied { known } else { Known::Value(value) }
    }

    /// Note that each of `by` reaches the value in its place in `values`.
    fn reach_all(&mut self, values: &[ValueId], by: &[ValueId]) {
        for (&value, &by) in values.iter().zip(by) {
            let reaching = &mut self.reaching[value.index()];
            *reaching = reaching.meet(self.values[by.index()]);
        }
    }

    /// Note that `function` is called with `args`, and what it answers then.
    fn call(&mut self, function: FunctionId, args: &[ValueId]) -> Vec<Copied> {
        let params =
            (self.source.function(function).body()).map_or(&[][..], |body| self.params(body));
        for (&param, &arg) in params.iter().zip(args) {
            let reaching = &mut self.reaching[param.index()];
            *reaching = reaching.meet(self.values[arg.index()].map(Known::anywhere));
        }
        let passed = |known: &Known| match *known {
            Known::Value(param) => {
                let at = params.iter().position(|&each| each == param);
                self.values[args[at.expect("an answer of its parameters")].index()]
            }
            known => Copied::alike(known),
        };
        self.answers[function.index()].iter().map(passed).collect()
    }

    fn params(&self, region: RegionId) -> &'a [ValueId] {
        self.source.values(self.source.region(region).params)
    }

    fn region(&mut self, region: RegionId, leaving: Leaving<'a>, answers: &mut [Known]) {
        let source = self.source;
        for (op, results) in source.walk(region) {
            self.now += 1;
            for &result in results {
                self.home(result, Some(region));
            }
            self.op(op, results, leaving, answers);
        }
        let Some(Terminator { exit, values }) = source.region(region).terminator else {
            return;
        };
        let values = source.values(values);
        let known = match exit {
            Exit::Yield => return self.reach_all(leaving.yielded, values),
            // What starts the next round is asked for where it starts.
            Exit::Continue => return,
            Exit::Break => return self.reach_all(leaving.broken, values),
            Exit::Return => (values.iter())
                .map(|value| self.values[value.index()])
                .collect(),
            Exit::TailCall(called) => self.call(called, values),
        };
        for (answer, known) in answers.iter_mut().zip(known) {
            *answer = answer.meet(known.first);
        }
    }

    fn op(&mut self, op: &Op, results: &'a [ValueId], leaving: Leaving<'a>, answers: &mut [Known]) {
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                let yielded = results;
                for arm in [then_region, else_region] {
                    self.region(arm, Leaving { yielded, ..leaving }, answers);
                }
                self.settle_reached(results);
            }
            Op::Loop { initial, body } => {
                let params = self.params(body);
                let initial = self.source.values(initial);
                for (at, &param) in params.iter().enumerate() {
                    self.now += 1;
                    self.home(param, Some(body));
                    let mut known =
                        (self.values[initial[at].index()]).meet(self.handed_round(body, param, at));
                    if known.first == Known::Varies
                        && let Some(first) = self.stepped_alike(body, initial, at)
                    {
                        known = Copied::alike(Known::Value(first));
                    }
                    self.settle_carried(param, known);
                }
                let within = Leaving {
                    yielded: &[],
                    broken: results,
                };
                self.region(body, within, answers);
                for &result in results {
                    let known = self.reaching(result);
                    self.settle_carried(result, known);
                }
            }
            Op::Call { function, args, .. } => {
                let answered = self.call(function, self.source.values(args));
                for (&result, known) in results.iter().zip(answered) {
                    self.settle(result, known);
                }
            }
            _ if self.list(op, results) => {}
            Op::Constant { value } if !self.source.class(results[0]).is_object() => {
                self.homes[results[0].index()] = None;
                self.settle(results[0], Copied::alike(Known::Constant(value)));
            }
            _ => {
                for &result in results {
                    self.settle(result, Copied::alike(Known::Varies));
                }
            }
        }
    }

    /// Settle `value`, which a loop carries. A number may be read from before
    /// it, whatever branches hand it on within.
    fn settle_carried(&mut self, value: ValueId, known: Copied) {
        let carries_claims = self.apart[value.index()];
        let near = if carries_claims {
            known.near
        } else {
            known.first
        };
        self.settle(value, Copied { near, ..known });
    }

    fn settle_reached(&mut self, values: &[ValueId]) {
        for &value in values {
            let known = self.reaching(value);
            self.settle(value, known);
        }
    }

    /// What each round of the loop of `body` hands the next as its parameter
    /// `param`, at `at`.
    fn handed_round(&self, body: RegionId, param: ValueId, at: usize) -> Copied {
        let handed = |next: &Vec<ValueId>| {
            self.values[next[at].index()].map(|known| match known {
                // Handing a value itself changes nothing of what it is.
                Known::Value(same) if self.holds && same == param => Known::Open,
                known => known,
            })
        };
        let rounds = self.rounds[&body].iter().map(handed);
        rounds.fold(Copied::alike(Known::Open), Copied::meet)
    }

    /// The parameter of the loop of `body` before that at `at` which starts
    /// as it does and to which every round adds the same: where a walk
    /// numbers items and counts them too, say.
    fn stepped_alike(&self, body: RegionId, initial: &[ValueId], at: usize) -> Option<ValueId> {
        let source = self.source;
        let params = self.params(body);
        let steps = |at: usize| {
            let step = |values: &Vec<ValueId>| {
                let [from, step] = self.sums[values[at].index()]?;
                let known = source
                    .constant_value(step)
                    .map_or(Known::Value(step), Known::Constant);
                (from == params[at]).then_some((
                    source.class(values[at]),
                    source.class(step),
                    known,
                ))
            };
            self.rounds[&body]
                .iter()
                .map(step)
                .collect::<Option<Vec<_>>>()
        };
        let start = |at: usize| self.values[initial[at].index()];
        let class = |at: usize| source.class(params[at]);
        let mut earlier = (0..at).filter(|&first| {
            self.values[params[first].index()].near == Known::Value(params[first])
                && (class(first), start(first)) == (class(at), start(at))
        });
        let own = steps(at)?;
        earlier
            .find(|&first| steps(first).as_ref() == Some(&own))
            .map(|first| params[first])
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
                self.settle(results[0], Copied::alike(self.field(buffer, shape, index)));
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
        self.settle(results[0], Copied::alike(Known::Varies));
        if let Some(&start) = results.get(1) {
            // One grown or changed in place starts where it did, and one
            // copied first starts at zero.
            let known = if keeps_start {
                self.values[operands[1].index()].meet(Copied::alike(Known::Constant(0)))
            } else {
                Copied::alike(Known::Varies)
            };
            self.settle(start, known);
        }
        true
    }

    /// What is written to the field `index` of `buffer`'s elements.
    fn field(&self, buffer: ValueId, shape: ShapeId, index: u32) -> Known {
        if !self.follows_fields {
            return Known::Varies;
        }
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
            self.write_field(buffer, at, self.values[field.index()].near);
        }
    }

    fn write_field(&mut self, buffer: ValueId, at: usize, known: Known) {
        for ty in self.held_as(buffer) {
            let field = self.fields.entry((ty, at)).or_insert(Known::Open);
            let now = field.meet(known.anywhere());
            self.changed |= now != *field;
            *field = now;
        }
    }
}

/// The operands of each value a sum makes.
fn sums(source: &Program) -> Vec<Option<[ValueId; 2]>> {
    let mut sums = vec![None; source.values_count()];
    for (op, results) in source.ops.iter().zip(&source.results) {
        if let Op::Binary {
            op: Binary::Add,
            left,
            right,
        } = *op
        {
            sums[source.values(*results)[0].index()] = Some([left, right]);
        }
    }
    sums
}
