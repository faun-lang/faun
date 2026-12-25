//! Totals of a list of bytes: sums, sums of the sums so far, the least and
//! the most, and bits joined.
//!
//! None depends on the order its terms are taken in, once a sum of sums is
//! written as what each term is worth:
//!
//! ```text
//! for i { a += x[i]; b += a }
//!   =>  b += n * a + n * x[0] + (n - 1) * x[1] + ... + x[n - 1]
//!       a += x[0] + ... + x[n - 1]
//! ```
//!
//! A run of batches takes totals of its own from nothing, in lanes, and
//! leaves them in the frame. The loop's state then takes each. A run is
//! short enough that no lane of 32 bits carries out.

use rustc_hash::FxHashSet;

use super::bytes::{LANE, held, tested};
use super::clamps::kind;
use super::{
    Batch, Beside, Binary, Builder, Chunk, Class, Definitions, Goal, HashMap, Held, Kept, Kind,
    Lane, Map, Offset, Op, Program, Rebuild, RegionId, Relation, Rounds, Run, Span, Taken, Total,
    ValueId, W, Walk, Width, any, word_limit,
};
use crate::ir::Alignment;

/// Totals are taken modulo 2^64.
const U64: Class = Class::fixed(64);

/// The lanes of a batch.
const BATCH: u64 = Batch::Sixteen.bytes();

/// The most batches a run takes. Each adds two lanes to one of 32 bits.
const LONGEST: u64 = 1 << 15;

/// How a round hands on a parameter beside its index.
enum Carried {
    Steady,
    Sum(Parts),
    /// The parameter and a term, one of them chosen or their bits joined.
    Joined(Taken, ValueId),
}

/// What a round adds to a sum.
#[derive(Default)]
struct Parts {
    terms: Vec<ValueId>,
    /// Other parameters, as the round finds them.
    before: Vec<usize>,
    /// Other parameters, as the round leaves them.
    after: Vec<usize>,
    /// The least limit the sum is wrapped to on the way.
    wrapped: Option<u64>,
    /// How often the parameter itself is added.
    own: usize,
}

pub(super) struct Totals {
    map: Map,
    state: Vec<(ValueId, Carried)>,
    /// What a run takes, and of which terms.
    taken: Vec<(Taken, ValueId, u64)>,
    /// What works out the terms.
    terms: Vec<(Op, ValueId)>,
    kept: Vec<(ValueId, Kept)>,
    /// The rounds in the longest run.
    run: u64,
}

impl Totals {
    pub(super) fn read(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let (&index, params) = p.values(p.region(body).params).split_first()?;
        let rounds = Rounds::read(p, defs, body)?;
        let mut round = Round::new(p, defs, &rounds, params);
        let state = (0..params.len())
            .map(|at| round.carried(at))
            .collect::<Option<Vec<_>>>()?;
        if !round.composes(&state) {
            return None;
        }
        let ops = round.terms(&rounds)?;
        let walk = walk(index, rounds.ends, &ops)?;
        let outs: Vec<_> = ops.iter().map(|&(_, out)| [out]).collect();
        let written = ops.iter().zip(&outs).map(|((op, _), out)| (op, &out[..]));
        let (mut map, mut kinds) =
            Map::lanes_of(p, Batch::Sixteen, walk, written, Beside::default())?;
        map.check_strides(p, &kinds)?;
        let kept = round.kept;
        for (out, choice) in kept {
            let (kept, most) = choice.read(p, &kinds)?;
            map.lanes.push((Lane::Kept(kept), out));
            kinds.insert(out, Kind::Bytes(Held::up_to(most)));
        }
        let taken = taken(p, &mut map, &mut kinds, &state)?;
        if taken.is_empty() {
            return None;
        }
        let kept = (map.lanes.iter())
            .filter_map(|&(lane, out)| match lane {
                Lane::Kept(kept) => Some((out, kept)),
                _ => None,
            })
            .collect();
        Some(Self {
            run: longest(&taken)? * BATCH,
            map,
            state,
            taken,
            terms: ops,
            kept,
        })
    }

    /// Runs over all but the last rounds, and the state the scalar loop goes
    /// on from.
    pub(super) fn emit(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        initial: &[ValueId],
        chunks: &mut Vec<Chunk>,
    ) -> Vec<ValueId> {
        let index = r.source().class(self.map.walk.index);
        let start = b.convert(index, initial[0]);
        r.stands_for(self.map.walk.index, start);
        let mut classes = vec![W];
        let mut state = vec![b.constant(W, 0)];
        for (&(param, _), &first) in self.state.iter().zip(&initial[1..]) {
            let class = r.source().class(param);
            let first = b.convert(class, first);
            classes.push(class);
            state.push(first);
            r.stands_for(param, first);
        }
        let Span {
            mut refused,
            last,
            len,
        } = self.map.span(r, b, start, BATCH);
        self.map.reach(r, b, &mut refused, last);
        let refused = any(b, refused);
        let mut tail = b.if_(
            refused,
            &classes,
            |b| b.yield_(&state),
            |b| {
                let state = self.runs(r, b, &state, &classes, [start, len], chunks);
                b.yield_(&state);
            },
        );
        let done = b.convert(index, tail[0]);
        tail[0] = b.binary_at(index, Binary::Add, start, done);
        tail
    }

    fn runs(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        state: &[ValueId],
        classes: &[Class],
        [start, len]: [ValueId; 2],
        chunks: &mut Vec<Chunk>,
    ) -> Vec<ValueId> {
        let bytes = u32::try_from(self.taken.len() * 8).expect("a few totals");
        let into = b.frame(bytes, Alignment::new(8).expect("a power of two"));
        let weights = (self.taken.iter())
            .any(|(taken, ..)| *taken == Taken::Prefixes)
            .then(|| weights(b));
        let described = self.map.steps(r, None, &self.wanted());
        b.loop_(state, classes, |b, args| {
            let from = args[0];
            let longest = b.constant(W, self.run);
            let left = b.binary(Binary::Sub, len, from);
            let short = b.compare(Relation::Less, left, longest);
            let short = b.convert(Class::fixed(1), short);
            let count = b.select(short, left, longest);
            let end = b.binary(Binary::Add, from, count);
            // A region of its own, which a target may replace.
            b.loop_(&[from], &[], |b, args| {
                chunks.push(self.describe(&described, args[0], end, into, weights));
                let totals = self.scalar(r, b, start, [args[0], end]);
                for (at, total) in (0..).zip(totals) {
                    b.store(Width::Word, into, Offset::Words(at), total);
                }
                b.break_(&[]);
            });
            let mut next = vec![end];
            next.extend(self.after(b, into, count, &args[1..]));
            let done = b.compare(Relation::Equal, end, len);
            b.if_(done, &[], |b| b.break_(&next), |b| b.continue_(&next));
        })
    }

    fn wanted(&self) -> Vec<ValueId> {
        self.taken.iter().map(|&(_, term, _)| term).collect()
    }

    fn describe(
        &self,
        (steps, terms): &(Vec<super::Step>, Vec<usize>),
        index: ValueId,
        end: ValueId,
        into: ValueId,
        weights: Option<ValueId>,
    ) -> Chunk {
        let totals = self.taken.iter().zip(terms);
        Chunk {
            paired: false,
            format: None,
            batch: Batch::Sixteen,
            index,
            offset: self.map.walk.offset,
            steps: steps.clone(),
            goal: Goal::Totals(Run {
                end,
                into,
                totals: totals
                    .map(|(&(taken, _, most), &step)| Total { taken, step, most })
                    .collect(),
                weights,
            }),
        }
    }

    /// The totals of a run, a round at a time.
    fn scalar(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        start: ValueId,
        [from, end]: [ValueId; 2],
    ) -> Vec<ValueId> {
        let none = |b: &mut Builder, taken| match taken {
            Taken::Least | Taken::And => b.constant(U64, LANE),
            _ => b.constant(U64, 0),
        };
        let mut initial = vec![from];
        initial.extend(self.taken.iter().map(|&(taken, ..)| none(b, taken)));
        let classes = vec![U64; self.taken.len()];
        b.loop_(&initial, &classes, |b, args| {
            let index = r.source().class(self.map.walk.index);
            let at = b.convert(index, args[0]);
            let at = b.binary_at(index, Binary::Add, start, at);
            r.stands_for(self.map.walk.index, at);
            for &(op, out) in &self.terms {
                r.plain(b, op, &[out]);
            }
            for &(out, kept) in &self.kept {
                let term = chosen(r, b, kept);
                r.stands_for(out, term);
            }
            let totals = self.taking(r, b, &args[1..]);
            let one = b.constant(W, 1);
            let next = b.binary(Binary::Add, args[0], one);
            let done = b.compare(Relation::Equal, next, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&totals),
                |b| {
                    let mut again = vec![next];
                    again.extend(&totals);
                    b.continue_(&again);
                },
            );
        })
    }

    /// The `totals` with a round's terms.
    fn taking(&self, r: &Rebuild<'_>, b: &mut Builder, totals: &[ValueId]) -> Vec<ValueId> {
        let mut taken: Vec<ValueId> = vec![];
        for (&(kind, term, _), &total) in self.taken.iter().zip(totals) {
            let term = match kind {
                Taken::Prefixes => taken[self.sum_of(term)],
                _ => b.convert(U64, r.value(term)),
            };
            taken.push(join(b, kind, total, term));
        }
        taken
    }

    fn sum_of(&self, term: ValueId) -> usize {
        self.place(Taken::Sum, term)
    }

    fn place(&self, taken: Taken, term: ValueId) -> usize {
        (self.taken.iter())
            .position(|&(other, of, _)| (other, of) == (taken, term))
            .expect("a total of the run")
    }

    /// The state after a run of `count` rounds whose totals are at `into`,
    /// from what it was `before` them.
    fn after(
        &self,
        b: &mut Builder,
        into: ValueId,
        count: ValueId,
        before: &[ValueId],
    ) -> Vec<ValueId> {
        let count = b.convert(U64, count);
        let totals: Vec<_> = (0..)
            .zip(&self.taken)
            .map(|(at, &(taken, ..))| {
                let (width, class) = match taken {
                    Taken::Sum | Taken::Prefixes => (Width::Word, U64),
                    _ => (Width::Bits16, Class::fixed(16)),
                };
                let total = b.load_as(width, into, Offset::Words(at), class);
                b.convert(U64, total)
            })
            .collect();
        let total = |taken, term| totals[self.place(taken, term)];
        let mut state = vec![];
        for ((_, carried), &now) in self.state.iter().zip(before) {
            let class = b.class(now);
            let after = match carried {
                Carried::Steady => {
                    state.push(now);
                    continue;
                }
                Carried::Joined(taken, term) => {
                    let now = b.convert(U64, now);
                    join(b, *taken, now, total(*taken, *term))
                }
                Carried::Sum(parts) => self.summed(b, parts, now, before, count, &totals),
            };
            state.push(b.convert(class, after));
        }
        state
    }

    /// What a sum is after a run, from what it was, `now`.
    fn summed(
        &self,
        b: &mut Builder,
        parts: &Parts,
        now: ValueId,
        before: &[ValueId],
        count: ValueId,
        totals: &[ValueId],
    ) -> ValueId {
        let total = |taken, term| totals[self.place(taken, term)];
        let mut sum = b.convert(U64, now);
        for &term in &parts.terms {
            sum = b.binary_at(U64, Binary::Add, sum, total(Taken::Sum, term));
        }
        for (&other, inclusive) in (parts.before.iter().map(|other| (other, false)))
            .chain(parts.after.iter().map(|other| (other, true)))
        {
            let first = b.convert(U64, before[other]);
            let first = b.binary_at(U64, Binary::Mul, first, count);
            sum = b.binary_at(U64, Binary::Add, sum, first);
            for &term in self.added(other) {
                let prefixes = total(Taken::Prefixes, term);
                sum = b.binary_at(U64, Binary::Add, sum, prefixes);
                if !inclusive {
                    let own = total(Taken::Sum, term);
                    sum = b.binary_at(U64, Binary::Sub, sum, own);
                }
            }
        }
        sum
    }

    fn added(&self, at: usize) -> &[ValueId] {
        added(&self.state, at)
    }
}

fn added(state: &[(ValueId, Carried)], at: usize) -> &[ValueId] {
    match &state[at].1 {
        Carried::Sum(parts) => &parts.terms,
        _ => &[],
    }
}

/// The bytes a loop reads as its index goes up to `ends`.
pub(super) fn walk(index: ValueId, ends: Vec<ValueId>, ops: &[(Op, ValueId)]) -> Option<Walk> {
    let offset = ops.iter().find_map(|(op, _)| match *op {
        Op::Load { offset, .. } => Some(offset),
        _ => None,
    })?;
    Some(Walk {
        index,
        ends,
        dest: None,
        stored: index,
        offset,
        format: None,
    })
}

/// The totals `state` needs, each with the most a term of it may be. A test
/// that is a term becomes a lane of ones and zeros.
fn taken(
    p: &Program,
    map: &mut Map,
    kinds: &mut HashMap<ValueId, Kind>,
    state: &[(ValueId, Carried)],
) -> Option<Vec<(Taken, ValueId, u64)>> {
    let mut taken = vec![];
    for (total, term) in wanted(state) {
        if let Some(&Kind::Test(relation, left, right)) = kinds.get(&term) {
            tested(p, [left, right], |v| kind(kinds, v))?;
            let kept = Kept {
                relation,
                left,
                right,
                term: None,
                when: true,
            };
            map.lanes.push((Lane::Kept(kept), term));
            kinds.insert(term, Kind::Bytes(Held::up_to(1)));
        }
        let Some(Kind::Bytes(held)) = kinds.get(&term) else {
            return None;
        };
        if !taken.contains(&(total, term, held.most)) {
            taken.push((total, term, held.most));
        }
    }
    Some(taken)
}

/// The totals that `state` needs, a sum before what adds it up.
fn wanted(state: &[(ValueId, Carried)]) -> Vec<(Taken, ValueId)> {
    let mut wanted = vec![];
    for (_, carried) in state {
        match carried {
            Carried::Steady => {}
            Carried::Joined(taken, term) => wanted.push((*taken, *term)),
            Carried::Sum(parts) => {
                wanted.extend(parts.terms.iter().map(|&term| (Taken::Sum, term)));
                for &other in parts.before.iter().chain(&parts.after) {
                    for &term in added(state, other) {
                        wanted.extend([(Taken::Sum, term), (Taken::Prefixes, term)]);
                    }
                }
            }
        }
    }
    wanted
}

/// How many batches may add up before a lane of 32 bits carries out.
fn longest(taken: &[(Taken, ValueId, u64)]) -> Option<u64> {
    let mut batches = LONGEST;
    for &(kind, _, most) in taken {
        if kind == Taken::Prefixes {
            if most > LANE / 2 {
                return None;
            }
            // Twice the most is added each batch, and then added up.
            while most * batches * batches > u64::from(u32::MAX) {
                batches /= 2;
            }
        }
    }
    Some(batches)
}

/// The address of a number for each lane of a batch, counting down to one.
fn weights(b: &mut Builder) -> ValueId {
    let numbers: Vec<u8> = (1..=16_u16).rev().flat_map(u16::to_le_bytes).collect();
    let numbers = b.data(&numbers);
    b.address_of(numbers)
}

fn join(b: &mut Builder, taken: Taken, total: ValueId, term: ValueId) -> ValueId {
    let (left, right) = match taken {
        Taken::Sum | Taken::Prefixes => return b.binary_at(U64, Binary::Add, total, term),
        Taken::And => return b.binary_at(U64, Binary::And, total, term),
        Taken::Or => return b.binary_at(U64, Binary::Or, total, term),
        Taken::Xor => return b.binary_at(U64, Binary::Xor, total, term),
        Taken::Least => (term, total),
        Taken::Most => (total, term),
    };
    let term_is_it = b.compare(Relation::Less, left, right);
    let term_is_it = b.convert(Class::fixed(1), term_is_it);
    b.select_at(U64, term_is_it, term, total)
}

fn chosen(r: &Rebuild<'_>, b: &mut Builder, kept: Kept) -> ValueId {
    let test = b.compare(kept.relation, r.value(kept.left), r.value(kept.right));
    let test = b.convert(Class::fixed(1), test);
    let term = match kept.term {
        Some(term) => b.convert(U64, r.value(term)),
        None => b.constant(U64, 1),
    };
    let zero = b.constant(U64, 0);
    let [then, otherwise] = if kept.when {
        [term, zero]
    } else {
        [zero, term]
    };
    b.select_at(U64, test, then, otherwise)
}

/// A term added only where `condition` answers `when`.
struct Choice {
    condition: ValueId,
    term: ValueId,
    when: bool,
}

impl Choice {
    /// What its lanes keep, and the most of one.
    fn read(&self, p: &Program, kinds: &HashMap<ValueId, Kind>) -> Option<(Kept, u64)> {
        let Kind::Test(relation, left, right) = kind(kinds, self.condition) else {
            return None;
        };
        tested(p, [left, right], |v| kind(kinds, v))?;
        let kept = Kept {
            relation,
            left,
            right,
            term: Some(self.term),
            when: self.when,
        };
        let held = held(p, self.term, kind(kinds, self.term))?;
        Some((kept, held.most))
    }
}

/// A round's state and what it becomes.
struct Round<'a> {
    p: &'a Program,
    defs: &'a Definitions<'a>,
    params: &'a [ValueId],
    updates: &'a [ValueId],
    /// What the round works out from the state.
    dependent: FxHashSet<ValueId>,
    /// Those of them that a total accounts for.
    read: FxHashSet<ValueId>,
    kept: Vec<(ValueId, Choice)>,
}

impl<'a> Round<'a> {
    fn new(
        p: &'a Program,
        defs: &'a Definitions<'a>,
        rounds: &Rounds<'a>,
        params: &'a [ValueId],
    ) -> Self {
        let updates = rounds.state;
        let changes = params.iter().zip(updates);
        let mut dependent: FxHashSet<_> = changes
            .filter(|(param, update)| param != update)
            .map(|(&param, _)| param)
            .collect();
        for (op, outs) in &rounds.ops {
            if p.operands(op).any(|read| dependent.contains(&read)) {
                dependent.extend(*outs);
            }
        }
        Self {
            p,
            defs,
            params,
            updates,
            dependent,
            read: FxHashSet::default(),
            kept: vec![],
        }
    }

    fn carried(&mut self, at: usize) -> Option<(ValueId, Carried)> {
        let (param, update) = (self.params[at], self.updates[at]);
        if !self.p.class(param).fits(W, self.p.word()) {
            return None;
        }
        let carried = if param == update {
            Carried::Steady
        } else if let Some((taken, term)) = self.joined(param, update) {
            Carried::Joined(taken, term)
        } else {
            let mut parts = Parts::default();
            self.sum(at, update, &mut parts)?;
            if parts.own != 1 {
                return None;
            }
            Carried::Sum(parts)
        };
        Some((param, carried))
    }

    /// `value` without conversions that leave it as it is.
    fn plain(&mut self, mut value: ValueId) -> ValueId {
        while let Some(Op::Convert { value: from }) = self.defs.op(value)
            && self.dependent.contains(&value)
            && word_limit(self.p.class(value)) >= word_limit(self.p.class(from))
        {
            self.read.insert(value);
            value = from;
        }
        value
    }

    fn joined(&mut self, param: ValueId, update: ValueId) -> Option<(Taken, ValueId)> {
        let update = self.plain(update);
        let other = |left, right| {
            let term = if left == param { right } else { left };
            ((left == param || right == param) && !self.dependent.contains(&term)).then_some(term)
        };
        let (taken, term) = match self.defs.op(update)? {
            Op::Binary { op, left, right } => {
                let taken = match op {
                    Binary::And => Taken::And,
                    Binary::Or => Taken::Or,
                    Binary::Xor => Taken::Xor,
                    _ => return None,
                };
                (taken, other(left, right)?)
            }
            Op::Select {
                condition,
                then,
                otherwise,
            } => {
                let term = other(then, otherwise)?;
                let [left, right] = self.less(condition)?;
                let taken = if [then, otherwise] == [left, right] {
                    Taken::Least
                } else if [then, otherwise] == [right, left] {
                    Taken::Most
                } else {
                    return None;
                };
                (taken, term)
            }
            _ => return None,
        };
        self.read.insert(update);
        Some((taken, term))
    }

    /// The operands of the comparison that answers `test`.
    fn less(&mut self, mut test: ValueId) -> Option<[ValueId; 2]> {
        loop {
            self.read.insert(test);
            match self.defs.op(test)? {
                Op::Convert { value } => test = value,
                Op::Compare {
                    relation: Relation::Less,
                    left,
                    right,
                } => return Some([left, right]),
                _ => return None,
            }
        }
    }

    /// Whether `value` is a parameter other than the one `at`, as the round
    /// finds or leaves it.
    fn other(&self, at: usize, value: ValueId, parts: &mut Parts) -> bool {
        let place = |values: &[ValueId]| values.iter().position(|&other| other == value);
        if let Some(other) = place(self.params) {
            parts.before.push(other);
        } else if let Some(other) = place(self.updates).filter(|&other| other != at) {
            parts.after.push(other);
        } else {
            return false;
        }
        true
    }

    /// Adds what `value` is a sum of to the `parts` of the parameter `at`.
    fn sum(&mut self, at: usize, value: ValueId, parts: &mut Parts) -> Option<()> {
        if value == self.params[at] {
            parts.own += 1;
            return Some(());
        }
        if self.other(at, value, parts) {
            return Some(());
        }
        if !self.dependent.contains(&value) {
            parts.terms.push(value);
            return Some(());
        }
        self.read.insert(value);
        match self.defs.op(value)? {
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } => {
                self.sum(at, left, parts)?;
                self.sum(at, right, parts)
            }
            Op::Convert { value: from } => {
                let limit = word_limit(self.p.class(value));
                if limit < word_limit(self.p.class(from)) {
                    parts.wrapped = Some(parts.wrapped.map_or(limit, |least| least.min(limit)));
                }
                self.sum(at, from, parts)
            }
            Op::Select {
                condition,
                then,
                otherwise,
            } => self.kept(at, value, condition, [then, otherwise], parts),
            _ => None,
        }
    }

    /// `out` is the parameter, and in one arm a term more.
    fn kept(
        &mut self,
        at: usize,
        out: ValueId,
        condition: ValueId,
        arms: [ValueId; 2],
        parts: &mut Parts,
    ) -> Option<()> {
        let when = arms[1] == self.params[at];
        let more = if when { arms[0] } else { arms[1] };
        if self.dependent.contains(&condition) || !arms.contains(&self.params[at]) {
            return None;
        }
        let mut arm = Parts::default();
        self.sum(at, more, &mut arm)?;
        let [term] = arm.terms[..] else {
            return None;
        };
        if arm.own != 1 || !arm.before.is_empty() || !arm.after.is_empty() || arm.wrapped.is_some()
        {
            return None;
        }
        parts.own += 1;
        parts.terms.push(out);
        let choice = Choice {
            condition,
            term,
            when,
        };
        self.kept.push((out, choice));
        Some(())
    }

    /// Whether each sum is what its terms add up to, however often it wraps
    /// on the way, and adds up no sums of sums.
    fn composes(&self, state: &[(ValueId, Carried)]) -> bool {
        let limit = |at: usize| word_limit(self.p.class(state[at].0));
        state.iter().enumerate().all(|(at, (_, carried))| {
            let Carried::Sum(parts) = carried else {
                return true;
            };
            let others = parts.before.iter().chain(&parts.after);
            parts.wrapped.is_none_or(|least| least >= limit(at))
                && others.into_iter().all(|&other| match &state[other].1 {
                    Carried::Steady => true,
                    Carried::Joined(..) => false,
                    Carried::Sum(first) => {
                        first.before.is_empty()
                            && first.after.is_empty()
                            && (first.wrapped.is_none() || limit(other) >= limit(at))
                    }
                })
        })
    }

    /// What the round works out from anything but the state, if a total
    /// accounts for all the rest.
    fn terms(&self, rounds: &Rounds<'_>) -> Option<Vec<(Op, ValueId)>> {
        let mut terms = vec![];
        for &(&op, outs) in &rounds.ops {
            let &[out] = outs else {
                return None;
            };
            if !self.dependent.contains(&out) {
                if matches!(op, Op::If { .. }) {
                    return None;
                }
                terms.push((op, out));
            } else if !self.read.contains(&out) {
                return None;
            }
        }
        Some(terms)
    }
}
