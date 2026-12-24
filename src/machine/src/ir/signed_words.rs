//! Branches on the signs of integers, worked out in one signed word where
//! every number they read turns out small.
//!
//! An integer is a tag and a natural: the natural itself, or one less than
//! its distance from zero where the tag says it is negative. So a sum of two
//! asks the sign of each and, where they differ, which is greater, and what
//! rounds a float to an integer asks the float's sign. A processor cannot
//! foresee those of data. One word holds a small integer, being the
//! magnitude or the complement of it, and there every arm is one sum:
//!
//! ```text
//! (t, m) = if t1 = 0 then           ok = m1 and m2 are below 2^58
//!   if t2 = 0 then (0, m1 + m2)     (t, m) = if ok then
//!   else                              s = (m1 xor -t1) + (m2 xor -t2)
//!     d = (m2 + 1) monus m1    =>     t = s down 63
//!     if d = 0 then (0, m1 - m2 - 1)  (t, s xor -t)
//!     else (1, d - 1)               else
//! else ...                            the branch, as it was
//! ```
//!
//! Each arm is read as a sum of what stands outside the branch, as in
//! [`super::arm_sums`], over the integers: a natural does not wrap, and the
//! test before keeps every sum within a word. Any tag and natural name one
//! integer so, whatever they mean, and the word gives the same two back. An
//! arm the test rules out, as where a float is too great for a word, is not
//! read at all. Branches one after another that read each other's integers
//! share one test, and one integer passes between them as its word.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use barb::float::Format;

use super::arm_sums;
use super::definitions::Definitions;
use super::reuse::regions;
use super::rewrite::{self, Pass, Rebuild};
use super::sums::{self, Words};
use super::{
    Binary, Builder, Class, Direction, Effects, Exit, Op, Program, RegionId, Relation, ValueId,
};

/// The most instructions read of one branch.
const MOST_READ: usize = 200;

/// The most instructions between the branches of a run that go with them.
const MOST_BETWEEN: usize = 24;

/// How many bits the numbers have that the test before a run calls small.
const SMALL: u16 = 58;

const WORDS: Words = Words::of(64);

/// What a sum is of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Atom {
    /// A number, never negative.
    Number(ValueId),
    /// The integer a tag and the natural after it are.
    Integer { tag: ValueId, magnitude: ValueId },
    /// The integer part of a float.
    Whole { float: ValueId, format: Format },
}

type Sum = sums::Sum<Atom>;

/// What a natural that a branch writes is: with the tag before it the integer
/// `sum`, and without one the distance of `sum` from zero.
#[derive(Clone)]
struct Answer {
    tag: Option<ValueId>,
    natural: ValueId,
    sum: Sum,
}

/// `source` with each run of branches on signs given a way through in one
/// signed word, if it has any.
#[must_use]
pub(super) fn signed_words(source: &Program) -> Option<Program> {
    let mut finder = Finder::new(source);
    for body in source.bodies() {
        finder.region(body);
    }
    let Finder { held, runs, .. } = finder;
    (!runs.is_empty()).then(|| rewrite::rebuild(source, &mut Written { held, runs }))
}

/// One instruction of a run.
struct Member {
    op: Op,
    results: Vec<ValueId>,
    /// What each natural is, where it is a branch on signs.
    answers: Vec<Answer>,
}

/// Branches on signs that are done in words together, and what stands between
/// them.
#[derive(Default)]
struct Run {
    members: Vec<Member>,
    /// What must be small for the sums to hold.
    atoms: BTreeSet<Atom>,
    /// How many tests the signs of those leave open.
    tests: usize,
    /// What stands after the last branch and reads what the run writes.
    waiting: Vec<Member>,
    written: HashSet<ValueId>,
    /// The answers of every branch, by the natural.
    known: HashMap<ValueId, Answer>,
}

struct Finder<'a> {
    source: &'a Program,
    definitions: Definitions<'a>,
    /// The natural after each tag, and the tag before each natural.
    after: HashMap<ValueId, ValueId>,
    before: HashMap<ValueId, ValueId>,
    uses: Vec<usize>,
    /// The floats something takes the integer part of.
    truncated: HashMap<ValueId, Format>,
    /// The first result of each instruction a run takes with it.
    held: HashSet<ValueId>,
    /// Each run, by the first result of its last branch.
    runs: HashMap<ValueId, Run>,
}

impl<'a> Finder<'a> {
    fn new(source: &'a Program) -> Self {
        let mut finder = Self {
            source,
            definitions: source.definitions(),
            after: HashMap::default(),
            before: HashMap::default(),
            uses: source.use_counts(),
            truncated: HashMap::default(),
            held: HashSet::default(),
            runs: HashMap::default(),
        };
        let params = source.regions.iter().map(|region| region.params);
        for list in source.results.iter().copied().chain(params) {
            for pair in source.values(list).windows(2) {
                if [0, 1].map(|at| source.class(pair[at])) == [Class::fixed(1), Class::Natural] {
                    finder.after.insert(pair[0], pair[1]);
                    finder.before.insert(pair[1], pair[0]);
                }
            }
        }
        for op in &source.ops {
            if let Op::Truncate { value, format } = *op {
                let float = finder.bits(value).of;
                finder.truncated.insert(float, format);
            }
        }
        finder
    }

    fn region(&mut self, region: RegionId) {
        let mut run = Run::default();
        for (&op, results) in self.source.walk(region) {
            let reads = !run.written.is_empty()
                && self.within(&op).any(|value| run.written.contains(&value));
            if matches!(op, Op::If { .. })
                && let Some(answered) = self.answered(op, results, &run)
            {
                if !reads {
                    self.close(std::mem::take(&mut run));
                }
                self.join(&mut run, answered);
                continue;
            }
            let calculates = self.calculates(&op);
            if !(reads && calculates) {
                regions(&op).for_each(|region| self.region(region));
            }
            if reads {
                if calculates && run.waiting.len() < MOST_BETWEEN {
                    run.written.extend(results);
                    run.waiting.push(Member::new(op, results));
                } else {
                    self.close(std::mem::take(&mut run));
                }
            }
        }
        self.close(run);
    }

    /// Which bits of what `value` is.
    fn bits(&self, value: ValueId) -> Bits {
        let whole = Bits {
            of: value,
            low: 0,
            width: self.source.class(value).width().unwrap_or(0),
        };
        let (from, by) = match self.definitions.op(value) {
            Some(Op::Convert { value }) => (value, 0),
            Some(Op::Shift {
                direction: Direction::Down,
                value,
                by,
            }) => (value, by),
            _ => return whole,
        };
        if self.source.class(from).facts().is_none() {
            return whole;
        }
        let from = self.bits(from);
        Bits {
            of: from.of,
            low: from.low + by,
            width: whole.width.min(from.width.saturating_sub(by)),
        }
    }

    /// Every value `op` reads, and what is inside it.
    fn within(&self, op: &Op) -> impl Iterator<Item = ValueId> {
        let inside = regions(op).flat_map(|region| {
            let ops = self.source.every(region);
            let exits = self.source.exits_within(region);
            ops.flat_map(|op| self.source.operands(op))
                .chain(exits.flat_map(|exit| self.source.values(exit.values).iter().copied()))
        });
        self.source.operands(op).chain(inside)
    }

    /// Whether `op` only works something out, so that it may be done later
    /// or not at all.
    fn calculates(&self, op: &Op) -> bool {
        let each = |op: &Op| match *op {
            Op::NaturalConstant(_) | Op::Truncate { .. } => true,
            Op::Call { function, .. } => {
                self.source.function(function).contract.effects == Effects::Inert
            }
            _ => arm_sums::calculates(op),
        };
        each(op)
            && regions(op).all(|arm| {
                let mut exits = self.source.exits_within(arm);
                exits.all(|end| end.exit == Exit::Yield) && self.source.every(arm).all(each)
            })
    }

    /// The branch `op`, where every result is an integer or a distance, with
    /// what is asked and tested to know them.
    fn answered(&self, op: Op, results: &[ValueId], run: &Run) -> Option<Run> {
        if !self.calculates(&op) {
            return None;
        }
        let written = regions(&op).flat_map(|arm| self.source.walk_within(arm));
        let written = written.flat_map(|(_, results)| results);
        let mut reader = Reader {
            finder: self,
            known: &run.known,
            inside: run.written.iter().chain(written).copied().collect(),
            assumed: BTreeSet::new(),
            signs: Vec::new(),
            facts: Vec::new(),
            left: MOST_READ,
            tests: 0,
        };
        let mut member = Member::new(op, results);
        for (at, &natural) in results.iter().enumerate() {
            if self.after.contains_key(&natural) {
                continue;
            }
            if self.source.class(natural) != Class::Natural {
                return None;
            }
            let tag = self.before.get(&natural).copied();
            let want = tag.map_or(Want::Distance(at), |_| Want::Integer(at - 1));
            let sum = reader.branch(&op, want)?;
            member.answers.push(Answer { tag, natural, sum });
        }
        if member.answers.is_empty() {
            return None;
        }
        let sums = member.answers.iter().flat_map(|answer| &answer.sum.0);
        let mut atoms = reader.assumed;
        atoms.extend(sums.flat_map(|(product, _)| product));
        Some(Run {
            tests: reader.tests,
            atoms,
            members: vec![member],
            ..Run::default()
        })
    }

    /// Adds a branch to `run`, after the test that only it reads.
    fn join(&self, run: &mut Run, answered: Run) {
        run.tests += answered.tests;
        run.atoms.extend(answered.atoms);
        run.members.append(&mut run.waiting);
        for member in answered.members {
            if let Op::If { condition, .. } = member.op
                && let Some(op @ Op::Compare { .. }) = self.definitions.op(condition)
                && self.uses[condition.index()] == 1
                && !run.written.contains(&condition)
            {
                run.members.push(Member::new(op, &[condition]));
            }
            run.written.extend(&member.results);
            let answers = member.answers.iter().cloned();
            run.known
                .extend(answers.map(|answer| (answer.natural, answer)));
            run.members.push(member);
        }
    }

    fn close(&mut self, mut run: Run) {
        // Negating a number is as quick with branches.
        let rounds = |atom: &Atom| matches!(atom, Atom::Whole { .. });
        if run.tests < if run.atoms.iter().any(rounds) { 2 } else { 3 } {
            return;
        }
        run.atoms.retain(|&atom| self.most(atom) >> SMALL != 0);
        let mut firsts = run.members.iter().map(|member| member.results[0]);
        if let Some(last) = firsts.next_back() {
            self.held.extend(firsts);
            self.runs.insert(last, run);
        }
    }

    /// The furthest `atom` can be from zero, where its class says.
    fn most(&self, atom: Atom) -> u64 {
        let facts = match atom {
            Atom::Number(value) => self.source.class(value).facts(),
            _ => None,
        };
        facts.and_then(|facts| facts.high).unwrap_or(u64::MAX)
    }

    /// `sum`, where it is far within a signed word if what it is of is small:
    /// so is what the sums of a few like it are.
    fn kept(&self, sum: Sum) -> Option<Sum> {
        let term = |(product, times): &(Vec<Atom>, u64)| {
            let most = |&atom| u128::from(self.most(atom).clamp(1, 1 << SMALL));
            u128::from(times.cast_signed().unsigned_abs())
                * product.iter().map(most).product::<u128>()
        };
        (sum.0.iter().map(term).sum::<u128>() < 1 << 60).then_some(sum)
    }
}

impl Member {
    fn new(op: Op, results: &[ValueId]) -> Self {
        Self {
            op,
            results: results.to_vec(),
            answers: Vec::new(),
        }
    }
}

/// Which results of a branch are read, and as what.
#[derive(Clone, Copy)]
enum Want {
    /// A tag and the natural after it.
    Integer(usize),
    /// A natural that may be a sum or the negation of it.
    Distance(usize),
    Number(usize),
}

/// Some bits of a value, from the one `low` says.
#[derive(Clone, Copy)]
struct Bits {
    of: ValueId,
    low: u16,
    width: u16,
}

/// Which side of zero an integer is on. The sign of a float says less than a
/// tag: what is above -1 and below zero has the integer part zero.
#[derive(Clone, Copy)]
enum Side {
    Below,
    NotAbove,
    NotBelow,
}

/// What a test says where it goes one way.
#[derive(Clone, Default)]
struct Found {
    sign: Option<(Sum, Side)>,
    /// A difference that is not below zero.
    positive: Option<Sum>,
    zero: Option<Sum>,
}

enum Test {
    /// It goes this way wherever the numbers are small.
    Known(bool),
    /// What it says where it fails, and where it holds.
    Open([Found; 2]),
}

struct Reader<'a> {
    finder: &'a Finder<'a>,
    known: &'a HashMap<ValueId, Answer>,
    /// What the arms of the branch being read write, and the run before it.
    inside: HashSet<ValueId>,
    /// What was taken to be small to rule an arm out.
    assumed: BTreeSet<Atom>,
    /// What the branches around say.
    signs: Vec<(Sum, Side)>,
    facts: Vec<Sum>,
    /// The instructions still to be read.
    left: usize,
    tests: usize,
}

impl Reader<'_> {
    fn class(&self, value: ValueId) -> Class {
        self.finder.source.class(value)
    }

    fn op(&self, value: ValueId) -> Option<Op> {
        self.finder.definitions.op(value)
    }

    /// What both arms of `op` answer.
    fn branch(&mut self, op: &Op, want: Want) -> Option<Sum> {
        self.left = self.left.checked_sub(1)?;
        let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        else {
            return None;
        };
        let [fails, holds] = match self.tested(condition) {
            Test::Known(true) => return self.arm(then_region, Found::default(), want),
            Test::Known(false) => return self.arm(else_region, Found::default(), want),
            Test::Open(found) => found,
        };
        self.tests += 1;
        let zero = holds.zero.clone();
        let otherwise = self.arm(else_region, fails, want)?;
        let then = self.arm(then_region, holds, want)?;
        agree(&then, otherwise, zero.as_ref(), want)
    }

    fn arm(&mut self, region: RegionId, found: Found, want: Want) -> Option<Sum> {
        let yielded = self.finder.source.yielded(region)?;
        let (signs, facts) = (self.signs.len(), self.facts.len());
        self.signs.extend(found.sign);
        self.facts.extend(found.positive);
        let sum = match want {
            Want::Integer(at) => self.integer(yielded[at], yielded[at + 1]),
            Want::Distance(at) => self.apart(yielded[at]),
            Want::Number(at) => self.sum(yielded[at]),
        };
        self.signs.truncate(signs);
        self.facts.truncate(facts);
        self.finder.kept(sum?)
    }

    /// The integer `tag` and `magnitude` are.
    fn integer(&mut self, tag: ValueId, magnitude: ValueId) -> Option<Sum> {
        match self.finder.source.constant_value(tag) {
            Some(0) => self.sum(magnitude),
            Some(_) => complement(&self.sum(magnitude)?),
            None if self.finder.after.get(&tag) == Some(&magnitude) => self.pair(tag, magnitude),
            None => None,
        }
    }

    /// What the tag and the natural that one instruction or list of
    /// parameters writes are.
    fn pair(&mut self, tag: ValueId, magnitude: ValueId) -> Option<Sum> {
        if let Some(answer) = self.known.get(&magnitude) {
            return Some(answer.sum.clone());
        }
        if !self.inside.contains(&tag) {
            return Some(Sum::one(Atom::Integer { tag, magnitude }));
        }
        let (op, at) = self.finder.definitions.result(tag)?;
        self.branch(&op, Want::Integer(at))
    }

    /// A sum `value` is, or is the negation of.
    fn apart(&mut self, value: ValueId) -> Option<Sum> {
        if let Some(answer) = self.known.get(&value) {
            return match answer.tag {
                None => Some(answer.sum.clone()),
                Some(_) => self.sum(value),
            };
        }
        match self.finder.definitions.result(value) {
            Some((op @ Op::If { .. }, at)) if self.inside.contains(&value) => {
                self.branch(&op, Want::Distance(at))
            }
            Some((Op::Convert { value: from }, _)) if self.keeps(from, value) => self.apart(from),
            Some((Op::Truncate { value, format }, _)) => self.whole(value, format),
            _ => self.sum(value),
        }
    }

    /// The integer part of the float whose magnitude is `value`.
    fn whole(&self, value: ValueId, format: Format) -> Option<Sum> {
        let Bits { of, low, width } = self.finder.bits(value);
        let is_size = low == 0 && width == format.bits() - 1;
        let is_float = self.class(of).width() == Some(format.bits());
        (is_size && is_float && !self.inside.contains(&of))
            .then(|| Sum::one(Atom::Whole { float: of, format }))
    }

    fn side(&self, sum: &Sum) -> Option<Side> {
        let sign = self.signs.iter().find(|(of, _)| of == sum);
        sign.map(|&(_, side)| side)
    }

    /// The distance of `sum` from zero, where the branches around say which
    /// side it is on.
    fn distance(&self, sum: &Sum) -> Option<Sum> {
        Some(match self.side(sum)? {
            Side::NotBelow => sum.clone(),
            Side::Below | Side::NotAbove => negated(sum),
        })
    }

    /// `value` as a sum.
    fn sum(&mut self, value: ValueId) -> Option<Sum> {
        self.left = self.left.checked_sub(1)?;
        if let Some(number) = self.finder.definitions.number(value) {
            return self.finder.kept(WORDS.number(number));
        }
        if let Some(&tag) = self.finder.before.get(&value)
            && let Some(sum) = self.pair(tag, value)
        {
            // The natural after a tag, where the sign is known.
            match self.side(&sum) {
                Some(Side::NotBelow) => return Some(sum),
                Some(Side::Below) => return complement(&sum),
                _ => {}
            }
        }
        if let Some(answer) = self.known.get(&value) {
            let distance = answer.tag.is_none().then(|| self.distance(&answer.sum));
            return distance.flatten();
        }
        let class = self.class(value);
        if class != Class::Natural && class.facts().is_none() {
            return None;
        }
        let outside = !self.inside.contains(&value);
        let number = outside.then(|| Sum::one(Atom::Number(value)));
        match self.finder.definitions.result(value) {
            Some((Op::Convert { value: from }, _)) if self.keeps(from, value) => self.sum(from),
            Some((Op::Binary { op, left, right }, _)) if !class.wraps() => {
                self.binary(op, left, right).or(number)
            }
            Some((Op::Truncate { value, format }, _)) => {
                let whole = self.whole(value, format)?;
                self.distance(&whole)
            }
            Some((op @ Op::If { .. }, at)) if !outside => self.branch(&op, Want::Number(at)),
            _ => number,
        }
    }

    /// Whether converting `from` to `value` keeps the number it is.
    fn keeps(&self, from: ValueId, value: ValueId) -> bool {
        let class = self.class(value);
        class == Class::Natural
            || self.finder.source.fitted.contains(&value)
            || class.width().is_some_and(|bits| bits >= self.width(from))
    }

    /// How many bits hold `value`, at most.
    fn width(&self, value: ValueId) -> u16 {
        match self.op(value) {
            Some(
                Op::Convert { value: from }
                | Op::Binary {
                    op: Binary::Monus | Binary::Sub,
                    left: from,
                    ..
                },
            ) if self.class(value) == Class::Natural => self.width(from),
            _ => self.class(value).width().unwrap_or(u16::MAX),
        }
    }

    fn binary(&mut self, op: Binary, left: ValueId, right: ValueId) -> Option<Sum> {
        let (left, right) = (self.sum(left)?, self.sum(right)?);
        let sum = match op {
            Binary::Add => WORDS.plus(&left, &right, 1),
            Binary::Sub => WORDS.minus(&left, &right),
            Binary::Monus => WORDS
                .minus(&left, &right)
                .filter(|apart| self.is_positive(apart)),
            _ => None,
        };
        self.finder.kept(sum?)
    }

    /// Whether the branches around say that `apart` is not below zero.
    fn is_positive(&self, apart: &Sum) -> bool {
        let above = |sum: Sum| {
            sum.0.iter().all(|(product, times)| {
                let is_number = |atom| matches!(atom, &Atom::Number(_));
                times.cast_signed() >= 0 && product.iter().all(is_number)
            })
        };
        above(apart.clone())
            || (self.facts.iter()).any(|fact| WORDS.minus(apart, fact).is_some_and(above))
    }

    fn tested(&mut self, condition: ValueId) -> Test {
        let nothing = Test::Open(Default::default());
        let Some(Op::Compare {
            relation,
            left,
            right,
        }) = self.op(condition)
        else {
            return nothing;
        };
        let number = self.finder.definitions.number(right);
        if let Some(number) = number
            && let Some(test) = self.float_test(relation, left, number)
        {
            return test;
        }
        if relation != Relation::Equal {
            return nothing;
        }
        if let Some(number @ (0 | 1)) = number
            && let Some(&magnitude) = self.finder.after.get(&left)
            && let Some(sum) = self.pair(left, magnitude)
        {
            return sign_test(&sum, Side::Below, number);
        }
        let monus = self.monus(left).filter(|_| number == Some(0));
        let (more, less) = monus.unwrap_or((left, right));
        let sums = self.sum(more).zip(self.sum(less));
        let apart = sums.and_then(|(more, less)| WORDS.minus(&more, &less));
        let Some(apart) = apart else {
            return nothing;
        };
        let mut found: [Found; 2] = Default::default();
        if monus.is_some() {
            found[0].positive = WORDS.minus(&apart, &WORDS.number(1));
            found[1].positive = Some(negated(&apart));
        } else {
            found[1].zero = Some(apart);
        }
        Test::Open(found)
    }

    /// What `value` is the difference of, down to zero.
    fn monus(&self, value: ValueId) -> Option<(ValueId, ValueId)> {
        match self.op(value)? {
            Op::Convert { value: from } if self.keeps(from, value) => self.monus(from),
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } => Some((left, right)),
            _ => None,
        }
    }

    /// A test of some bits of a float: its sign, or bits that say how great
    /// it is, of which the test before the run knows enough.
    fn float_test(&mut self, relation: Relation, left: ValueId, number: u64) -> Option<Test> {
        let Bits { of, low, width } = self.finder.bits(left);
        let format = *self.finder.truncated.get(&of)?;
        if self.inside.contains(&of) || self.class(of).width() != Some(format.bits()) {
            return None;
        }
        let whole = Atom::Whole { float: of, format };
        let sign = format.bits() - 1;
        if relation == Relation::Equal && (low, width) == (sign, 1) && number <= 1 {
            return Some(sign_test(&Sum::one(whole), Side::NotAbove, number));
        }
        let most = (format.power_of_two(SMALL) - 1) >> low;
        if low + width > sign || most >> width != 0 || most >= number {
            return None;
        }
        let holds = match relation {
            Relation::Equal => false,
            Relation::Less => true,
            Relation::FloatNotAbove(_) => return None,
        };
        self.assumed.insert(whole);
        Some(Test::Known(holds))
    }
}

/// The one sum both arms are, where the difference that the test finds zero
/// in the first may be added to what that one answers.
fn agree(then: &Sum, otherwise: Sum, zero: Option<&Sum>, want: Want) -> Option<Sum> {
    let same = |then: &Sum| {
        WORDS.minus(&otherwise, then).is_some_and(|apart| {
            let gaps = zero
                .into_iter()
                .flat_map(|zero| [1, u64::MAX].map(|times| WORDS.plus(&apart, zero, times)));
            apart.0.is_empty() || gaps.flatten().any(|gap| gap.0.is_empty())
        })
    };
    let opposite = matches!(want, Want::Distance(_)) && same(&negated(then));
    (same(then) || opposite).then_some(otherwise)
}

/// A test of a bit that is one where `sum` is on the side `below` of zero.
fn sign_test(sum: &Sum, below: Side, number: u64) -> Test {
    let found = |side| Found {
        positive: match side {
            Side::NotBelow => Some(sum.clone()),
            Side::NotAbove => Some(negated(sum)),
            Side::Below => complement(sum),
        },
        sign: Some((sum.clone(), side)),
        zero: None,
    };
    Test::Open(match number {
        1 => [found(Side::NotBelow), found(below)],
        _ => [found(below), found(Side::NotBelow)],
    })
}

fn negated(sum: &Sum) -> Sum {
    let terms = sum.0.iter();
    let terms = terms.map(|(product, times)| (product.clone(), times.wrapping_neg()));
    sums::Sum(terms.collect())
}

/// One less than the negation.
fn complement(sum: &Sum) -> Option<Sum> {
    WORDS.minus(&negated(sum), &WORDS.number(1))
}

struct Written {
    held: HashSet<ValueId>,
    runs: HashMap<ValueId, Run>,
}

impl Pass for Written {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _: Op, results: &[ValueId]) -> bool {
        let Some(first) = results.first() else {
            return false;
        };
        if self.held.contains(first) {
            return true;
        }
        let Some(run) = self.runs.remove(first) else {
            return false;
        };
        let written = run.members.iter().flat_map(|member| &member.results);
        let written: Vec<_> = written.copied().collect();
        let leave = |b: &mut Builder| {
            let values: Vec<_> = written.iter().map(|&value| rebuild.value(value)).collect();
            b.yield_(&values);
        };
        let small = run.small(rebuild, b);
        let pass = std::cell::RefCell::new(self);
        let fresh = b.if_(
            small,
            &rebuild.classes(&written),
            |b| {
                run.in_words(rebuild, b, &mut pass.borrow_mut());
                leave(b);
            },
            |b| {
                for member in &run.members {
                    rebuild.copy(b, member.op, &member.results, &mut **pass.borrow_mut());
                }
                leave(b);
            },
        );
        rebuild.stand(&written, &fresh);
        true
    }
}

impl Run {
    /// Whether every number the run reads is small.
    fn small(&self, rebuild: &Rebuild<'_>, b: &mut Builder) -> ValueId {
        let mut small = None;
        for &atom in &self.atoms {
            let (value, limit) = match atom {
                Atom::Number(value)
                | Atom::Integer {
                    magnitude: value, ..
                } => (rebuild.value(value), 1 << SMALL),
                Atom::Whole { float, format } => (
                    b.convert(Class::fixed(format.bits() - 1), rebuild.value(float)),
                    format.power_of_two(SMALL),
                ),
            };
            let limit = b.constant(b.class(value), limit);
            let fits = b.compare(Relation::Less, value, limit);
            small = Some(small.map_or(fits, |rest| b.binary(Binary::And, fits, rest)));
        }
        small.unwrap_or_else(|| b.constant(Class::Word, 1))
    }

    fn in_words(&self, rebuild: &Rebuild<'_>, b: &mut Builder, pass: &mut Written) {
        let mut words = HashMap::default();
        for member in &self.members {
            if member.answers.is_empty() {
                rebuild.copy(b, member.op, &member.results, pass);
            }
            for &Answer {
                tag,
                natural,
                ref sum,
            } in &member.answers
            {
                let sum = WORDS.written(b, sum, |b, atom| {
                    *(words.entry(atom)).or_insert_with(|| word(rebuild, b, atom))
                });
                let sign = b.shift(Class::Word, Direction::Down, sum, 63);
                let mut size = flipped(b, sum, sign);
                match tag {
                    Some(tag) => rebuild.stands_for(tag, b.fit_word(Class::fixed(1), sign)),
                    None => size = b.binary(Binary::Add, size, sign),
                }
                let size = b.fit_word(Class::fixed(62), size);
                rebuild.stands_for(natural, b.convert(Class::Natural, size));
            }
        }
    }
}

/// `atom`, which is small, as a signed word.
fn word(rebuild: &Rebuild<'_>, b: &mut Builder, atom: Atom) -> ValueId {
    let number = |b: &mut Builder, value| {
        let number = b.fit_word(Class::fixed(SMALL), rebuild.value(value));
        b.convert(Class::Word, number)
    };
    match atom {
        Atom::Number(value) => number(b, value),
        Atom::Integer { tag, magnitude } => {
            let size = number(b, magnitude);
            let sign = b.convert(Class::Word, rebuild.value(tag));
            flipped(b, size, sign)
        }
        Atom::Whole { float, format } => b.truncate_at(Class::Word, format, rebuild.value(float)),
    }
}

/// `value`, or its complement where `sign` is one.
fn flipped(b: &mut Builder, value: ValueId, sign: ValueId) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let mask = b.binary(Binary::Sub, zero, sign);
    b.binary(Binary::Xor, value, mask)
}
