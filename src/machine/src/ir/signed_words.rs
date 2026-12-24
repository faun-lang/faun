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
//! (t, m) = if t1 = 0 then           ok = m1 and m2 are below 2^60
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

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use barb::float::Format;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::sums::Words;
use super::{
    Binary, Builder, Class, Direction, Effects, Exit, Op, Program, RegionId, Relation, ValueId,
};

/// The most instructions read of one branch.
const MOST_READ: usize = 200;

/// The most instructions between the branches of a run that go with them.
const MOST_BETWEEN: usize = 24;

/// How many bits of a number the test before a run leaves, and the least it
/// may be lowered to for sums that multiply.
const MOST_BITS: u16 = 60;
const LEAST_BITS: u16 = 32;

const WORDS: Words = Words::of(64);

/// What a sum is of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Atom {
    /// A number, never negative.
    Number(ValueId),
    /// The integer a tag and the natural after it are.
    Integer { tag: ValueId, magnitude: ValueId },
    /// The integer part of a float, and how many bits the float has.
    Whole { float: ValueId, bits: u16 },
}

type Sum = super::sums::Sum<Atom>;

/// What a branch answers, one entry for each integer or number.
#[derive(Clone)]
enum Answer {
    /// A tag and a natural.
    Integer(Sum),
    /// The distance of a sum from zero.
    Size(Sum),
}

/// What a branch answers, the floats it was read as if small, and how many
/// of its tests that leaves open.
struct Answers {
    each: Vec<Answer>,
    assumed: Vec<Atom>,
    tests: usize,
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
    /// What it answers, where it is a branch on signs.
    answers: Option<Vec<Answer>>,
}

struct Run {
    members: Vec<Member>,
    /// What anything outside the run reads of what it writes.
    outputs: Vec<ValueId>,
    /// What the test asks to be small, and to how many bits.
    atoms: Vec<Atom>,
    bits: u16,
}

struct Finder<'a> {
    source: &'a Program,
    definitions: Definitions<'a>,
    /// The natural after each tag, and the tag before each natural.
    after: HashMap<ValueId, ValueId>,
    before: HashMap<ValueId, ValueId>,
    uses: Vec<usize>,
    /// The floats something takes the integer part of.
    truncated: HashSet<ValueId>,
    /// The first result of each instruction a run takes with it.
    held: HashSet<ValueId>,
    /// Each run, by the first result of its last branch.
    runs: HashMap<ValueId, Run>,
}

impl<'a> Finder<'a> {
    fn new(source: &'a Program) -> Self {
        let mut after = HashMap::default();
        let mut before = HashMap::default();
        let lists = (source.results.iter().copied())
            .chain(source.regions.iter().map(|region| region.params));
        for list in lists {
            for pair in source.values(list).windows(2) {
                if source.class(pair[0]) == Class::fixed(1)
                    && source.class(pair[1]) == Class::Natural
                {
                    after.insert(pair[0], pair[1]);
                    before.insert(pair[1], pair[0]);
                }
            }
        }
        let mut finder = Self {
            source,
            definitions: source.definitions(),
            after,
            before,
            uses: source.use_counts(),
            truncated: HashSet::default(),
            held: HashSet::default(),
            runs: HashMap::default(),
        };
        finder.truncated = (source.ops.iter())
            .filter_map(|op| match *op {
                Op::Truncate { value, .. } => Some(finder.bits(value).of),
                _ => None,
            })
            .collect();
        finder
    }

    fn region(&mut self, region: RegionId) {
        let mut open = Open::default();
        for (&op, results) in self.source.walk(region) {
            let reads = !open.written.is_empty() && self.reads(&op, &open.written);
            if let Op::If {
                then_region,
                else_region,
                ..
            } = op
            {
                if let Some(answers) = self.answers(&op, results, &open) {
                    if !reads {
                        self.close(std::mem::take(&mut open));
                    }
                    open.branch(op, results, answers);
                    continue;
                }
                if !reads || !self.calculates(&op) {
                    self.region(then_region);
                    self.region(else_region);
                }
            }
            if let Op::Loop { body, .. } = op {
                self.region(body);
            }
            if reads && !(self.calculates(&op) && open.between(op, results)) {
                self.close(std::mem::take(&mut open));
            }
        }
        self.close(open);
    }

    /// Which bits of what `value` is.
    fn bits(&self, value: ValueId) -> Bits {
        let whole = Bits {
            of: value,
            low: 0,
            width: self.source.class(value).width().unwrap_or(0),
        };
        let part = match self.definitions.op(value) {
            Some(Op::Convert { value: from }) if self.source.class(from).facts().is_some() => {
                self.bits(from)
            }
            Some(Op::Shift {
                direction: Direction::Down,
                value: from,
                by,
            }) if self.source.class(from).facts().is_some() => {
                let from = self.bits(from);
                Bits {
                    low: from.low + by,
                    width: from.width.saturating_sub(by),
                    ..from
                }
            }
            _ => return whole,
        };
        Bits {
            width: part.width.min(whole.width),
            ..part
        }
    }

    /// Whether `op`, or anything inside it, reads one of `values`.
    fn reads(&self, op: &Op, values: &HashSet<ValueId>) -> bool {
        self.within(op).any(|value| values.contains(&value))
    }

    /// Every value `op` reads, and what is inside it.
    fn within(&self, op: &Op) -> impl Iterator<Item = ValueId> {
        let inside = arms(op).flat_map(|arm| {
            let ops = self.source.walk_within(arm);
            let exits = self.source.exits_within(arm);
            (ops.flat_map(|(op, _)| self.source.operands(op)))
                .chain(exits.flat_map(|exit| self.source.values(exit.values).iter().copied()))
        });
        self.source.operands(op).chain(inside)
    }

    /// Whether `op` only works something out, so that it may be done later
    /// or not at all.
    fn calculates(&self, op: &Op) -> bool {
        let each = |op: &Op| match *op {
            Op::Constant { .. }
            | Op::NaturalConstant(_)
            | Op::Convert { .. }
            | Op::Binary { .. }
            | Op::Shift { .. }
            | Op::Compare { .. }
            | Op::Select { .. }
            | Op::Truncate { .. }
            | Op::If { .. } => true,
            Op::Call { function, .. } => {
                self.source.function(function).contract.effects == Effects::Inert
            }
            _ => false,
        };
        each(op)
            && arms(op).all(|arm| {
                let mut exits = self.source.exits_within(arm);
                exits.all(|end| end.exit == Exit::Yield) && self.source.every(arm).all(each)
            })
    }

    /// What the branch `op` answers and how many of its tests the signs of
    /// what it reads leave open, where every result is an integer or a size.
    fn answers(&self, op: &Op, results: &[ValueId], open: &Open) -> Option<Answers> {
        let classes: Vec<_> = results.iter().map(|&at| self.source.class(at)).collect();
        if !classes.contains(&Class::Natural) || !self.calculates(op) {
            return None;
        }
        let written = (arms(op).flat_map(|arm| self.source.walk_within(arm)))
            .flat_map(|(_, results)| results);
        let mut reader = Reader {
            finder: self,
            known: &open.known,
            inside: open.written.iter().chain(written).copied().collect(),
            assumed: Vec::new(),
            signs: Vec::new(),
            facts: Vec::new(),
            left: MOST_READ,
            tests: 0,
        };
        let mut answers = Vec::new();
        let mut at = 0;
        while at < results.len() {
            let class = classes[at];
            if class == Class::fixed(1) && classes.get(at + 1) == Some(&Class::Natural) {
                answers.push(Answer::Integer(reader.branch(op, Want::Integer(at))?));
                at += 2;
            } else if class == Class::Natural {
                answers.push(Answer::Size(reader.branch(op, Want::Size(at))?));
                at += 1;
            } else {
                return None;
            }
        }
        Some(Answers {
            each: answers,
            assumed: reader.assumed,
            tests: reader.tests,
        })
    }

    fn close(&mut self, open: Open) {
        // Negating a number is as quick with branches.
        if open.tests < 2 || (open.tests < 3 && open.assumed.is_empty()) {
            return;
        }
        let members = self.with_tests(open.members);
        let sums = members.iter().filter_map(|member| member.answers.as_ref());
        let sums: Vec<&Sum> = (sums.flatten())
            .map(|(Answer::Integer(sum) | Answer::Size(sum))| sum)
            .collect();
        let Some(bits) = (LEAST_BITS..=MOST_BITS)
            .rev()
            .step_by(4)
            .find(|&bits| sums.iter().all(|sum| self.stays_within(sum, bits)))
        else {
            return;
        };
        let mut atoms: Vec<Atom> = (sums.iter())
            .flat_map(|sum| sum.0.iter().flat_map(|(product, _)| product))
            .copied()
            .chain(open.assumed)
            .filter(|&atom| self.most(atom).is_none_or(|most| most >> bits != 0))
            .collect();
        atoms.sort();
        atoms.dedup();
        let mut firsts = members.iter().map(|member| member.results[0]);
        let Some(last) = firsts.next_back() else {
            return;
        };
        self.held.extend(firsts);
        let run = Run {
            outputs: self.outputs(&members),
            atoms,
            bits,
            members,
        };
        self.runs.insert(last, run);
    }

    /// The results of `members` that something outside them reads.
    fn outputs(&self, members: &[Member]) -> Vec<ValueId> {
        let mut inside: HashMap<ValueId, usize> = HashMap::default();
        for value in members.iter().flat_map(|member| self.within(&member.op)) {
            *inside.entry(value).or_default() += 1;
        }
        (members.iter().flat_map(|member| &member.results))
            .copied()
            .filter(|value| inside.get(value).copied().unwrap_or(0) < self.uses[value.index()])
            .collect()
    }

    /// `members`, after the tests that only they read.
    fn with_tests(&self, members: Vec<Member>) -> Vec<Member> {
        let mut read: HashMap<ValueId, usize> = HashMap::default();
        for member in &members {
            if let Op::If { condition, .. } = member.op {
                *read.entry(condition).or_default() += 1;
            }
        }
        for member in &members {
            read.remove(&member.results[0]);
        }
        read.retain(|condition, reads| *reads == self.uses[condition.index()]);
        let tests = read.into_keys().filter_map(|condition| {
            let op @ Op::Compare { .. } = self.definitions.op(condition)? else {
                return None;
            };
            Some(Member {
                op,
                results: vec![condition],
                answers: None,
            })
        });
        let mut tests: Vec<_> = tests.collect();
        tests.sort_by_key(|test| test.results[0]);
        tests.extend(members);
        tests
    }

    /// The most `atom` can be, where its class says.
    fn most(&self, atom: Atom) -> Option<u64> {
        match atom {
            Atom::Number(value) => self.source.class(value).facts()?.high,
            _ => None,
        }
    }

    /// Whether `sum` is within a signed word, of numbers of `bits`.
    fn stays_within(&self, sum: &Sum, bits: u16) -> bool {
        let most = |atom| self.most(atom).unwrap_or(u64::MAX).min(1 << bits);
        let total = sum.0.iter().try_fold(0_u128, |total, (product, times)| {
            let times = times.cast_signed().unsigned_abs();
            let term = (product.iter()).try_fold(u128::from(times), |term, &atom| {
                term.checked_mul(u128::from(most(atom)))
            })?;
            total.checked_add(term)
        });
        total.is_some_and(|total| total < 1 << 62)
    }
}

fn arms(op: &Op) -> impl Iterator<Item = RegionId> + use<> {
    let arms = match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => [Some(then_region), Some(else_region)],
        Op::Loop { body, .. } => [Some(body), None],
        _ => [None, None],
    };
    arms.into_iter().flatten()
}

/// A run being found.
#[derive(Default)]
struct Open {
    members: Vec<Member>,
    /// What stands after the last branch and reads what the run writes.
    waiting: Vec<Member>,
    written: HashSet<ValueId>,
    /// What each integer or size the run writes is, by its natural.
    known: HashMap<ValueId, Answer>,
    assumed: Vec<Atom>,
    tests: usize,
}

impl Open {
    fn branch(&mut self, op: Op, results: &[ValueId], answers: Answers) {
        let mut at = 0;
        for answer in &answers.each {
            at += usize::from(matches!(answer, Answer::Integer(_)));
            self.known.insert(results[at], answer.clone());
            at += 1;
        }
        self.written.extend(results);
        self.members.append(&mut self.waiting);
        self.members.push(Member {
            op,
            results: results.to_vec(),
            answers: Some(answers.each),
        });
        self.tests += answers.tests;
        self.assumed.extend(answers.assumed);
    }

    /// Takes `op`, which reads what the run writes, if there is room.
    fn between(&mut self, op: Op, results: &[ValueId]) -> bool {
        if self.waiting.len() == MOST_BETWEEN || results.is_empty() {
            return false;
        }
        self.written.extend(results);
        self.waiting.push(Member {
            op,
            results: results.to_vec(),
            answers: None,
        });
        true
    }
}

/// Which results of a branch are read, and as what.
#[derive(Clone, Copy)]
enum Want {
    /// A tag and the natural after it.
    Integer(usize),
    /// A natural that may be a sum or the negation of it.
    Size(usize),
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
#[derive(Clone, Copy, PartialEq, Eq)]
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
    assumed: Vec<Atom>,
    signs: Vec<(Sum, Side)>,
    /// Differences that are not negative, as the branches around say.
    facts: Vec<Sum>,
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
        let found = match self.tested(condition) {
            Test::Known(true) => return self.arm(then_region, Found::default(), want),
            Test::Known(false) => return self.arm(else_region, Found::default(), want),
            Test::Open(found) => found,
        };
        self.tests += 1;
        let [fails, holds] = found;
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
            Want::Size(at) => self.size(yielded[at]),
            Want::Number(at) => self.sum(yielded[at]),
        };
        self.signs.truncate(signs);
        self.facts.truncate(facts);
        sum
    }

    /// The integer `tag` and `magnitude` are.
    fn integer(&mut self, tag: ValueId, magnitude: ValueId) -> Option<Sum> {
        match self.finder.source.constant_value(tag) {
            Some(0) => return self.sum(magnitude),
            Some(_) => return complement(&self.sum(magnitude)?),
            None => {}
        }
        if self.finder.after.get(&tag) != Some(&magnitude) {
            return None;
        }
        self.pair(tag, magnitude)
    }

    /// What the tag and the natural that one instruction or list of
    /// parameters writes are.
    fn pair(&mut self, tag: ValueId, magnitude: ValueId) -> Option<Sum> {
        if let Some(Answer::Integer(sum)) = self.known.get(&magnitude) {
            return Some(sum.clone());
        }
        if let Some((op @ Op::If { .. }, at)) = self.finder.definitions.result(tag)
            && self.inside.contains(&tag)
        {
            return self.branch(&op, Want::Integer(at));
        }
        (!self.inside.contains(&tag)).then(|| Sum::one(Atom::Integer { tag, magnitude }))
    }

    /// A sum `value` is, or is the negation of.
    fn size(&mut self, value: ValueId) -> Option<Sum> {
        match self.known.get(&value) {
            Some(Answer::Size(sum)) => return Some(sum.clone()),
            Some(Answer::Integer(_)) => return self.sum(value),
            None => {}
        }
        match self.finder.definitions.result(value) {
            Some((op @ Op::If { .. }, at)) if self.inside.contains(&value) => {
                self.branch(&op, Want::Size(at))
            }
            Some((Op::Convert { value: from }, _)) if self.keeps(from, value) => self.size(from),
            Some((Op::Truncate { value, .. }, _)) => self.whole(value),
            _ => self.sum(value),
        }
    }

    /// The integer part of the float whose magnitude is `value`.
    fn whole(&self, value: ValueId) -> Option<Sum> {
        let Bits { of, low: 0, width } = self.finder.bits(value) else {
            return None;
        };
        let bits = self.class(of).width()?;
        (matches!(bits, 32 | 64) && width == bits - 1 && !self.inside.contains(&of))
            .then(|| Sum::one(Atom::Whole { float: of, bits }))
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

    /// The natural after the tag of the integer `sum`: one less than that
    /// where it is below zero.
    fn magnitude(&self, sum: &Sum) -> Option<Sum> {
        match self.side(sum)? {
            Side::NotBelow => Some(sum.clone()),
            Side::Below => complement(sum),
            Side::NotAbove => None,
        }
    }

    /// `value` as a sum.
    fn sum(&mut self, value: ValueId) -> Option<Sum> {
        self.left = self.left.checked_sub(1)?;
        if let Some(number) = self.finder.definitions.number(value) {
            return kept(WORDS.number(number));
        }
        if let Some(&tag) = self.finder.before.get(&value) {
            let sum = self.pair(tag, value);
            if let Some(sum) = sum.and_then(|sum| self.magnitude(&sum)) {
                return Some(sum);
            }
        }
        if let Some(Answer::Size(sum)) = self.known.get(&value) {
            return self.distance(sum);
        }
        if self.known.contains_key(&value) {
            return None;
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
            Some((Op::Truncate { value, .. }, _)) => {
                let whole = self.whole(value)?;
                self.distance(&whole)
            }
            Some((op @ Op::If { .. }, at)) if !outside => self.branch(&op, Want::Number(at)),
            _ => number,
        }
    }

    /// Whether converting `from` to `value` keeps the number it is.
    fn keeps(&self, from: ValueId, value: ValueId) -> bool {
        let (held, class) = (self.class(from), self.class(value));
        let source = self.finder.source;
        let is_number = |class: Class| class == Class::Natural || class.facts().is_some();
        is_number(held)
            && is_number(class)
            && (class == Class::Natural
                || source.fitted.contains(&value)
                || class.width() >= self.width(from))
    }

    /// How many bits hold `value`, where that is known.
    fn width(&self, value: ValueId) -> Option<u16> {
        // An option less than any number says nothing.
        let unknown = Some(u16::MAX);
        match (self.class(value), self.op(value)) {
            (
                Class::Natural,
                Some(Op::Binary {
                    op: Binary::Monus | Binary::Sub,
                    left,
                    ..
                }),
            ) => self.width(left),
            (Class::Natural, Some(Op::Convert { value })) => self.width(value),
            (Class::Natural, _) => unknown,
            (class, _) => class.width().or(unknown),
        }
    }

    fn binary(&mut self, op: Binary, left: ValueId, right: ValueId) -> Option<Sum> {
        let (left, right) = (self.sum(left)?, self.sum(right)?);
        let sum = match op {
            Binary::Add => WORDS.plus(&left, &right, 1),
            Binary::Sub => WORDS.minus(&left, &right),
            Binary::Mul => WORDS.product(&left, &right),
            Binary::Monus => {
                let apart = WORDS.minus(&left, &right)?;
                if self.is_positive(&apart) {
                    return Some(apart);
                }
                self.is_positive(&negated(&apart)).then(Sum::default)
            }
            _ => None,
        };
        sum.and_then(kept)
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
        let open = Test::Open(Default::default());
        let Some(Op::Compare {
            relation,
            left,
            right,
        }) = self.op(condition)
        else {
            return open;
        };
        let number = self.finder.definitions.number(right);
        if let Some(number) = number
            && let Some(test) = self.float_test(relation, left, number)
        {
            return test;
        }
        match relation {
            Relation::Less => Test::Open(self.order(right, left).map(positive)),
            Relation::Equal => {
                if let Some(number @ (0 | 1)) = number
                    && let Some(test) = self.tag_test(left, number)
                {
                    return test;
                }
                if number == Some(0)
                    && let Some((more, less)) = self.monus(left)
                {
                    let [not_above, above] = self.order(more, less).map(positive);
                    return Test::Open([above, not_above]);
                }
                let (left, right) = (self.sum(left), self.sum(right));
                let zero = (left.zip(right)).and_then(|(left, right)| WORDS.minus(&left, &right));
                let holds = Found {
                    zero,
                    ..Found::default()
                };
                Test::Open([Found::default(), holds])
            }
            Relation::FloatNotAbove(_) => open,
        }
    }

    /// What `value` is the difference of, down to zero.
    fn monus(&self, mut value: ValueId) -> Option<(ValueId, ValueId)> {
        while let Some(Op::Convert { value: from }) = self.op(value)
            && self.keeps(from, value)
        {
            value = from;
        }
        match self.op(value)? {
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } => Some((left, right)),
            _ => None,
        }
    }

    /// What is not negative where `more` is not above `less`, and where it
    /// is.
    fn order(&mut self, more: ValueId, less: ValueId) -> [Option<Sum>; 2] {
        let sums = self.sum(more).zip(self.sum(less));
        let Some(apart) = sums.and_then(|(more, less)| WORDS.minus(&more, &less)) else {
            return [None, None];
        };
        [Some(negated(&apart)), WORDS.minus(&apart, &WORDS.number(1))]
    }

    /// A test of a tag.
    fn tag_test(&mut self, tag: ValueId, number: u64) -> Option<Test> {
        let magnitude = *self.finder.after.get(&tag)?;
        let sum = self.pair(tag, magnitude)?;
        Some(match self.side(&sum) {
            Some(Side::Below) => Test::Known(number == 1),
            Some(Side::NotBelow) => Test::Known(number == 0),
            _ => sign_test(&sum, Side::Below, number),
        })
    }

    /// A test of some bits of a float: its sign, or bits that say how great
    /// it is, of which the test before the run knows enough.
    fn float_test(&mut self, relation: Relation, left: ValueId, number: u64) -> Option<Test> {
        let Bits { of, low, width } = self.finder.bits(left);
        let bits = self.class(of).width()?;
        if !self.finder.truncated.contains(&of) || self.inside.contains(&of) {
            return None;
        }
        if relation == Relation::Equal && low == bits - 1 && width == 1 && number <= 1 {
            let whole = Sum::one(Atom::Whole { float: of, bits });
            return Some(match self.side(&whole) {
                Some(Side::Below | Side::NotAbove) => Test::Known(number == 1),
                _ => sign_test(&whole, Side::NotAbove, number),
            });
        }
        if low + width >= bits {
            return None;
        }
        let most = (format(bits).power_of_two(MOST_BITS) - 1) >> low;
        if most >> width != 0 || most >= number {
            return None;
        }
        self.assumed.push(Atom::Whole { float: of, bits });
        match relation {
            Relation::Equal => Some(Test::Known(false)),
            Relation::Less => Some(Test::Known(true)),
            Relation::FloatNotAbove(_) => None,
        }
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
    let opposite = matches!(want, Want::Size(_)) && same(&negated(then));
    (same(then) || opposite).then_some(otherwise)
}

fn positive(positive: Option<Sum>) -> Found {
    Found {
        positive,
        ..Found::default()
    }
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

/// `sum`, where it is read of few enough of anything that another product or
/// sum of two like it is what it would be without a word to wrap in.
fn kept(sum: Sum) -> Option<Sum> {
    let few = |times: u64| times.cast_signed().unsigned_abs() < 1 << 28;
    sum.0.iter().all(|&(_, times)| few(times)).then_some(sum)
}

fn negated(sum: &Sum) -> Sum {
    let terms = sum.0.iter();
    let terms = terms.map(|(product, times)| (product.clone(), times.wrapping_neg()));
    super::sums::Sum(terms.collect())
}

/// One less than the negation.
fn complement(sum: &Sum) -> Option<Sum> {
    WORDS.minus(&negated(sum), &WORDS.number(1))
}

const fn format(bits: u16) -> Format {
    match bits {
        32 => Format::Binary32,
        _ => Format::Binary64,
    }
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
        let small = run.small(rebuild, b);
        let pass = std::cell::RefCell::new(self);
        let fresh = b.if_(
            small,
            &rebuild.classes(&run.outputs),
            |b| run.in_words(rebuild, b, &mut pass.borrow_mut()),
            |b| {
                for member in &run.members {
                    rebuild.copy(b, member.op, &member.results, &mut **pass.borrow_mut());
                }
                run.leave(rebuild, b);
            },
        );
        rebuild.stand(&run.outputs, &fresh);
        true
    }
}

impl Run {
    fn leave(&self, rebuild: &Rebuild<'_>, b: &mut Builder) {
        let outputs = self.outputs.iter().map(|&value| rebuild.value(value));
        b.yield_(&outputs.collect::<Vec<_>>());
    }

    /// Whether every number the run reads is small.
    fn small(&self, rebuild: &Rebuild<'_>, b: &mut Builder) -> ValueId {
        let mut small = None;
        for &atom in self.atoms.iter().rev() {
            let bit = |b: &mut Builder| {
                let (value, limit) = match atom {
                    Atom::Number(value)
                    | Atom::Integer {
                        magnitude: value, ..
                    } => (rebuild.value(value), 1 << self.bits),
                    Atom::Whole { float, bits } => (
                        b.convert(Class::fixed(bits - 1), rebuild.value(float)),
                        format(bits).power_of_two(self.bits),
                    ),
                };
                let limit = b.constant(b.class(value), limit);
                b.compare(Relation::Less, value, limit)
            };
            small = Some(match small {
                None => bit(b),
                Some(rest) => {
                    let first = bit(b);
                    b.binary(Binary::And, first, rest)
                }
            });
        }
        small.unwrap_or_else(|| b.constant(Class::Word, 1))
    }

    fn in_words(&self, rebuild: &Rebuild<'_>, b: &mut Builder, pass: &mut Written) {
        let mut words = HashMap::default();
        for member in &self.members {
            let Some(answers) = &member.answers else {
                rebuild.copy(b, member.op, &member.results, pass);
                continue;
            };
            let mut results = member.results.iter();
            for answer in answers {
                let (Answer::Integer(sum) | Answer::Size(sum)) = answer;
                let sum = WORDS.written(b, sum, |b, atom| {
                    *(words.entry(atom)).or_insert_with(|| self.word(rebuild, b, atom))
                });
                let sign = b.shift(Class::Word, Direction::Down, sum, 63);
                let mut size = flipped(b, sum, sign);
                if let Answer::Integer(_) = answer {
                    let tag = results.next().expect("a tag for each integer");
                    rebuild.stands_for(*tag, b.fit_word(Class::fixed(1), sign));
                } else {
                    size = b.binary(Binary::Add, size, sign);
                }
                let size = b.fit_word(Class::fixed(62), size);
                let natural = b.convert(Class::Natural, size);
                rebuild.stands_for(*results.next().expect("a natural for each"), natural);
            }
        }
        self.leave(rebuild, b);
    }

    /// `atom`, which is small, as a signed word.
    fn word(&self, rebuild: &Rebuild<'_>, b: &mut Builder, atom: Atom) -> ValueId {
        let small = Class::fixed(self.bits);
        match atom {
            Atom::Number(value) => {
                let number = b.fit_word(small, rebuild.value(value));
                b.convert(Class::Word, number)
            }
            Atom::Integer { tag, magnitude } => {
                let size = b.fit_word(small, rebuild.value(magnitude));
                let size = b.convert(Class::Word, size);
                let sign = b.convert(Class::Word, rebuild.value(tag));
                flipped(b, size, sign)
            }
            Atom::Whole { float, bits } => {
                b.truncate_at(Class::Word, format(bits), rebuild.value(float))
            }
        }
    }
}

/// `value`, or its complement where `sign` is one.
fn flipped(b: &mut Builder, value: ValueId, sign: ValueId) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let mask = b.binary(Binary::Sub, zero, sign);
    b.binary(Binary::Xor, value, mask)
}
