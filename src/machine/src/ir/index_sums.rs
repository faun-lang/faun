//! A sum of naturals only compared with small numbers, added in a word.
//!
//! An index worked out from a start read from somewhere is a sum of a
//! natural with no bound, so adding asks whether either is an object and
//! whether the sum still fits a word, and the sum has to be given up. But
//! an index is only asked whether it is below a length, and only read as a
//! number where it is, and a length is far below what a word holds. A
//! start as large as [`clip`] or larger answers all of that alike, so it
//! is held as `clip`, and the sum as a number:
//!
//! ```text
//! at = start + i             from = if start < clip then start else clip
//! if at < len then     =>    at = from + i, in a word
//!   list[at]                 if at < len then
//!                              list[at]
//! ```
//!
//! A start that a loop never changes is held so once, before the loop. One
//! that a branch answers is left alone: [`super::guarded_naturals`] has
//! the arms answer it as a number where they work one out.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::steady_words::is_steady;
use super::{Binary, Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId};

/// `source` with each such sum added in a word `word_bits` wide, if it has
/// any.
#[must_use]
pub(super) fn index_sums(source: &Program, word_bits: u16) -> Option<Program> {
    let mut found = Found::of(source, word_bits);
    if found.sums.is_empty() {
        return None;
    }
    found.hold_before_loops(source);
    let mut pass = IndexSums {
        found,
        held: HashMap::default(),
        word_bits,
    };
    Some(rewrite::rebuild(source, &mut pass))
}

/// What a natural this large or larger is held as: three of them add up to
/// a number a word holds as a natural.
const fn clip(word_bits: u16) -> u64 {
    1 << (word_bits - 3)
}

/// A value a loop carries: its loop, its place there and what it starts as.
#[derive(Clone, Copy)]
struct Carried {
    body: RegionId,
    at: usize,
    initial: ValueId,
}

/// The sums to add in a word, and what of the program around them says so.
struct Found {
    sums: HashSet<ValueId>,
    carried: HashMap<ValueId, Carried>,
    /// The places of each loop to hold clipped before it, by its body.
    loops: HashMap<RegionId, Vec<usize>>,
    /// The loop parameter whose clipped start each steady addend is.
    steady: HashMap<ValueId, ValueId>,
}

impl Found {
    fn of(source: &Program, word_bits: u16) -> Self {
        let mut uses = Uses {
            source,
            definitions: source.definitions(),
            clip: clip(word_bits),
            exact: vec![false; source.values_count()],
            passed: Vec::new(),
            sums: Vec::new(),
            carried: HashMap::default(),
        };
        for body in source.functions().iter().filter_map(super::Function::body) {
            uses.region(body, &mut Vec::new());
        }
        uses.settle();
        let Uses {
            exact,
            sums,
            carried,
            ..
        } = uses;
        Self {
            sums: sums.into_iter().filter(|sum| !exact[sum.index()]).collect(),
            carried,
            loops: HashMap::default(),
            steady: HashMap::default(),
        }
    }

    /// Note the addends their loops never change, each to be held before
    /// the outermost loop that only passes it on.
    fn hold_before_loops(&mut self, source: &Program) {
        for (op, &results) in source.ops.iter().zip(&source.results) {
            if !matches!(source.values(results), [sum] if self.sums.contains(sum)) {
                continue;
            }
            for addend in source.operands(op) {
                let Some((from, Carried { body, at, .. })) = self.outermost(source, addend) else {
                    continue;
                };
                self.steady.insert(addend, from);
                let places = self.loops.entry(body).or_default();
                if !places.contains(&at) {
                    places.push(at);
                }
            }
        }
    }

    /// The parameter of the outermost loop that `value` is passed down from
    /// unchanged, where a loop never changes it.
    fn outermost(&self, source: &Program, mut value: ValueId) -> Option<(ValueId, Carried)> {
        let mut outermost = None;
        while let Some(&carried) = self.carried.get(&value)
            && is_steady(source, carried.body, carried.at)
        {
            outermost = Some((value, carried));
            value = carried.initial;
        }
        outermost
    }
}

/// How each natural is used.
struct Uses<'a> {
    source: &'a Program,
    definitions: Definitions<'a>,
    clip: u64,
    /// Whether some use tells each natural from another as large as the
    /// clip.
    exact: Vec<bool>,
    /// The naturals an addition or a branch makes others of, which are used
    /// as those are.
    passed: Vec<(ValueId, ValueId)>,
    sums: Vec<ValueId>,
    carried: HashMap<ValueId, Carried>,
}

impl Uses<'_> {
    fn keep_exact(&mut self, values: impl Iterator<Item = ValueId>) {
        for value in values {
            self.exact[value.index()] = true;
        }
    }

    /// Read `region`, where each of `below` is known to be below the clip.
    fn region(&mut self, region: RegionId, below: &mut Vec<ValueId>) {
        let source = self.source;
        for (op, results) in source.walk(region) {
            self.op(*op, results, below);
        }
        if let Some(terminator) = source.region(region).terminator
            && terminator.exit != Exit::Yield
        {
            self.keep_exact(source.values(terminator.values).iter().copied());
        }
    }

    fn op(&mut self, op: Op, results: &[ValueId], below: &mut Vec<ValueId>) {
        let source = self.source;
        match op {
            Op::Compare {
                relation: Relation::Less | Relation::Equal,
                left,
                right,
            } => {
                for (value, other) in [(left, right), (right, left)] {
                    if !self.is_small(other) {
                        self.exact[value.index()] = true;
                    }
                }
            }
            Op::Convert { value } if source.class(results[0]) != Class::Natural => {
                if !below.contains(&value) {
                    self.exact[value.index()] = true;
                }
            }
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } if source.class(results[0]) == Class::Natural => {
                self.added([left, right], results[0]);
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.branch(condition, [then_region, else_region], below);
                for arm in [then_region, else_region] {
                    let yielded = source.yielded(arm).unwrap_or_default().iter();
                    self.passed
                        .extend(yielded.copied().zip(results.iter().copied()));
                }
            }
            Op::Loop { initial, body } => self.entered(source.values(initial), body, below),
            _ => self.keep_exact(source.operands(&op)),
        }
    }

    fn branch(&mut self, condition: ValueId, arms: [RegionId; 2], below: &mut Vec<ValueId>) {
        let known = below.len();
        below.extend(self.found_small(condition));
        self.region(arms[0], below);
        below.truncate(known);
        self.region(arms[1], below);
    }

    fn added(&mut self, addends: [ValueId; 2], sum: ValueId) {
        let answered = |addend| matches!(self.definitions.op(addend), Some(Op::If { .. }));
        if addends.into_iter().any(answered) {
            self.exact[sum.index()] = true;
        }
        self.sums.push(sum);
        self.passed.extend(addends.map(|addend| (addend, sum)));
    }

    fn entered(&mut self, initial: &[ValueId], body: RegionId, below: &mut Vec<ValueId>) {
        self.keep_exact(initial.iter().copied());
        let params = self.source.values(self.source.region(body).params);
        for (at, (&param, &initial)) in params.iter().zip(initial).enumerate() {
            self.carried.insert(param, Carried { body, at, initial });
        }
        self.region(body, below);
    }

    /// The natural `condition` finds below a small number where it holds.
    fn found_small(&self, condition: ValueId) -> Option<ValueId> {
        match self.definitions.op(condition)? {
            Op::Compare {
                relation: Relation::Less,
                left,
                right,
            } => self.is_small(right).then_some(left),
            _ => None,
        }
    }

    /// Whether `value` is always below the clip.
    fn is_small(&self, value: ValueId) -> bool {
        let high = self.definitions.number(value).or_else(|| {
            let Op::Convert { value } = self.definitions.op(value)? else {
                return None;
            };
            self.source.class(value).facts()?.high
        });
        high.is_some_and(|high| high < self.clip)
    }

    /// What makes a natural that has to be exact has to be exact too.
    fn settle(&mut self) {
        let mut is_settled = false;
        while !is_settled {
            is_settled = true;
            for &(from, into) in &self.passed {
                if self.exact[into.index()] && !self.exact[from.index()] {
                    self.exact[from.index()] = true;
                    is_settled = false;
                }
            }
        }
    }
}

struct IndexSums {
    found: Found,
    /// What each loop parameter held clipped before its loop is held as.
    held: HashMap<ValueId, ValueId>,
    word_bits: u16,
}

impl IndexSums {
    /// `addend` as a number no larger than the clip, and the most it can be.
    fn number(&self, rebuild: &Rebuild<'_>, b: &mut Builder, addend: ValueId) -> (ValueId, u64) {
        let clip = clip(self.word_bits);
        let from = self.found.steady.get(&addend);
        if let Some(&held) = from.and_then(|from| self.held.get(from)) {
            return (held, clip);
        }
        let now = rebuild.value(addend);
        if let Some(number) = b.constant_through(now).filter(|&number| number < clip) {
            return (b.constant(Class::Word, number), number);
        }
        if let Some(number) = b.converted_from(now)
            && let Some(high) = b.class(number).facts().and_then(|facts| facts.high)
            && high < super::natural::half(self.word_bits)
        {
            return (number, high);
        }
        (clipped(b, now, clip), clip)
    }
}

/// `value`, or `clip` where it is as large or larger.
fn clipped(b: &mut Builder, value: ValueId, clip: u64) -> ValueId {
    let class = up_to(clip);
    let most = b.constant(Class::Word, clip);
    let most = b.convert(Class::Natural, most);
    let smaller = b.compare(Relation::Less, value, most);
    b.if_(
        smaller,
        &[class],
        |b| {
            let number = b.fit_word(class, value);
            b.yield_(&[number]);
        },
        |b| {
            let most = b.constant(class, clip);
            b.yield_(&[most]);
        },
    )[0]
}

const fn up_to(high: u64) -> Class {
    Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(high),
    })
}

impl Pass for IndexSums {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Loop { initial, body } => {
                let Some(places) = self.found.loops.get(&body).cloned() else {
                    return false;
                };
                let source = rebuild.source();
                let params = source.values(source.region(body).params);
                for at in places {
                    let start = source.values(initial)[at];
                    let (number, _) = self.number(rebuild, b, start);
                    self.held.insert(params[at], number);
                }
                rebuild.copy(b, op, results, self);
                true
            }
            Op::Binary { left, right, .. } if self.found.sums.contains(&results[0]) => {
                let (left, left_high) = self.number(rebuild, b, left);
                let (right, right_high) = self.number(rebuild, b, right);
                let high = left_high + right_high;
                if high >= super::natural::half(self.word_bits) {
                    return false;
                }
                let [left, right] = [left, right].map(|number| b.convert(Class::Word, number));
                let sum = b.binary_at(Class::Word, Binary::Add, left, right);
                let sum = b.fit_word(up_to(high), sum);
                let natural = b.convert(Class::Natural, sum);
                rebuild.stands_for(results[0], natural);
                true
            }
            _ => false,
        }
    }
}

#[cfg(test)]
#[path = "index_sums_tests.rs"]
mod tests;
