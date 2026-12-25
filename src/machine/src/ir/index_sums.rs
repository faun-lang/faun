//! Adds naturals in a word if the sum is only compared with small numbers.
//!
//! An index computed from a start read from memory is a sum with an unbounded
//! natural. The addition has to check whether either operand is an object and
//! whether the sum still fits in a word, and the sum has to be released. But a
//! program usually only tests whether the index is below a length, and reads it
//! as a number only if so. A length is far below the largest word.
//!
//! Every start of at least [`clip`] gives the same results in those tests. So
//! the pass replaces a larger start with `clip` and adds in a word:
//!
//! ```text
//! at = start + i             from = if start < clip then start else clip
//! if at < len then     =>    at = from + i, in a word
//!   list[at]                 if at < len then
//!                              list[at]
//! ```
//!
//! A start that a loop never changes is clipped once, before the loop. A start
//! that a branch results in is left alone, because [`super::guarded_naturals`]
//! makes the arms result in a number where they compute one.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::steady_words::is_steady;
use super::{Binary, Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId};

/// Returns `source` with these sums added in a word of `word_bits` bits, or
/// `None` if there are none.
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

/// Returns the limit that larger naturals are replaced with. The sum of three
/// of them still fits in the word of a small natural.
const fn clip(word_bits: u16) -> u64 {
    1 << (word_bits - 3)
}

/// The loop that carries a value, its position there and its initial value.
#[derive(Clone, Copy)]
struct Carried {
    body: RegionId,
    at: usize,
    initial: ValueId,
}

/// The sums to add in a word, and the loops where their operands are clipped.
struct Found {
    sums: HashSet<ValueId>,
    carried: HashMap<ValueId, Carried>,
    /// The positions of the parameters to clip before each loop, by its body.
    loops: HashMap<RegionId, Vec<usize>>,
    /// For each operand that its loops never change, the parameter that is
    /// clipped before the outermost loop.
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

    /// Finds the operands that their loops never change. Each is clipped before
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

    /// Returns the parameter of the outermost loop that passes `value` down
    /// unchanged, or `None` if `value` isn't such a parameter.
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

/// The uses of each natural.
struct Uses<'a> {
    source: &'a Program,
    definitions: Definitions<'a>,
    clip: u64,
    /// Whether some use can tell each natural apart from another that is also
    /// at least the clip.
    exact: Vec<bool>,
    /// Pairs of a natural and the sum or branch result made from it. If the
    /// second must be exact, so must the first.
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

    /// Reads `region`, in which every value of `below` is less than the clip.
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

    /// Returns the natural that is below a small number if `condition` holds.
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

    fn is_small(&self, value: ValueId) -> bool {
        let high = self.definitions.number(value).or_else(|| {
            let Op::Convert { value } = self.definitions.op(value)? else {
                return None;
            };
            self.source.class(value).facts()?.high
        });
        high.is_some_and(|high| high < self.clip)
    }

    /// Marks the operands of every natural that must be exact, until nothing
    /// changes.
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
    /// The clipped value of each parameter that is clipped before its loop.
    held: HashMap<ValueId, ValueId>,
    word_bits: u16,
}

impl IndexSums {
    /// Returns `addend` as a number of at most the clip, and its upper bound.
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
