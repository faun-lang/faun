//! Sum the part of an address a loop does not change once, before the loop.
//!
//! An element is read at `buffer + (start + index) * size`. Where only the
//! index changes in a loop, every round adds the start again, and holds the
//! buffer and the start apart:
//!
//! ```text
//! loop(i):                                  base = buffer + start * 4
//!   load buffer + (start + i) * 4           loop(i):
//!                                             load base + i * 4
//! ```
//!
//! Each term of the sum is taken as far out as it is known: one an outer
//! loop steps joins the base before the loop inside it. A sum is taken apart
//! only where nothing but such addresses reads it, since otherwise it is
//! worked out all the same, and only where at least two terms go out, since
//! one alone leaves as many sums as there were.
//!
//! Every sum wraps at the word, so adding in another order gives the same
//! address. It is read only where it was.

use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

use super::address::scale;
use crate::ir::common::common;
use crate::ir::definitions::Definitions;
use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::{Binary, Builder, Class, Direction, FunctionId, Op, Program, RegionId, ValueId};

/// `source` with each address summed as far out of its loops as its terms
/// are known, if one can be.
#[must_use]
pub(crate) fn hoist_bases(source: &Program) -> Option<Program> {
    if !source.ops.iter().any(|op| matches!(op, Op::Loop { .. })) {
        return None;
    }
    let definitions = source.definitions();
    let mut nest = Nest::of(source);
    nest.keep_shared(&definitions);
    let mut pass = Bases::default();
    for &(address, region) in &nest.addresses {
        pass.plan(&nest, &definitions, address, region);
    }
    (!pass.sites.is_empty()).then(|| common(rewrite::rebuild(source, &mut pass)))
}

/// A value and what it is multiplied by.
type Term = (ValueId, u64);

/// How many bits `value` is, where a word holds it.
pub(super) fn word_bits(source: &Program, value: ValueId) -> Option<u16> {
    let word = source.word().bits();
    match source.class(value) {
        Class::Address | Class::Word => Some(word),
        class => class.width().filter(|&bits| bits <= word),
    }
}

/// The terms `value` is the sum of, where it is one, or is a multiple
/// of one by a constant.
pub(super) fn parts(
    source: &Program,
    definitions: &Definitions<'_>,
    value: ValueId,
) -> Option<Vec<Term>> {
    let number = |value| source.constant_value(value);
    let width = |value| word_bits(source, value);
    let parts = match definitions.op(value)? {
        Op::Binary {
            op: Binary::Add,
            left,
            right,
        } => vec![(left, 1), (right, 1)],
        Op::Binary {
            op: Binary::Mul,
            left,
            right,
        } => match (number(left), number(right)) {
            (None, Some(times)) => vec![(left, times)],
            (Some(times), None) => vec![(right, times)],
            _ => return None,
        },
        Op::Shift {
            direction: Direction::Up,
            value,
            by,
        } => vec![(value, 1_u64.checked_shl(u32::from(by))?)],
        Op::Convert { value: from } if width(from) <= width(value) => {
            vec![(from, 1)]
        }
        _ => return None,
    };
    width(value)?;
    parts
        .iter()
        .all(|&(part, _)| width(part).is_some())
        .then_some(parts)
}

/// Where each value of a program is written among its loops.
struct Nest<'a> {
    source: &'a Program,
    /// The bodies of the loops around each region, the outermost first.
    around: Vec<Vec<RegionId>>,
    /// How many loops are around each value.
    depth: Vec<usize>,
    /// The sums a load or a store reads as its address, each once, and the
    /// region each is written in.
    addresses: Vec<(ValueId, RegionId)>,
    /// The sums something other than one of `addresses` reads.
    shared: Set<ValueId>,
}

impl<'a> Nest<'a> {
    fn of(source: &'a Program) -> Self {
        let mut nest = Self {
            source,
            around: vec![Vec::new(); source.regions.ids().count()],
            depth: vec![0; source.values_count()],
            addresses: Vec::new(),
            shared: Set::default(),
        };
        let mut read = Set::default();
        for body in source.bodies() {
            nest.enter(body, &[], &mut read);
        }
        nest.addresses.retain(|(value, _)| read.contains(value));
        nest
    }

    fn enter(&mut self, region: RegionId, around: &[RegionId], read: &mut Set<ValueId>) {
        let source = self.source;
        self.around[region.index()] = around.to_vec();
        for &param in source.values(source.region(region).params) {
            self.depth[param.index()] = around.len();
        }
        for (op, results) in source.walk(region) {
            for &result in results {
                self.depth[result.index()] = around.len();
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.enter(then_region, around, read);
                    self.enter(else_region, around, read);
                }
                Op::Loop { body, .. } => {
                    let within = [around, &[body]].concat();
                    self.enter(body, &within, read);
                }
                Op::Load { address, .. } | Op::Store { address, .. } => {
                    read.insert(address);
                }
                Op::Binary { .. } | Op::Convert { .. } if !around.is_empty() => {
                    self.addresses.push((results[0], region));
                }
                _ => {}
            }
        }
    }

    /// Note each sum of an address that something else reads too.
    fn keep_shared(&mut self, definitions: &Definitions<'_>) {
        let uses = self.source.use_counts();
        let mut within: Map<ValueId, usize> = Map::default();
        let mut seen = Set::default();
        let mut open: Vec<_> = self.addresses.iter().map(|&(address, _)| address).collect();
        while let Some(value) = open.pop() {
            if !seen.insert(value) {
                continue;
            }
            for (part, _) in parts(self.source, definitions, value).into_iter().flatten() {
                *within.entry(part).or_default() += 1;
                open.push(part);
            }
        }
        self.shared = within
            .into_iter()
            .filter(|&(value, read)| uses[value.index()] != read)
            .map(|(value, _)| value)
            .collect();
    }

    /// Add to `terms` what `value`, taken `times`, is the sum of, as far as
    /// sums written `depth` loops deep that nothing else reads go.
    fn flatten(
        &self,
        definitions: &Definitions<'_>,
        (value, times): Term,
        depth: usize,
        terms: &mut Vec<Term>,
    ) {
        let here = self.depth[value.index()] == depth;
        let shared = self.shared.contains(&value);
        match parts(self.source, definitions, value).filter(|_| here) {
            Some(parts) if !shared && self.is_sum(definitions, &parts) => {
                for (part, by) in parts {
                    self.flatten(definitions, (part, times.wrapping_mul(by)), depth, terms);
                }
            }
            // A multiple of what is known further out is known there too.
            Some(parts) if matches!(parts[..], [(from, _)] if self.depth[from.index()] < depth) => {
                terms.push((parts[0].0, times.wrapping_mul(parts[0].1)));
            }
            // A conversion that keeps every bit is written again for free.
            Some(parts) if matches!(definitions.op(value), Some(Op::Convert { .. })) => {
                terms.push((parts[0].0, times));
            }
            _ => terms.push((value, times)),
        }
    }

    /// Whether `terms` is a sum, or a multiple of one: a multiple of
    /// anything else is one term.
    fn is_sum(&self, definitions: &Definitions<'_>, terms: &[Term]) -> bool {
        match *terms {
            [(multiplied, _)] => {
                !self.shared.contains(&multiplied)
                    && parts(self.source, definitions, multiplied)
                        .is_some_and(|parts| self.is_sum(definitions, &parts))
            }
            _ => true,
        }
    }
}

/// A sum of terms known outside a loop: those another base sums, and more.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Base(Vec<Term>);

/// An address: a base, and what is added to it where it is read.
struct Site {
    base: Base,
    rest: Vec<Term>,
}

#[derive(Default)]
struct Bases {
    /// What is summed before each loop, by its body, each after those it
    /// adds to.
    before: Map<RegionId, Vec<(Base, Option<Base>)>>,
    sites: Map<ValueId, Site>,
    /// The bases written for the loops around what is being written.
    written: Map<Base, ValueId>,
}

impl Bases {
    fn plan(
        &mut self,
        nest: &Nest<'_>,
        definitions: &Definitions<'_>,
        address: ValueId,
        region: RegionId,
    ) {
        let around = &nest.around[region.index()];
        let mut terms = Vec::new();
        // The address is taken apart whatever else reads it: it is written
        // again where it was.
        for (part, by) in parts(nest.source, definitions, address)
            .into_iter()
            .flatten()
        {
            nest.flatten(definitions, (part, by), around.len(), &mut terms);
        }
        let depth = |&(value, _): &Term| nest.depth[value.index()];
        let constant =
            |&(value, _): &Term| matches!(definitions.op(value), Some(Op::Constant { .. }));
        terms.sort_by_key(|term| (depth(term), term.0, term.1));
        let (outer, rest): (Vec<Term>, Vec<Term>) = terms
            .into_iter()
            .partition(|term| depth(term) < around.len() && !constant(term));
        if outer.len() < 2 {
            return;
        }
        let mut last = None;
        for (level, &body) in around.iter().enumerate() {
            let known = outer.iter().take_while(|term| depth(term) <= level).count();
            let base = Base(outer[..known].to_vec());
            if known < 2 || last.as_ref() == Some(&base) {
                continue;
            }
            let before = self.before.entry(body).or_default();
            if !before.iter().any(|(planned, _)| *planned == base) {
                before.push((base.clone(), last));
            }
            last = Some(base);
        }
        let base = last.expect("two terms known outside the loop");
        self.sites.insert(address, Site { base, rest });
    }
}

/// The sum of `terms` in a word. Terms taken as many times are summed first.
fn sum(rebuild: &Rebuild<'_>, b: &mut Builder, terms: &[Term]) -> Option<ValueId> {
    let mut total = None;
    let mut left = terms.to_vec();
    while let Some(&(_, times)) = left.first() {
        let group = left
            .extract_if(.., |&mut (_, by)| by == times)
            .fold(None, |sum, (value, _)| {
                Some(added(b, sum, rebuild.value(value)))
            })
            .expect("a term");
        let group = scale(b, group, times);
        total = Some(added(b, total, group));
    }
    total
}

fn added(b: &mut Builder, sum: Option<ValueId>, value: ValueId) -> ValueId {
    let value = b.convert(Class::Word, value);
    sum.map_or(value, |sum| {
        b.binary_at(Class::Word, Binary::Add, sum, value)
    })
}

impl Pass for Bases {
    fn keeps(&self, source: &Program, _: FunctionId, body: RegionId) -> bool {
        !source.walk_within(body).any(|(_, results)| {
            results
                .first()
                .is_some_and(|first| self.sites.contains_key(first))
        })
    }

    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { body, .. } = op {
            for (base, from) in self.before.remove(&body).unwrap_or_default() {
                let (from, more) = match from {
                    Some(from) => (Some(self.written[&from]), &base.0[from.0.len()..]),
                    None => (None, &base.0[..]),
                };
                let more = sum(rebuild, b, more).expect("a base adds a term");
                let address = added(b, from, more);
                self.written.insert(base, address);
            }
            return false;
        }
        let Some(site) = results.first().and_then(|first| self.sites.get(first)) else {
            return false;
        };
        let base = self.written[&site.base];
        let address = sum(rebuild, b, &site.rest).map_or(base, |rest| {
            b.binary_at(Class::Word, Binary::Add, base, rest)
        });
        let class = rebuild.source().class(results[0]);
        let address = b.convert(class, address);
        rebuild.stands_for(results[0], address);
        true
    }
}
