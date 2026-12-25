//! Where each value is read last in a region.
//!
//! An instruction reads what the regions it holds read. Working that out
//! for each region from the instructions in it would read an instruction
//! once for every region around it, so [`Readings`] writes down what the
//! whole program reads, once and in order. What an instruction reads is then
//! a run of that list, and so is what a region reads.

use std::cell::RefCell;

use rustc_hash::FxHashMap as HashMap;

use super::ownership::Addresses;
use super::{Function, Op, Program, RegionId, ValueId};

/// A value read at a place in the order of the program.
#[derive(Clone, Copy)]
struct Reading {
    at: usize,
    /// The region whose exit reads an address in the value, which counts as
    /// a reading of the value everywhere but in that region.
    leaves: Option<RegionId>,
}

/// What a program reads, in the order of its instructions, each followed by
/// what the regions it holds read and leave with.
pub(super) struct Readings {
    values: Vec<ValueId>,
    /// Where each instruction's readings start and end, by its place in the
    /// program.
    spans: Vec<(usize, usize)>,
    /// Where each region's readings start, and where its exit's do.
    regions: Vec<(usize, usize)>,
    /// The readings of each value in order, value after value. The reading of
    /// an address taken in a buffer reads the buffer too.
    by_value: Vec<Reading>,
    /// Where each value's readings start.
    starts: Vec<usize>,
}

impl Readings {
    pub(super) fn of(source: &Program, addresses: &Addresses) -> Self {
        let mut walk = Walk {
            source,
            addresses,
            values: Vec::new(),
            spans: vec![(0, 0); source.ops.len()],
            regions: vec![(0, 0); source.regions.len()],
            found: Vec::new(),
        };
        for body in source.functions().iter().filter_map(Function::body) {
            walk.region(body);
        }
        let Walk {
            values,
            spans,
            regions,
            found,
            ..
        } = walk;
        let (by_value, starts) = by_value(&found, source.values_count());
        Self {
            values,
            spans,
            regions,
            by_value,
            starts,
        }
    }

    pub(super) fn liveness(&self, source: &Program, region: RegionId) -> Liveness<'_> {
        Liveness {
            readings: self,
            region,
            spans: &self.spans[source.regions[region].ops.range()],
            end: self.regions[region.index()].1 + source.outgoing(region).len(),
            last: RefCell::default(),
        }
    }
}

/// The readings `found`, value after value, and where each value's start.
/// Each value's are already in order, so counting them sorts them.
fn by_value(found: &[(ValueId, Reading)], values: usize) -> (Vec<Reading>, Vec<usize>) {
    let mut starts = vec![0; values + 1];
    for (value, _) in found {
        starts[value.index() + 1] += 1;
    }
    for at in 1..starts.len() {
        starts[at] += starts[at - 1];
    }
    let mut next = starts.clone();
    let nothing = Reading {
        at: 0,
        leaves: None,
    };
    let mut sorted = vec![nothing; found.len()];
    for &(value, reading) in found {
        let place = &mut next[value.index()];
        sorted[*place] = reading;
        *place += 1;
    }
    (sorted, starts)
}

struct Walk<'a> {
    source: &'a Program,
    addresses: &'a Addresses,
    values: Vec<ValueId>,
    spans: Vec<(usize, usize)>,
    regions: Vec<(usize, usize)>,
    found: Vec<(ValueId, Reading)>,
}

impl Walk<'_> {
    fn region(&mut self, region: RegionId) {
        let source = self.source;
        let first = self.values.len();
        for at in source.regions[region].ops.range() {
            let start = self.values.len();
            let op = &source.ops[at];
            for value in source.operands(op) {
                self.read(value, None);
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(then_region);
                    self.region(else_region);
                }
                Op::Loop { body, .. } => self.region(body),
                _ => {}
            }
            self.spans[at] = (start, self.values.len());
        }
        self.regions[region.index()] = (first, self.values.len());
        for &value in source.outgoing(region) {
            self.read(value, Some(region));
        }
    }

    fn read(&mut self, value: ValueId, leaves: Option<RegionId>) {
        let at = self.values.len();
        self.values.push(value);
        self.found.push((value, Reading { at, leaves: None }));
        if let Some(buffer) = self.addresses.holder(value) {
            self.found.push((buffer, Reading { at, leaves }));
        }
    }
}

/// Where each value is read in one region: by which instruction last, with
/// the region's exit counted as the position after its last instruction,
/// and what each instruction reads.
pub(super) struct Liveness<'a> {
    readings: &'a Readings,
    region: RegionId,
    /// Those of the region's instructions.
    spans: &'a [(usize, usize)],
    /// Where the region's readings end.
    end: usize,
    /// The answers of [`Self::last`] so far.
    last: RefCell<HashMap<ValueId, Option<usize>>>,
}

impl Liveness<'_> {
    /// Whether nothing at or after position `at` reads `value`; `None` asks
    /// about the region's entry, before its first instruction.
    pub(super) fn dead(&self, value: ValueId, at: Option<usize>) -> bool {
        match (self.last(value), at) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(last), Some(at)) => last <= at,
        }
    }

    /// The place of the last reading of `value`: the region's exit where it
    /// leaves with it, and none where nothing reads it.
    pub(super) fn last(&self, value: ValueId) -> Option<usize> {
        let mut known = self.last.borrow_mut();
        *known.entry(value).or_insert_with(|| self.find_last(value))
    }

    fn find_last(&self, value: ValueId) -> Option<usize> {
        let Readings {
            regions,
            by_value,
            starts,
            ..
        } = self.readings;
        let (first, exit) = regions[self.region.index()];
        let readings = &by_value[starts[value.index()]..starts[value.index() + 1]];
        let before = readings.partition_point(|reading| reading.at < self.end);
        let last = readings[..before]
            .iter()
            .rev()
            .find(|reading| reading.leaves != Some(self.region))?
            .at;
        // Of instructions starting at one place, only the last reads there.
        (last >= first).then(|| {
            if last >= exit {
                self.spans.len()
            } else {
                self.spans.partition_point(|&(start, _)| start <= last) - 1
            }
        })
    }

    /// The instruction reading `value` last and nowhere else in itself, where
    /// that is not the region's exit.
    pub(super) fn last_single_use(&self, value: ValueId) -> Option<usize> {
        let last = self.last(value)?;
        (last < self.spans.len() && self.times(value, last) == 1).then_some(last)
    }

    /// Whether instruction `at` is the last use of `value` and reads it
    /// exactly `times` times, each a use that takes a claim: one of them may
    /// then take its own, and the rest new ones, leaving nothing else in
    /// that instruction reading a released value.
    pub(super) fn last_times(&self, value: ValueId, at: usize, times: usize) -> bool {
        self.last(value) == Some(at) && self.times(value, at) == times
    }

    /// How many times instruction `at` reads `value`.
    fn times(&self, value: ValueId, at: usize) -> usize {
        let (start, end) = self.spans[at];
        let read = self.readings.values[start..end].iter();
        read.filter(|&&read| read == value).count()
    }
}
