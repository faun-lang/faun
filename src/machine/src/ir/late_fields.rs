//! Read a field of an element only on the paths that use it.
//!
//! A match on what a list holds reads every field at once, and then each
//! arm uses some. The fields of a tagged union share their places, so
//! several arms can use one that others do not.
//!
//! ```text
//! x = field 1 of e                      if kind == circle:
//! if kind == circle:                      x = field 1 of e
//!   ... x ...                             ... x ...
//! else if kind == square:               else if kind == square:
//!   ... x ...                             x = field 1 of e
//! else:                                   ... x ...
//!   ...                                 else:
//!                                         ...
//! ```
//!
//! Each path still reads the field once at most. The read stays ahead of
//! anything that takes the buffer, which could otherwise not be updated in
//! place, and out of loops. A field packed into a word with others stays
//! where it is, as they are read together.

use super::packing::Packed;
use super::reuse::regions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Op, Program, RegionId, Terminator, ValueId};

/// The most arms one read is written in.
const COPIES: usize = 4;

/// `source` with each such read moved, where some path then does without it.
pub(super) fn late_fields(source: &Program, word_bits: u16) -> Option<Program> {
    let mut reads = Reads {
        source,
        word_bits,
        parents: vec![None; source.regions.len()],
        readers: vec![Vec::new(); source.values_count()],
        takers: vec![Vec::new(); source.values_count()],
    };
    for body in source.bodies() {
        reads.note(body);
    }
    let mut moved = Moved {
        fields: vec![false; source.values_count()],
        arms: vec![Vec::new(); source.regions.len()],
        opened: None,
    };
    for body in source.bodies() {
        reads.visit(body, &mut moved);
    }
    moved
        .fields
        .contains(&true)
        .then(|| rewrite::rebuild(source, &mut moved))
}

/// An instruction, or the end of a region as the place after its last.
#[derive(Clone, Copy)]
struct Place {
    region: RegionId,
    at: usize,
}

struct Reads<'a> {
    source: &'a Program,
    word_bits: u16,
    /// The branch or loop each region belongs to.
    parents: Vec<Option<Place>>,
    readers: Vec<Vec<Place>>,
    /// Those of a buffer's readers that do more than read a field.
    takers: Vec<Vec<Place>>,
}

/// The arms that read a field, and whether a path reaches none of them.
#[derive(Default)]
struct Paths {
    arms: Vec<RegionId>,
    skipped: bool,
}

impl Reads<'_> {
    fn note(&mut self, region: RegionId) {
        let source = self.source;
        let ops = source.region(region).ops.range();
        for at in ops.clone() {
            let (op, place) = (&source.ops[at], Place { region, at });
            for value in source.operands(op) {
                self.readers[value.index()].push(place);
                if !matches!(op, Op::BufferField { .. }) {
                    self.takers[value.index()].push(place);
                }
            }
            for inner in regions(op) {
                self.parents[inner.index()] = Some(place);
                self.note(inner);
            }
        }
        if let Some(exit) = source.region(region).terminator {
            let end = Place {
                region,
                at: ops.end,
            };
            for &value in source.values(exit.values) {
                self.readers[value.index()].push(end);
                self.takers[value.index()].push(end);
            }
        }
    }

    fn visit(&mut self, region: RegionId, moved: &mut Moved) {
        let source = self.source;
        for at in source.region(region).ops.range().rev() {
            let op = source.ops[at];
            for inner in regions(&op) {
                self.visit(inner, moved);
            }
            let &[field] = source.values(source.results[at]) else {
                continue;
            };
            let Some(arms) = self.arms_reading(Place { region, at }, field) else {
                continue;
            };
            moved.fields[field.index()] = true;
            for arm in arms {
                moved.arms[arm.index()].push(at);
            }
        }
    }

    /// The arms to read `field` in instead of at `place`.
    fn arms_reading(&self, place: Place, field: ValueId) -> Option<Vec<RegionId>> {
        let Op::BufferField {
            buffer,
            index,
            shape,
            ..
        } = self.source.ops[place.at]
        else {
            return None;
        };
        let readers = &self.readers[field.index()];
        if readers.iter().any(|reader| reader.region == place.region) {
            return None;
        }
        let mut paths = Paths::default();
        self.follow(place.region, place.at + 1, readers, buffer, &mut paths);
        if !paths.skipped || paths.arms.len() > COPIES || paths.arms.contains(&place.region) {
            return None;
        }
        let index = usize::try_from(index).expect("checked leaf index");
        let leaf = Packed::of(self.source.shaped(shape), self.word_bits).leaves[index];
        (leaf.shift == 0 && leaf.mask.is_none()).then_some(paths.arms)
    }

    /// Find where in `region`, from `start` on, `readers` need the field.
    fn follow(
        &self,
        region: RegionId,
        start: usize,
        readers: &[Place],
        buffer: ValueId,
        paths: &mut Paths,
    ) {
        let Some(&first) = readers.first() else {
            paths.skipped = true;
            return;
        };
        let branch = self.within(region, first);
        // A branch's own condition is read before it.
        let is_alone = (readers.iter())
            .all(|&reader| reader.region != region && self.within(region, reader) == branch);
        let is_taken = (self.takers[buffer.index()].iter())
            .filter_map(|&taker| self.within(region, taker))
            .any(|at| (start..branch.unwrap_or(start)).contains(&at));
        let arms = branch.and_then(|at| match self.source.ops.get(at) {
            Some(&Op::If {
                then_region,
                else_region,
                ..
            }) => Some([then_region, else_region]),
            _ => None,
        });
        let Some(arms) = arms.filter(|_| is_alone && !is_taken) else {
            paths.arms.push(region);
            return;
        };
        for arm in arms {
            let inside: Vec<_> = (readers.iter().copied())
                .filter(|&reader| self.within(arm, reader).is_some())
                .collect();
            self.follow(arm, 0, &inside, buffer, paths);
        }
    }

    /// The instruction of `region` that is or holds `place`.
    fn within(&self, region: RegionId, place: Place) -> Option<usize> {
        std::iter::successors(Some(place), |place| self.parents[place.region.index()])
            .find(|place| place.region == region)
            .map(|place| place.at)
    }
}

/// Which fields move, and to where.
struct Moved {
    fields: Vec<bool>,
    /// The reads each region starts with, the last of them first.
    arms: Vec<Vec<usize>>,
    /// A region whose reads are still to be written.
    opened: Option<RegionId>,
}

impl Moved {
    fn write(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder) {
        let source = rebuild.source();
        if let Some(region) = self.opened.take() {
            for at in std::mem::take(&mut self.arms[region.index()])
                .into_iter()
                .rev()
            {
                rebuild.copy(b, source.ops[at], source.values(source.results[at]), self);
            }
        }
    }
}

impl Pass for Moved {
    fn region(&mut self, region: RegionId) {
        self.opened = Some(region);
    }

    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _: Op, results: &[ValueId]) -> bool {
        self.write(rebuild, b);
        results.iter().any(|field| self.fields[field.index()])
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _: Terminator) -> bool {
        self.write(rebuild, b);
        false
    }
}
