//! Elide a copy whose holder lives outside a loop and whose uses stay inside.

use std::collections::{BTreeMap, BTreeSet};

use crate::ir::ownership::Addresses;
use crate::ir::{Class, Exit, Op, Program, RegionId, ValueId};

use super::{Readers, byte, keeps_slot};

pub(super) fn loans(
    program: &Program,
    copies: &BTreeMap<ValueId, ValueId>,
    readers: &Readers,
) -> BTreeSet<ValueId> {
    let index = Regions::of(program);
    let addresses = Addresses::of(program);
    let immortal = crate::ir::legalize::immortal(program);
    let mut borrowed = BTreeSet::new();
    for (&copy, &address) in copies {
        let Some(body) = index.loop_containing(index.defined[copy.index()]) else {
            continue;
        };
        let Some(holder) = addresses.holder(address) else {
            continue;
        };
        let carried = program
            .values(program.region(body).params)
            .iter()
            .position(|&param| param == holder);
        if carried.is_none() && index.within(index.defined[holder.index()], body) {
            continue;
        }
        if !kept_in(program, body, holder, carried) {
            continue;
        }
        let read = Read {
            program,
            readers,
            index: &index,
            immortal: &immortal,
            body,
        };
        if let Some(aliases) = read.follows(copy) {
            borrowed.extend(aliases);
        }
    }
    borrowed
}

struct Regions {
    defined: Vec<RegionId>,
    parent: Vec<Option<Parent>>,
}

#[derive(Clone, Copy)]
struct Parent {
    region: RegionId,
    kind: ParentKind,
}

#[derive(Clone, Copy)]
enum ParentKind {
    Branch([RegionId; 2], usize),
    Loop,
}

impl Regions {
    fn of(program: &Program) -> Self {
        let mut defined = vec![RegionId::at(0); program.values_count()];
        let mut parent = vec![None; program.regions.len()];
        for (region, body) in program.regions.iter_enumerated() {
            for value in program.values(body.params) {
                defined[value.index()] = region;
            }
            for (index, (op, results)) in program.walk(region).enumerate() {
                for result in results {
                    defined[result.index()] = region;
                }
                match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => {
                        let arms = [then_region, else_region];
                        for arm in arms {
                            parent[arm.index()] = Some(Parent {
                                region,
                                kind: ParentKind::Branch(arms, index),
                            });
                        }
                    }
                    Op::Loop { body, .. } => {
                        parent[body.index()] = Some(Parent {
                            region,
                            kind: ParentKind::Loop,
                        });
                    }
                    _ => (),
                }
            }
        }
        Self { defined, parent }
    }

    fn loop_containing(&self, mut region: RegionId) -> Option<RegionId> {
        while let Some(parent) = self.parent[region.index()] {
            if matches!(parent.kind, ParentKind::Loop) {
                return Some(region);
            }
            region = parent.region;
        }
        None
    }

    fn within(&self, mut region: RegionId, body: RegionId) -> bool {
        while region != body {
            let Some(parent) = self.parent[region.index()] else {
                return false;
            };
            region = parent.region;
        }
        true
    }
}

/// The holder has a claim from outside the loop or from the preceding
/// turn. The loop may carry the holder unchanged and read it before then.
fn kept_in(program: &Program, region: RegionId, holder: ValueId, carried: Option<usize>) -> bool {
    keeps_slot(program, region, holder, carried)
        && program.walk(region).all(|(op, _)| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                !program.operands(op).any(|operand| operand == holder)
                    && kept_in(program, then_region, holder, carried)
                    && kept_in(program, else_region, holder, carried)
            }
            Op::Loop { body, .. } => {
                !program.operands(op).any(|operand| operand == holder)
                    && kept_in(program, body, holder, None)
            }
            Op::BufferField { buffer, .. } | Op::BufferAt { buffer, .. } if buffer == holder => {
                true
            }
            Op::CellField { cell, .. } | Op::CellTag { cell } if cell == holder => true,
            Op::Keep { .. } => true,
            _ => !program.operands(op).any(|operand| operand == holder),
        })
}

struct Read<'a> {
    program: &'a Program,
    readers: &'a Readers,
    index: &'a Regions,
    immortal: &'a [bool],
    body: RegionId,
}

impl Read<'_> {
    fn follows(&self, copy: ValueId) -> Option<BTreeSet<ValueId>> {
        let mut aliases = BTreeSet::from([copy]);
        loop {
            let mut next = BTreeSet::new();
            self.check(self.body, &aliases, &mut next)?;
            let before = aliases.len();
            aliases.extend(next);
            if aliases.len() == before {
                return Some(aliases);
            }
        }
    }

    fn check(
        &self,
        region: RegionId,
        aliases: &BTreeSet<ValueId>,
        next: &mut BTreeSet<ValueId>,
    ) -> Option<()> {
        for (op, _) in self.program.walk(region) {
            if self
                .program
                .operands(op)
                .any(|value| aliases.contains(&value))
                && !self.read_only(*op, aliases)
            {
                return None;
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.check(then_region, aliases, next)?;
                    self.check(else_region, aliases, next)?;
                }
                Op::Loop { body, .. } => self.check(body, aliases, next)?,
                _ => (),
            }
        }
        for (place, value) in self.program.outgoing(region).iter().enumerate() {
            if aliases.contains(value) {
                next.insert(self.joined(region, place, aliases)?);
            }
        }
        Some(())
    }

    fn read_only(&self, op: Op, aliases: &BTreeSet<ValueId>) -> bool {
        let p = self.program;
        match op {
            Op::Claim { .. } | Op::Release { .. } | Op::Keep { .. } => true,
            Op::BufferField { buffer, shape, .. } => aliases.contains(&buffer) && byte(p, shape),
            Op::BufferDifference { shape, .. }
            | Op::BufferConcat { shape, .. }
            | Op::BufferExtend { shape, .. } => byte(p, shape),
            Op::Call { function, args } => p
                .values(args)
                .iter()
                .enumerate()
                .all(|(at, arg)| !aliases.contains(arg) || self.readers.reads(function, at)),
            _ => false,
        }
    }

    fn joined(
        &self,
        region: RegionId,
        place: usize,
        aliases: &BTreeSet<ValueId>,
    ) -> Option<ValueId> {
        let p = self.program;
        if p.region(region).terminator?.exit != Exit::Yield {
            return None;
        }
        let Parent {
            region: outer,
            kind: ParentKind::Branch(arms, index),
        } = self.index.parent[region.index()]?
        else {
            return None;
        };
        if !self.index.within(outer, self.body) {
            return None;
        }
        let (_, results) = p.walk(outer).nth(index)?;
        let result = *results.get(place)?;
        if !matches!(p.class(result), Class::Buffer(_)) {
            return None;
        }
        let yielded = |arm| {
            p.region(arm)
                .terminator
                .filter(|term| term.exit == Exit::Yield)
        };
        for term in arms.into_iter().filter_map(yielded) {
            let input = *p.values(term.values).get(place)?;
            if !aliases.contains(&input) && !self.immortal[input.index()] {
                return None;
            }
        }
        Some(result)
    }
}
