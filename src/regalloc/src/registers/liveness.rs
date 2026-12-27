//! Computes which values are live at each point of the code.
//!
//! An instruction has two points. It reads its operands at the early point,
//! and its result is defined at the late point. A block also has a point at
//! its start and one at its terminator. So a block with a single instruction
//! has four points.

use super::{BlockId, Code, Flow, InstId, VReg};
use crate::Register;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Point(pub(super) u32);

impl Point {
    /// # Errors
    ///
    /// Returns an error when `index` doesn't fit in 32 bits.
    pub fn at(index: usize) -> Result<Self, String> {
        Ok(Self(
            u32::try_from(index).map_err(|_| "selected function has over 4G points")?,
        ))
    }

    /// # Panics
    ///
    /// Panics if a pointer is narrower than 32 bits.
    #[must_use]
    pub fn index(self) -> usize {
        usize::try_from(self.0).expect("an allocation point that fits")
    }
}

#[derive(Debug)]
pub struct InstPoints {
    pub instruction: InstId,
    pub early: Point,
    pub late: Point,
}

#[derive(Debug)]
pub struct BlockPoints {
    pub block: BlockId,
    pub entry: Point,
    pub instructions: Vec<InstPoints>,
    pub terminator: Point,
}

/// The live values of each point.
///
/// Consecutive points of a block share one slice of `live` if they have the
/// same live values.
#[derive(Debug)]
pub struct Liveness {
    live: Vec<VReg>,
    at: Vec<LiveSpan>,
    point_blocks: Vec<BlockId>,
    pub blocks: Vec<BlockPoints>,
}

#[derive(Clone, Copy, Debug, Default)]
struct LiveSpan {
    start: u32,
    end: u32,
}

pub(super) fn span(start: u32, end: u32) -> std::ops::Range<usize> {
    usize::try_from(start).expect("u32 fits usize")..usize::try_from(end).expect("u32 fits usize")
}

/// Live values in ascending order.
#[derive(Clone, Copy, Debug)]
pub(super) struct LiveSet<'a>(pub(super) &'a [VReg]);

impl<'a> LiveSet<'a> {
    pub(super) fn iter(self) -> impl Iterator<Item = VReg> + use<'a> {
        self.0.iter().copied()
    }

    pub(super) fn contains(&self, value: VReg) -> bool {
        self.0.binary_search(&value).is_ok()
    }

    pub(super) fn position(&self, value: VReg) -> Option<usize> {
        self.0.binary_search(&value).ok()
    }

    pub(super) const fn len(&self) -> usize {
        self.0.len()
    }
}

impl Liveness {
    pub(super) fn live(&self, point: Point) -> LiveSet<'_> {
        self.live_at(point.index())
    }

    pub(super) fn live_at(&self, at: usize) -> LiveSet<'_> {
        let LiveSpan { start, end } = self.at[at];
        LiveSet(&self.live[span(start, end)])
    }

    pub(super) const fn points(&self) -> usize {
        self.at.len()
    }

    /// The block that contains `point`.
    ///
    /// # Panics
    ///
    /// Panics if `point` is after the last block.
    #[must_use]
    pub fn block_at(&self, point: Point) -> BlockId {
        self.point_blocks[point.index()]
    }

    pub(super) fn build<R: Register>(code: &Code<R>, flow: &Flow) -> Result<Self, String> {
        let NumberedPoints { blocks, points } = number_points(code)?;
        // A block's points are consecutive, and the blocks are in order.
        let mut point_blocks = Vec::with_capacity(points);
        for layout in &blocks {
            point_blocks.resize(layout.terminator.index() + 1, layout.block);
        }
        let mut liveness = Self {
            live: Vec::new(),
            at: vec![LiveSpan::default(); points],
            point_blocks,
            blocks,
        };
        let live_out = flow.live_out(code);
        let mut live = LiveValues::default();
        for (layout, values) in liveness.blocks.iter().zip(live_out) {
            live.start(values);
            for value in code.read_at_end(layout.block) {
                live.insert(value);
            }
            liveness.at[layout.terminator.index()] = live.save(&mut liveness.live);
            for points in layout.instructions.iter().rev() {
                let inst = code.instructions[points.instruction];
                liveness.at[points.late.index()] = live.define(inst.result, &mut liveness.live);
                for &operand in code.reads(&inst) {
                    live.insert(operand);
                }
                liveness.at[points.early.index()] = live.save(&mut liveness.live);
            }
            for &param in code.params(layout.block) {
                live.insert(param);
            }
            liveness.at[layout.entry.index()] = live.save(&mut liveness.live);
        }
        liveness.verify_written(code, flow)?;
        Ok(liveness)
    }

    /// Rejects code that reads a value before it is defined. Such a value is
    /// live at the start of the function, or at the start of the block that
    /// defines it. Only parameters may be live there.
    fn verify_written<R: Register>(&self, code: &Code<R>, flow: &Flow) -> Result<(), String> {
        let mut is_entry = vec![false; code.blocks.len()];
        for function in &code.functions {
            is_entry[function.entry.index()] = true;
        }
        for layout in &self.blocks {
            let early = self.live(layout.entry).iter().find(|value| {
                (is_entry[layout.block.index()] || flow.is_written_in(*value, layout.block))
                    && !code.params(layout.block).contains(value)
            });
            if let Some(value) = early {
                return Err(format!("v{} is read before it is written", value.index()));
            }
        }
        Ok(())
    }
}

/// The live values at the current point of a backward walk. `saved` is the
/// slice that contains them, if they haven't changed since they were saved.
#[derive(Default)]
struct LiveValues {
    values: Vec<VReg>,
    saved: Option<LiveSpan>,
}

impl LiveValues {
    fn start(&mut self, values: Vec<VReg>) {
        if values.is_empty() {
            self.values.clear();
        } else {
            self.values = values;
        }
        self.saved = None;
    }

    fn insert(&mut self, value: VReg) -> usize {
        // Results are usually numbered after their live operands.
        if self.values.last().is_none_or(|&last| last < value) {
            self.values.push(value);
            self.saved = None;
            return self.values.len() - 1;
        }
        match self.values.binary_search(&value) {
            Ok(at) => at,
            Err(at) => {
                self.values.insert(at, value);
                self.saved = None;
                at
            }
        }
    }

    fn save(&mut self, entries: &mut Vec<VReg>) -> LiveSpan {
        *self.saved.get_or_insert_with(|| {
            let start = u32::try_from(entries.len()).expect("fewer than 4G live entries");
            entries.extend_from_slice(&self.values);
            let end = u32::try_from(entries.len()).expect("fewer than 4G live entries");
            LiveSpan { start, end }
        })
    }

    fn define(&mut self, result: Option<VReg>, entries: &mut Vec<VReg>) -> LiveSpan {
        let Some(result) = result else {
            return self.save(entries);
        };
        let at = self.insert(result);
        let late = self.save(entries);
        self.values.remove(at);
        // If the result was the greatest value, the rest are a prefix of the
        // slice that was just saved.
        self.saved = (at == self.values.len()).then(|| LiveSpan {
            end: late.end - 1,
            ..late
        });
        late
    }
}

struct NumberedPoints {
    blocks: Vec<BlockPoints>,
    points: usize,
}

fn number_points<R: Register>(code: &Code<R>) -> Result<NumberedPoints, String> {
    let mut seen = vec![false; code.instructions.len()];
    let mut cursor = 0;
    let mut blocks = Vec::with_capacity(code.blocks.len());
    for id in code.blocks.ids() {
        let instructions_in = code.instructions_in(id);
        let entry = Point::at(cursor)?;
        cursor += 1;
        let mut instructions = Vec::with_capacity(instructions_in.len());
        for &instruction in instructions_in {
            seen[instruction.index()] = true;
            let early = Point::at(cursor)?;
            let late = Point::at(cursor + 1)?;
            cursor += 2;
            instructions.push(InstPoints {
                instruction,
                early,
                late,
            });
        }
        let terminator = Point::at(cursor)?;
        cursor += 1;
        blocks.push(BlockPoints {
            block: id,
            entry,
            instructions,
            terminator,
        });
    }
    if let Some(at) = seen.iter().position(|&present| !present) {
        return Err(format!("instruction i{at} belongs to no block"));
    }
    Ok(NumberedPoints {
        blocks,
        points: cursor,
    })
}

#[cfg(test)]
mod tests {
    use super::super::tests::{defines_then_reads, under_pressure};
    use super::*;

    #[test]
    fn unchanged_live_values_share_storage_until_a_definition_or_last_use() {
        let code = defines_then_reads(1, &[0, 0]);
        let live = Liveness::build(&code, &Flow::new(&code)).unwrap();
        let points = &live.blocks[0].instructions;
        let span = |point: Point| live.at[point.index()];
        let defined = span(points[0].late);
        assert_eq!(defined.start, span(points[1].early).start);
        assert_eq!(defined.start, span(points[2].early).start);
        assert_eq!(live.live(points[2].late).len(), 0);
        assert_eq!(live.live, [VReg::at(0)]);
    }

    #[test]
    fn values_defined_in_order_share_one_slice() {
        let code = under_pressure(8);
        let live = Liveness::build(&code, &Flow::new(&code)).unwrap();
        // Each of the eight reads ends one value. The definitions add none.
        assert_eq!(live.live.len(), (1..=8).sum());
        for (at, points) in live.blocks[0].instructions[..8].iter().enumerate() {
            let defined: Vec<_> = live.live(points.late).iter().collect();
            assert_eq!(defined, (0..=at).map(VReg::at).collect::<Vec<_>>());
        }
    }
}
