use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Point(pub(super) u32);

impl Point {
    /// # Errors
    ///
    /// Returns an error when `index` is past four billion points.
    pub fn at(index: usize) -> Result<Self, String> {
        Ok(Self(
            u32::try_from(index).map_err(|_| "selected function has over 4G points")?,
        ))
    }

    /// # Panics
    ///
    /// Never panics on any machine whose pointers are at least 32 bits wide.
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

/// Liveness never crosses functions, so each is solved over its own values.
///
/// A point stores only its live values, so the cost does not depend on every
/// value at every point.
#[derive(Debug)]
pub struct Liveness {
    pub(super) live: Vec<VReg>,
    pub(super) at: Vec<LiveSpan>,
    pub(super) point_blocks: Vec<BlockId>,
    pub blocks: Vec<BlockPoints>,
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct LiveSpan {
    pub(super) start: u32,
    pub(super) end: u32,
}

pub(super) fn span(start: u32, end: u32) -> std::ops::Range<usize> {
    usize::try_from(start).expect("u32 fits usize")..usize::try_from(end).expect("u32 fits usize")
}

/// The values are in ascending order.
#[derive(Clone, Copy, Debug)]
pub(super) struct LiveSet<'a>(pub(super) &'a [VReg]);

impl LiveSet<'_> {
    pub(super) fn iter(&self) -> impl Iterator<Item = VReg> + '_ {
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

    /// # Panics
    ///
    /// Panics if `point` is past every block.
    #[must_use]
    pub fn block_at(&self, point: Point) -> BlockId {
        self.point_blocks[point.index()]
    }

    pub(super) fn build<R: Register>(code: &Code<R>, flow: &Flow) -> Result<Self, String> {
        let NumberedPoints { blocks, points } = number_points(code)?;
        // Each block occupies a consecutive run of points, in block order.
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
            let block = code.blocks[layout.block];
            live.start(values.into_iter());
            visit_terminator_values(code, block.terminator, |value| {
                live.insert(value);
            });
            liveness.at[layout.terminator.index()] = live.save(&mut liveness.live);
            for points in layout.instructions.iter().rev() {
                let inst = code.instructions[points.instruction];
                liveness.at[points.late.index()] = live.define(inst.result, &mut liveness.live);
                for &operand in &code.operands[inst.operands.range()] {
                    live.insert(operand);
                }
                liveness.at[points.early.index()] = live.save(&mut liveness.live);
            }
            for &param in &code.block_params[block.params.range()] {
                live.insert(param);
            }
            liveness.at[layout.entry.index()] = live.save(&mut liveness.live);
        }
        Ok(liveness)
    }
}

/// The backward walk often crosses a point without changing the live
/// values. Such points share one slice, already in program value order.
#[derive(Default)]
pub(super) struct LiveValues {
    pub(super) values: Vec<VReg>,
    pub(super) saved: Option<LiveSpan>,
}

impl LiveValues {
    pub(super) fn start(&mut self, values: impl Iterator<Item = VReg>) {
        self.values.clear();
        self.values.extend(values);
        self.saved = None;
    }

    pub(super) fn insert(&mut self, value: VReg) -> usize {
        match self.values.binary_search(&value) {
            Ok(at) => at,
            Err(at) => {
                self.values.insert(at, value);
                self.saved = None;
                at
            }
        }
    }

    pub(super) fn save(&mut self, entries: &mut Vec<VReg>) -> LiveSpan {
        *self.saved.get_or_insert_with(|| {
            let start = u32::try_from(entries.len()).expect("fewer than 4G live entries");
            entries.extend_from_slice(&self.values);
            let end = u32::try_from(entries.len()).expect("fewer than 4G live entries");
            LiveSpan { start, end }
        })
    }

    pub(super) fn define(&mut self, result: Option<VReg>, entries: &mut Vec<VReg>) -> LiveSpan {
        let Some(result) = result else {
            return self.save(entries);
        };
        let at = self.insert(result);
        let late = self.save(entries);
        self.values.remove(at);
        // Without its greatest value, a slice is the start of the one saved.
        self.saved = (at == self.values.len()).then(|| LiveSpan {
            end: late.end - 1,
            ..late
        });
        late
    }
}

pub(super) struct NumberedPoints {
    pub(super) blocks: Vec<BlockPoints>,
    pub(super) points: usize,
}

pub(super) fn number_points<R: Register>(code: &Code<R>) -> Result<NumberedPoints, String> {
    let mut seen = vec![false; code.instructions.len()];
    let mut cursor = 0;
    let mut blocks = Vec::with_capacity(code.blocks.len());
    for (id, block) in code.blocks.iter_enumerated() {
        let entry = Point::at(cursor)?;
        cursor += 1;
        let mut instructions = Vec::with_capacity(block.instructions.len());
        for &instruction in &code.order[block.instructions.range()] {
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
