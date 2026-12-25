//! Where the walk kept each value.

use super::liveness::LiveSet;
use super::{BlockId, Input, Liveness, Point, VReg};
use crate::Register;

/// Where the walk keeps a value. Which slot in memory is chosen after it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Spot<R> {
    Register(R),
    Memory,
}

/// Where each live value is at some points: in release builds the start and
/// end of each block, which is all the edges need, and in debug builds every
/// point, for [`verify`](super::verify).
pub(super) struct States<R> {
    /// The states in the order they were recorded, each in value order.
    spots: Vec<Spot<R>>,
    /// Where each recorded point's state starts.
    starts: Vec<Option<u32>>,
}

impl<R: Register> States<R> {
    pub(super) fn new(liveness: &Liveness) -> Self {
        let boundaries = liveness
            .blocks
            .iter()
            .map(|block| liveness.live(block.entry).len() + liveness.live(block.terminator).len())
            .sum();
        Self {
            spots: Vec::with_capacity(boundaries),
            starts: vec![None; liveness.points()],
        }
    }

    /// `spots` gives the place of each value live at `point`, in order.
    pub(super) fn record(&mut self, point: Point, spots: impl Iterator<Item = Spot<R>>) {
        let start = u32::try_from(self.spots.len()).expect("fewer than 4G live entries");
        self.starts[point.index()] = Some(start);
        self.spots.extend(spots);
    }

    /// The state at `point`, if it is recorded.
    pub(super) fn at<'a>(
        &'a self,
        liveness: &'a Liveness,
        point: Point,
    ) -> Option<PointState<'a, R>> {
        let start = usize::try_from(self.starts[point.index()]?).expect("u32 fits usize");
        let live = liveness.live(point);
        Some(PointState {
            live,
            spots: &self.spots[start..start + live.len()],
        })
    }

    pub(super) fn entering<'a>(
        &'a self,
        liveness: &'a Liveness,
        block: BlockId,
    ) -> PointState<'a, R> {
        let entry = liveness.blocks[block.index()].entry;
        self.at(liveness, entry).expect("an allocated block")
    }

    pub(super) fn leaving<'a>(
        &'a self,
        liveness: &'a Liveness,
        block: BlockId,
    ) -> PointState<'a, R> {
        let end = liveness.blocks[block.index()].terminator;
        self.at(liveness, end).expect("an allocated block")
    }

    /// The values that `target` receives from `from` other than as its
    /// parameters, in order.
    pub(super) fn carried<'a>(
        &'a self,
        input: Input<'a, R>,
        from: BlockId,
        target: BlockId,
    ) -> impl Iterator<Item = Carried<R>> + 'a {
        let params = input.code.params(target);
        let mut leaving = self.leaving(input.liveness, from).values();
        self.entering(input.liveness, target)
            .values()
            .filter(|(value, _)| !params.contains(value))
            .map(move |(value, to)| {
                let (_, from) = leaving
                    .find(|&(left, _)| left == value)
                    .expect("a value live into a block is live out of those before it");
                Carried { value, from, to }
            })
    }

    #[cfg(test)]
    pub(super) fn location(
        &self,
        liveness: &Liveness,
        point: Point,
        value: VReg,
    ) -> Option<Spot<R>> {
        self.at(liveness, point)?.spot(value)
    }
}

/// A value that lives through an edge, and where it is at either end.
#[derive(Clone, Copy, Debug)]
pub(super) struct Carried<R> {
    pub(super) value: VReg,
    pub(super) from: Spot<R>,
    pub(super) to: Spot<R>,
}

impl<R> Carried<R> {
    pub(super) const fn is_to_memory(&self) -> bool {
        matches!((&self.from, &self.to), (Spot::Register(_), Spot::Memory))
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct PointState<'a, R> {
    live: LiveSet<'a>,
    spots: &'a [Spot<R>],
}

impl<'a, R: Copy> PointState<'a, R> {
    pub(super) fn spot(&self, value: VReg) -> Option<Spot<R>> {
        Some(self.spots[self.live.position(value)?])
    }

    /// Iterates in ascending order of value.
    pub(super) fn values(self) -> impl Iterator<Item = (VReg, Spot<R>)> + use<'a, R> {
        self.live.iter().zip(self.spots.iter().copied())
    }
}
