use super::*;

/// Edges need both block boundaries. The verifier also inspects every
/// instruction. Snapshots are appended in allocation order, one block at a time.
pub(super) struct States<R> {
    pub(super) locations: Vec<Location<R>>,
    pub(super) starts: Vec<Option<u32>>,
}

impl<R: Copy> States<R> {
    #[cfg(test)]
    pub(super) fn location(
        &self,
        liveness: &Liveness,
        point: Point,
        value: VReg,
    ) -> Option<Location<R>> {
        self.at(liveness, point.index())?.location(value)
    }

    pub(super) fn new(liveness: &Liveness) -> Self {
        // Release builds save placements only at block boundaries.
        let slots = liveness
            .blocks
            .iter()
            .map(|block| liveness.live(block.entry).len() + liveness.live(block.terminator).len())
            .sum();
        Self {
            locations: Vec::with_capacity(slots),
            starts: vec![None; liveness.points()],
        }
    }

    pub(super) fn at<'a>(&'a self, liveness: &'a Liveness, at: usize) -> Option<PointState<'a, R>> {
        let start = usize::try_from(self.starts[at]?).expect("u32 fits usize");
        let live = liveness.live_at(at);
        Some(PointState {
            live,
            locations: &self.locations[start..start + live.len()],
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct PointState<'a, R> {
    pub(super) live: LiveSet<'a>,
    pub(super) locations: &'a [Location<R>],
}

impl<R: Copy> PointState<'_, R> {
    pub(super) fn location(&self, value: VReg) -> Option<Location<R>> {
        Some(self.locations[self.live.position(value)?])
    }

    /// Iterates in ascending order of value.
    pub(super) fn values(&self) -> impl Iterator<Item = (VReg, Location<R>)> + '_ {
        self.live.iter().zip(self.locations.iter().copied())
    }
}
