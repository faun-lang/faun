use super::*;

/// Locations between consecutive points. Only a move of an existing
/// value can cause a transition.
pub(super) struct Placement<R> {
    pub(super) locations: Vec<Option<Location<R>>>,
    pub(super) occupants: [Option<VReg>; 64],
    pub(super) occupied: RegSet,
    pub(super) changes: Vec<(VReg, Location<R>)>,
    /// The parameter each register holds as the function starts.
    pub(super) arrived: [Option<VReg>; 64],
    /// The registers that have held anything else since.
    pub(super) written: RegSet,
}

impl<R: Register> Placement<R> {
    pub(super) fn new(values: usize) -> Self {
        Self {
            locations: vec![None; values],
            occupants: [None; 64],
            occupied: RegSet::EMPTY,
            changes: Vec::new(),
            arrived: [None; 64],
            written: RegSet::EMPTY,
        }
    }

    pub(super) fn get(&self, value: VReg) -> Option<Location<R>> {
        self.locations[value.index()]
    }

    pub(super) fn remove(&mut self, value: VReg) {
        if let Some(Location::Register(reg)) = self.locations[value.index()].take() {
            self.occupants[usize::from(reg.number())] = None;
            self.occupied.remove(reg);
        }
    }

    /// The register's previous occupant must already have left `location`.
    pub(super) fn set(&mut self, value: VReg, location: Location<R>) {
        if let Some(from) = self.get(value) {
            if from == location {
                return;
            }
            self.changes.push((value, from));
            self.remove(value);
        }
        if let Location::Register(reg) = location {
            debug_assert!(self.occupant(reg).is_none());
            let at = usize::from(reg.number());
            self.occupants[at] = Some(value);
            self.occupied.insert(reg);
            if self.arrived[at] != Some(value) {
                self.written.insert(reg);
            }
        }
        self.locations[value.index()] = Some(location);
    }

    pub(super) fn occupant(&self, reg: R) -> Option<VReg> {
        self.occupants[usize::from(reg.number())]
    }

    pub(super) fn transitions(&mut self, at: Point, out: &mut Vec<Transition<R>>) {
        // A value may move several times while satisfying constraints.
        // Keep its first source and its final destination, in value order.
        self.changes.sort_by_key(|&(value, _)| value);
        self.changes.dedup_by_key(|(value, _)| *value);
        for (value, from) in self.changes.drain(..) {
            let to = self.locations[value.index()].expect("a moved value is live");
            if from != to {
                out.push(Transition {
                    value,
                    at,
                    from,
                    to,
                });
            }
        }
    }
}
