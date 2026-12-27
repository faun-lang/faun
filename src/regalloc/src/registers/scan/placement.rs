//! Tracks where each value is during the scan.

use super::super::states::Spot;
use super::super::{Point, VReg};
use super::Shift;
use crate::{RegSet, Register};

pub(super) struct Placement<R> {
    spots: Vec<Option<Spot<R>>>,
    occupants: [Option<VReg>; 64],
    occupied: RegSet,
    /// The moves since the last recorded point, with the place each value
    /// came from. Giving a new value its first place isn't a move.
    moved: Vec<Moved<R>>,
    /// The parameter that each register contains when the function is called.
    arrived: [Option<VReg>; 64],
    /// The registers that this function has written so far. A parameter that
    /// stays in its register doesn't count.
    written: RegSet,
}

struct Moved<R> {
    value: VReg,
    from: Spot<R>,
}

impl<R: Register> Placement<R> {
    pub(super) fn new(values: usize) -> Self {
        Self {
            spots: vec![None; values],
            occupants: [None; 64],
            occupied: RegSet::EMPTY,
            moved: Vec::new(),
            arrived: [None; 64],
            written: RegSet::EMPTY,
        }
    }

    /// Starts a new function. `arriving` gives the register of each parameter
    /// that is passed in one.
    pub(super) fn enter_function(&mut self, arriving: impl Iterator<Item = (R, VReg)>) {
        self.written = RegSet::EMPTY;
        self.arrived = [None; 64];
        for (reg, param) in arriving {
            self.arrived[usize::from(reg.number())] = Some(param);
        }
    }

    pub(super) const fn occupied(&self) -> RegSet {
        self.occupied
    }

    pub(super) const fn written(&self) -> RegSet {
        self.written
    }

    pub(super) fn get(&self, value: VReg) -> Option<Spot<R>> {
        self.spots[value.index()]
    }

    /// The register that contains `value`. Returns `None` if it is in memory
    /// or has no place.
    pub(super) fn register(&self, value: VReg) -> Option<R> {
        match self.get(value) {
            Some(Spot::Register(reg)) => Some(reg),
            Some(Spot::Memory) | None => None,
        }
    }

    pub(super) fn is_in_memory(&self, value: VReg) -> bool {
        matches!(self.get(value), Some(Spot::Memory))
    }

    pub(super) fn occupant(&self, reg: R) -> Option<VReg> {
        self.occupants[usize::from(reg.number())]
    }

    pub(super) fn remove(&mut self, value: VReg) {
        if let Some(Spot::Register(reg)) = self.spots[value.index()].take() {
            self.occupants[usize::from(reg.number())] = None;
            self.occupied.remove(reg);
        }
    }

    /// Moves `value` to `spot`. If that is a register, it must be free.
    pub(super) fn set(&mut self, value: VReg, spot: Spot<R>) {
        if let Some(from) = self.get(value) {
            if from == spot {
                return;
            }
            self.moved.push(Moved { value, from });
            self.remove(value);
        }
        if let Spot::Register(reg) = spot {
            debug_assert!(self.occupant(reg).is_none(), "{reg:?} is taken");
            let at = usize::from(reg.number());
            self.occupants[at] = Some(value);
            self.occupied.insert(reg);
            if self.arrived[at] != Some(value) {
                self.written.insert(reg);
            }
        }
        self.spots[value.index()] = Some(spot);
    }

    /// Drops the moves so far. The scan calls this at the start of a block,
    /// where the incoming edges put each value in its place.
    pub(super) fn forget_moves(&mut self) {
        self.moved.clear();
    }

    /// Appends the moves since the last point to `shifts`, sorted by value.
    /// If a value moved several times, this combines them into one move from
    /// its first place to its last.
    pub(super) fn take_shifts(&mut self, at: Point, shifts: &mut Vec<Shift<R>>) {
        if self.moved.is_empty() {
            return;
        }
        if self.moved.len() > 1 {
            self.moved.sort_by_key(|moved| moved.value);
            self.moved.dedup_by_key(|moved| moved.value);
        }
        for Moved { value, from } in self.moved.drain(..) {
            let to = self.spots[value.index()].expect("a moved value is live");
            if from != to {
                shifts.push(Shift {
                    value,
                    at,
                    from,
                    to,
                });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::tests::Two;
    use super::*;

    #[test]
    fn moves_at_one_point_use_only_the_first_source_and_final_destination() {
        let mut placement = Placement::new(2);
        let (a, b) = (Spot::Register(Two::A), Spot::Register(Two::B));
        let (x, y) = (VReg::at(0), VReg::at(1));
        placement.set(x, a);
        placement.set(y, b);
        placement.set(y, Spot::Memory);
        placement.set(x, b);
        placement.set(y, a);
        let mut shifts = Vec::new();
        placement.take_shifts(Point(1), &mut shifts);
        let moved = |shift: &Shift<Two>| (shift.value, shift.at, shift.from, shift.to);
        assert_eq!(
            shifts.iter().map(moved).collect::<Vec<_>>(),
            [(x, Point(1), a, b), (y, Point(1), b, a)]
        );
        placement.set(x, Spot::Memory);
        placement.set(x, b);
        shifts.clear();
        placement.take_shifts(Point(2), &mut shifts);
        assert!(shifts.is_empty());
    }
}
