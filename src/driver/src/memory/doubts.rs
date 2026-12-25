//! Records operations that may belong to one of several definitions.
//!
//! A pass can lose the place of an operation. The operation then has the place
//! of the expression around it, or none. If a definition was inlined in that
//! expression, the operation may be part of the definition. The report then
//! can't say that the definition uses no storage.

use std::collections::HashMap;

use barb::places::{Place, Places};
use faun_machine::ir::{ActionKind, Report, StorageSite};

use super::Body;
use super::uses::{Use, Uses};

type Placed = HashMap<(usize, Option<Place>), Use>;

#[derive(Default)]
pub(super) struct Doubts {
    /// The operations at each expression, with `None` for those that are
    /// somewhere in the function.
    operations: Placed,
    /// The operations that prepare a list for a loop, by the expression that
    /// calls the loop.
    loops: Placed,
}

impl Doubts {
    /// Records what the function numbered `at` does.
    pub(super) fn note(&mut self, report: &Report, at: usize, uses: &Uses) {
        let functions = report.functions();
        for action in functions[at].actions() {
            let place = action.at.map(|id| report.places().outward(id)[0]);
            // The compiler can make one function of several loops of the
            // library. That function has no place, and neither do its own
            // operations. Only what the loops call has one.
            let is_made = place.is_none() && functions[at].written().is_none();
            let is_of_loop = match action.kind {
                ActionKind::Site(StorageSite::LoopCopy | StorageSite::LoopReserve) => {
                    is_made || place.is_some()
                }
                ActionKind::Calls(callee) => {
                    is_made && functions[callee.index()].written().is_none()
                }
                _ => false,
            };
            // The loop of a definition has the definition's place, without
            // text. Its operations are known to belong to the definition.
            if is_of_loop && place.is_none_or(|place| place.frame.text.is_none()) {
                continue;
            }
            let noted = if is_of_loop {
                &mut self.loops
            } else {
                &mut self.operations
            };
            let noted = noted.entry((at, place)).or_default();
            *noted = noted.and(uses.whole(action, |_| false));
        }
    }

    /// Returns the operations that may belong to a definition with this body,
    /// as one use.
    pub(super) fn of(&self, places: &Places, (at, within): Body) -> Use {
        let around = within.map_or_else(Vec::new, |call| places.outward(call));
        let called = around
            .first()
            .and_then(|&call| self.loops.get(&(at, Some(call))));
        let nearby = around.into_iter().flat_map(|place| {
            let mut whole = place;
            whole.frame.text = None;
            [Some(place), Some(whole)]
        });
        nearby
            .chain([None])
            .filter_map(|place| self.operations.get(&(at, place)))
            .chain(called)
            .fold(Use::default(), |all, &used| all.and(used))
    }
}

#[cfg(test)]
mod tests {
    use barb::places::{PlaceId, Places};

    use super::super::uses::Storage;
    use super::{Doubts, Use};

    fn allocating() -> Use {
        Use {
            storage: Storage::New,
            ..Use::default()
        }
    }

    /// Doubts about an allocation in function 0 at `at`.
    fn doubts(places: &Places, at: Option<PlaceId>) -> Doubts {
        let mut doubts = Doubts::default();
        let place = at.map(|id| places.outward(id)[0]);
        doubts.operations.insert((0, place), allocating());
        doubts
    }

    #[test]
    fn an_operation_without_a_place_may_be_of_anything_in_its_function() {
        let places = Places::default();
        let call = places.on_line("caller", 1);
        let doubts = doubts(&places, None);
        assert_eq!(doubts.of(&places, (0, None)), allocating());
        assert_eq!(doubts.of(&places, (0, Some(call))), allocating());
        assert_eq!(doubts.of(&places, (1, None)), Use::default());
    }

    #[test]
    fn an_operation_at_a_call_may_be_of_what_was_inlined_there() {
        let places = Places::default();
        let call = places.on_line("caller", 1);
        let nested = places.join(Some(places.on_line("called", 2)), Some(call));
        let elsewhere = places.on_line("caller", 3);
        let doubts = doubts(&places, Some(call));
        assert_eq!(doubts.of(&places, (0, Some(call))), allocating());
        assert_eq!(doubts.of(&places, (0, nested)), allocating());
        assert_eq!(doubts.of(&places, (0, Some(elsewhere))), Use::default());
        assert_eq!(doubts.of(&places, (0, None)), Use::default());
    }
}
