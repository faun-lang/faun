//! The storage that operations use, alone and together.

use barb::places::{PlaceId, Places};
use faun_machine::ir::{Action, ActionKind, FunctionReport, Held, Passed, Report, StorageSite};

use super::Tag;

/// Where an operation writes, from the cheapest to the costliest. Several
/// operations together are as costly as the costliest of them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Storage {
    #[default]
    Nowhere,
    InPlace,
    /// To storage it was given, or to a copy if something else holds that
    /// storage.
    InPlaceIfUnshared,
    New,
    /// To new storage, with elements copied from an existing list.
    Copied,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Use {
    pub(super) storage: Storage,
    pub(super) may_grow: bool,
    pub(super) calls_host: bool,
}

impl Use {
    const fn of_site(site: StorageSite) -> Self {
        use StorageSite as Site;
        let storage = match site {
            Site::ReplaceUnique | Site::AppendUnique => Storage::InPlace,
            Site::ReuseCell
            | Site::Replace
            | Site::Move
            | Site::Map
            | Site::Join
            | Site::Extend
            | Site::Reserve
            | Site::LoopCopy
            | Site::LoopReserve => Storage::InPlaceIfUnshared,
            Site::Region | Site::Counted | Site::Repeat | Site::Room => Storage::New,
            Site::Concat => Storage::Copied,
            // A `ReservedWrite` uses room that was reserved earlier, and a
            // `Frame` is on the stack.
            Site::ReservedWrite | Site::Frame => Storage::Nowhere,
        };
        let may_grow = matches!(
            site,
            Site::AppendUnique | Site::Join | Site::Extend | Site::Reserve | Site::LoopReserve
        );
        Self {
            storage,
            may_grow,
            calls_host: false,
        }
    }

    pub(super) fn and(self, other: Self) -> Self {
        Self {
            storage: self.storage.max(other.storage),
            may_grow: self.may_grow | other.may_grow,
            calls_host: self.calls_host | other.calls_host,
        }
    }

    /// The same use, for a list that the code made itself. A write in place is
    /// part of making the list, so it doesn't count. A write that may grow or
    /// copy the list takes new storage.
    const fn to_its_own(self) -> Self {
        let storage = match self.storage {
            Storage::InPlace if !self.may_grow => Storage::Nowhere,
            Storage::InPlace | Storage::InPlaceIfUnshared => Storage::New,
            other => other,
        };
        Self { storage, ..self }
    }

    pub(super) fn tags(self) -> Vec<Tag> {
        let is_in_place = matches!(self.storage, Storage::InPlace | Storage::InPlaceIfUnshared);
        let mut tags = vec![match self.storage {
            Storage::Nowhere => Tag::NoAllocation,
            Storage::InPlace => Tag::InPlace,
            Storage::InPlaceIfUnshared => Tag::InPlaceIfUnshared,
            Storage::New => Tag::Allocates,
            Storage::Copied => Tag::Copies,
        }];
        tags.extend((is_in_place && self.may_grow).then_some(Tag::MayGrow));
        tags.extend(self.calls_host.then_some(Tag::CallsHost));
        tags
    }
}

/// The storage that each function of the program uses, including everything it
/// calls.
pub(super) struct Uses {
    whole: Vec<Use>,
    /// The same, without the code written in the package.
    outside: Vec<Use>,
}

impl Uses {
    pub(super) fn of(report: &Report) -> Self {
        Self {
            whole: settled(report, |_, _| true),
            outside: settled(report, |function, action| {
                !is_in_package(report.places(), function, action)
            }),
        }
    }

    /// Returns what `action` does, including everything it calls. `is_within`
    /// returns whether a place is in the code being described. If that code
    /// made every list that `action` changes, the use is [`Use::to_its_own`].
    pub(super) fn whole(
        &self,
        action: &Action,
        is_within: impl Fn(Option<PlaceId>) -> bool,
    ) -> Use {
        used(action, &self.whole, is_within)
    }

    /// Like [`Self::whole`], but leaves out code of the package that `action`
    /// calls.
    pub(super) fn outside(
        &self,
        action: &Action,
        is_within: impl Fn(Option<PlaceId>) -> bool,
    ) -> Use {
        used(action, &self.outside, is_within)
    }
}

/// Returns whether `action` is from an expression of the package, or from a
/// definition inlined in one.
fn is_in_package(places: &Places, function: &FunctionReport, action: &Action) -> bool {
    let at = action.at.or_else(|| function.written());
    let around = at.map_or_else(Vec::new, |at| places.outward(at));
    let mut definitions = around.iter().map(|place| place.frame.definition);
    definitions.any(|id| places.definition(id).in_package)
}

fn used(action: &Action, functions: &[Use], is_within: impl Fn(Option<PlaceId>) -> bool) -> Use {
    let used = match action.kind {
        ActionKind::Site(site) => Use::of_site(site),
        ActionKind::Calls(function) => functions[function.index()],
        ActionKind::CallsHost => Use {
            calls_host: true,
            ..Use::default()
        },
    };
    let mut begun = action.begun.iter();
    if !action.begun.is_empty() && begun.all(|&at| is_within(at)) {
        used.to_its_own()
    } else {
        used
    }
}

/// Returns what each function does through the actions that `counts` accepts,
/// including the functions it calls.
fn settled(report: &Report, counts: impl Fn(&FunctionReport, &Action) -> bool) -> Vec<Use> {
    let functions = report.functions();
    let actions: Vec<Vec<&Action>> = functions
        .iter()
        .map(|function| {
            let actions = function.actions();
            actions.filter(|action| counts(function, action)).collect()
        })
        .collect();
    let mut settled = vec![Use::default(); functions.len()];
    // A round can only make a use costlier, so the loop ends.
    loop {
        let mut grew = false;
        for (at, function) in functions.iter().enumerate() {
            let used = actions[at]
                .iter()
                .map(|action| used(action, &settled, |_| true))
                .fold(Use::default(), Use::and);
            let is_given = |part: &Passed| matches!(part.held, Held::Owned { .. });
            let used = if function.passed().iter().any(is_given) {
                used
            } else {
                used.to_its_own()
            };
            grew |= std::mem::replace(&mut settled[at], used) != used;
        }
        if !grew {
            return settled;
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use barb::places::Places;
    use faun_machine::ir::{Action, ActionKind, StorageSite};

    use super::{Use, used};

    fn tags(used: Use) -> String {
        let tags: Vec<_> = used.tags().iter().map(ToString::to_string).collect();
        tags.join(", ")
    }

    #[test]
    fn several_operations_are_as_costly_as_the_costliest() {
        let of = Use::of_site;
        let (proved, checked) = (of(StorageSite::ReplaceUnique), of(StorageSite::Replace));
        let (grown, made) = (of(StorageSite::AppendUnique), of(StorageSite::Counted));
        assert_eq!(tags(Use::default()), "no allocation");
        assert_eq!(tags(proved.and(proved)), "in place");
        assert_eq!(tags(proved.and(grown)), "in place, may grow");
        assert_eq!(tags(proved.and(checked)), "in place if unshared");
        assert_eq!(tags(made.and(checked)), "allocates");
        assert_eq!(tags(made.and(grown)), "allocates");
        assert_eq!(tags(made.and(of(StorageSite::Concat))), "copies");
    }

    #[test]
    fn a_list_grown_where_it_was_begun_is_new_storage() {
        let places = Places::default();
        let begun = places.on_line("caller", 1);
        let of = |site| Action {
            at: Some(places.on_line("caller", 2)),
            kind: ActionKind::Site(site),
            begun: BTreeSet::from([Some(begun)]),
        };
        let append = of(StorageSite::AppendUnique);
        assert_eq!(
            tags(used(&append, &[], |at| at == Some(begun))),
            "allocates"
        );
        assert_eq!(tags(used(&append, &[], |_| false)), "in place, may grow");
        let replace = of(StorageSite::ReplaceUnique);
        assert_eq!(tags(used(&replace, &[], |_| true)), "no allocation");
    }
}
