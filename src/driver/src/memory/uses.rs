//! What one operation, or several together, do with storage.

use barb::places::{PlaceId, Places};
use faun_machine::ir::{Action, ActionKind, FunctionReport, Held, Passed, Report, StorageSite};

use super::Tag;

/// Where what is written goes, from the cheapest to the costliest. Several
/// operations together are as costly as the costliest.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Storage {
    #[default]
    Nowhere,
    InPlace,
    /// To storage it was given, unless something else holds that too.
    InPlaceIfUnshared,
    New,
    /// To new storage, with elements of a list that was there.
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
            // The room was reserved, and the stack is not the heap.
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

    /// Both of these.
    pub(super) fn and(self, other: Self) -> Self {
        Self {
            storage: self.storage.max(other.storage),
            may_grow: self.may_grow | other.may_grow,
            calls_host: self.calls_host | other.calls_host,
        }
    }

    /// This, done to a list that nothing outside gave it. To write there is
    /// part of making the list, and to outgrow it takes new storage.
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

/// What each function of the program does, with all that it calls.
pub(super) struct Uses {
    whole: Vec<Use>,
    /// The same, but for what is written in the package.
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

    /// What `action` does, all that is called included. `is_within` says of a
    /// place whether it is part of what this is asked for.
    pub(super) fn whole(
        &self,
        action: &Action,
        is_within: impl Fn(Option<PlaceId>) -> bool,
    ) -> Use {
        used(action, &self.whole, is_within)
    }

    /// [`Self::whole`], but for what the package has written elsewhere.
    pub(super) fn outside(
        &self,
        action: &Action,
        is_within: impl Fn(Option<PlaceId>) -> bool,
    ) -> Use {
        used(action, &self.outside, is_within)
    }
}

/// Whether `action` is of an expression of the package, or of something
/// inlined in one.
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

/// What each function does by the actions that count, with what it calls.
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
    // Each round only adds, so the rounds end.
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
