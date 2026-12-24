//! Direct storage sites explain each function's buffer and cell effects.

use std::collections::BTreeSet;

use barb::places::PlaceId;

use super::Report;
use super::actions::{Action, ActionKind};
use super::begun::giver;
use super::effects::Effect;
use crate::ir::{FunctionId, ValueId};

/// Direct operation chosen by machine legalization.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum StorageSite {
    ReuseCell,
    Region,
    Counted,
    ReplaceUnique,
    Replace,
    Map,
    AppendUnique,
    Join,
    Extend,
    Move,
    Concat,
    Repeat,
    Reserve,
    Room,
    LoopCopy,
    LoopReserve,
    ReservedWrite,
    Frame,
}

impl StorageSite {
    pub(super) const fn description(self) -> &'static str {
        match self {
            Self::ReuseCell => "reuse released cell when possible, otherwise allocate",
            Self::Region => "allocate node in region",
            Self::Counted => "allocate counted cell",
            Self::ReplaceUnique => "replace in place (unique buffer proved)",
            Self::Replace => "replace in place if unique, copy if shared",
            Self::Map => "map in place if unique, rebuild if shared",
            Self::Join => "join sequences, may reuse storage or allocate",
            Self::AppendUnique => "append to unique buffer, may grow",
            Self::Extend => "extend buffer, may reuse storage or allocate",
            Self::Move => "move elements, may copy shared buffer",
            Self::Concat => "allocate concatenated buffer",
            Self::Repeat => "build repeated buffer, may allocate",
            Self::Reserve => "reserve buffer capacity, may allocate",
            Self::Room => "prepare buffer for external writer",
            Self::LoopCopy => "establish unique buffer on loop entry",
            Self::LoopReserve => "reserve buffer capacity on loop entry, may allocate",
            Self::ReservedWrite => "write into reserved buffer",
            Self::Frame => "reserve stack space",
        }
    }

    const fn effects(self) -> &'static [Effect] {
        use Effect::{
            Checked, CopyEntry, CopyGrowth, CopyShared, CopySlices, Grow, Reserved, Unique,
        };
        match self {
            Self::ReuseCell => &[Effect::ReuseCell],
            Self::ReplaceUnique => &[Unique],
            Self::Replace | Self::Move => &[Checked, CopyShared],
            Self::Map => &[Checked, CopyGrowth],
            Self::Join => &[Grow, CopyShared, CopyGrowth, Effect::CopyElements],
            Self::AppendUnique => &[Unique, CopyGrowth],
            Self::Extend => &[Grow, CopyShared, CopyGrowth],
            Self::Concat => &[CopySlices],
            Self::Reserve | Self::LoopReserve => &[Effect::CopyReserve],
            Self::LoopCopy => &[CopyEntry],
            Self::ReservedWrite => &[Reserved],
            Self::Region | Self::Counted | Self::Repeat | Self::Room | Self::Frame => &[],
        }
    }
}

/// A choice of storage for an operation.
pub(in crate::ir) struct Chosen {
    pub(in crate::ir) site: StorageSite,
    /// Where source wrote what it is for.
    pub(in crate::ir) at: Option<PlaceId>,
    /// The list it changes, if any.
    pub(in crate::ir) list: Option<ValueId>,
}

impl Report {
    /// Record what legalization chose for `id`, and where source wrote each.
    pub(in crate::ir) fn sites(&mut self, id: FunctionId, sites: impl Iterator<Item = Chosen>) {
        let contract = &mut self.functions[id.index()];
        for Chosen { site, at, list } in sites {
            let from = match site {
                StorageSite::LoopCopy | StorageSite::LoopReserve => giver(&self.places, at),
                _ => at,
            };
            *contract.sites.entry(site).or_default() += 1;
            let kind = ActionKind::Site(site);
            let doing = &mut contract.doing;
            let begun = list.map_or_else(BTreeSet::new, |list| doing.lists.begun(&[list], from));
            doing.actions.insert(Action { at, kind, begun });
            for &effect in site.effects() {
                contract.summary.note(effect);
            }
        }
    }
}
