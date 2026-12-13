//! Direct storage sites explain each function's buffer and cell effects.

use super::effects::Effect;
use super::{CallPlaces, Parameter, Program, Report, transfer};
use crate::ir::FunctionId;

/// Direct operation chosen by machine legalization.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum StorageSite {
    Destination,
    ReuseCell,
    Region,
    Counted,
    ReplaceUnique,
    Replace,
    Map,
    AppendUnique,
    Join,
    Regional,
    Extend,
    Move,
    Concat,
    Repeat,
    Reserve,
    Room,
    LoopCopy,
    ReservedWrite,
    Frame,
}

impl StorageSite {
    pub(super) const fn description(self) -> &'static str {
        match self {
            Self::Destination => "build cell in supplied destination",
            Self::ReuseCell => "reuse released cell when possible, otherwise allocate",
            Self::Region => "allocate node in region",
            Self::Counted => "allocate counted cell",
            Self::ReplaceUnique => "replace in place (unique buffer proved)",
            Self::Replace => "replace in place if unique, copy if shared",
            Self::Map => "map in place if unique, rebuild if shared",
            Self::Join => "join sequences, may reuse storage or allocate",
            Self::Regional => "append in destination region",
            Self::AppendUnique => "append to unique buffer, may grow",
            Self::Extend => "extend buffer, may reuse storage or allocate",
            Self::Move => "move elements, may copy shared buffer",
            Self::Concat => "allocate concatenated buffer",
            Self::Repeat => "build repeated buffer, may allocate",
            Self::Reserve => "reserve buffer capacity, may allocate",
            Self::Room => "prepare buffer for external writer",
            Self::LoopCopy => "establish unique buffer on loop entry",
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
            Self::Regional | Self::AppendUnique => &[Unique, CopyGrowth],
            Self::Extend => &[Grow, CopyShared, CopyGrowth],
            Self::Concat => &[CopySlices],
            Self::Reserve => &[Effect::CopyReserve],
            Self::LoopCopy => &[CopyEntry],
            Self::ReservedWrite => &[Reserved],
            Self::Destination
            | Self::Region
            | Self::Counted
            | Self::Repeat
            | Self::Room
            | Self::Frame => &[],
        }
    }
}

impl Report {
    pub(in crate::ir) fn site(&mut self, id: FunctionId, site: StorageSite) {
        let contract = &mut self.functions[id.index()];
        *contract.sites.entry(site).or_default() += 1;
        for &effect in site.effects() {
            contract.summary.note(effect);
        }
    }

    // Keep pre-legalization classes for ordinary parameters, adding only
    // the hidden parameters introduced during legalization.
    pub(in crate::ir) fn hidden_parameters(&mut self, output: &Program) {
        let places = CallPlaces::from(self.abi);
        for ((id, function), contract) in
            output.functions.iter_enumerated().zip(&mut self.functions)
        {
            let params = output.signature(function.params);
            for (at, &class) in params.iter().enumerate().skip(contract.params.len()) {
                contract.params.push(Parameter {
                    name: output.parameter_name(id, at).to_owned(),
                    transfer: transfer(output, class, None, places.parameter(at)),
                });
            }
        }
    }
}
