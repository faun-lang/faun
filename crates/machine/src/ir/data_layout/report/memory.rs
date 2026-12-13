//! Direct storage sites explain each function's buffer and cell effects.

use super::effects::Effect;
use super::{CallPlaces, Parameter, Program, Report, transfer};
use crate::ir::FunctionId;

#[derive(Clone, Copy)]
pub(in crate::ir) enum StorageSite {
    Destination,
    ReuseCell,
    Region,
    Counted,
    ReplaceUnique,
    Replace,
    Map,
    AppendUnique,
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
    const fn describe(self) -> (&'static str, &'static [Effect]) {
        use Effect::{
            Checked, CopyEntry, CopyGrowth, CopyShared, CopySlices, Grow, Reserved, Unique,
        };
        match self {
            Self::Destination => ("build cell in supplied destination", &[]),
            Self::ReuseCell => (
                "reuse released cell when possible, otherwise allocate",
                &[Effect::ReuseCell],
            ),
            Self::Region => ("allocate node in region", &[]),
            Self::Counted => ("allocate counted cell", &[]),
            Self::ReplaceUnique => ("replace in place (unique buffer proved)", &[Unique]),
            Self::Replace => (
                "replace in place if unique, copy if shared",
                &[Checked, CopyShared],
            ),
            Self::Map => ("map in place if unique, rebuild if shared", &[Checked]),
            Self::AppendUnique => ("append to unique buffer, may grow", &[Unique, CopyGrowth]),
            Self::Extend => (
                "extend buffer, may reuse storage or allocate",
                &[Grow, CopyShared, CopyGrowth],
            ),
            Self::Move => (
                "move elements, may copy shared buffer",
                &[Checked, CopyShared],
            ),
            Self::Concat => ("allocate concatenated buffer", &[CopySlices]),
            Self::Repeat => ("build repeated buffer, may allocate", &[]),
            Self::Reserve => (
                "reserve buffer capacity, may allocate",
                &[CopyShared, CopyGrowth],
            ),
            Self::Room => ("prepare buffer for external writer", &[]),
            Self::LoopCopy => ("establish unique buffer on loop entry", &[CopyEntry]),
            Self::ReservedWrite => ("write into reserved buffer", &[Reserved]),
            Self::Frame => ("reserve stack space", &[]),
        }
    }
}

impl Report {
    pub(in crate::ir) fn site(&mut self, id: FunctionId, site: StorageSite) {
        let contract = &mut self.functions[id.index()];
        let (description, effects) = site.describe();
        *contract.sites.entry(description).or_default() += 1;
        for &effect in effects {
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
