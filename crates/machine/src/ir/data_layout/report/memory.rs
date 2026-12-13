//! Count direct storage operations using the same plans as legalization.
//! These are static sites, not dynamic allocations or effects of callees.

use super::{CallPlaces, CellForm, Class, Op, Parameter, Program, Report, transfer};
use crate::ir::{
    ValueId,
    region::{Forest, Plan},
    reuse::Reuse,
    uniqueness::Unique,
};

impl Report {
    pub(in crate::ir) fn memory(
        &mut self,
        source: &Program,
        output: &Program,
        plan: &Plan,
        unique: &Unique,
        reuse: &Reuse,
        forest: Option<&Forest>,
    ) {
        let places = CallPlaces::from(self.abi);
        for ((id, function), contract) in
            source.functions.iter_enumerated().zip(&mut self.functions)
        {
            let Some(body) = function.body() else {
                continue;
            };
            // Keep the pre-legalization classes for ordinary parameters.
            // Read hidden parameters only once legalization has added them.
            let params = output.signature(output.functions[id].params);
            for (at, &class) in params.iter().enumerate().skip(contract.params.len()) {
                contract.params.push(Parameter {
                    name: output.parameter_name(id, at).to_owned(),
                    transfer: transfer(output, class, None, places.parameter(at)),
                });
            }
            let sites = Sites {
                source,
                form: CellForm::in_function(plan, id),
                unique,
                reuse,
                forest,
            };
            for (op, results) in source.walk_within(body) {
                if let Some(action) = sites.action(op, results) {
                    *contract.sites.entry(action).or_default() += 1;
                }
            }
        }
    }
}

struct Sites<'a> {
    source: &'a Program,
    form: CellForm,
    unique: &'a Unique,
    reuse: &'a Reuse,
    forest: Option<&'a Forest>,
}

impl Sites<'_> {
    fn action(&self, op: &Op, results: &[ValueId]) -> Option<&'static str> {
        Some(match op {
            Op::Cell { fields, .. } if !fields.is_empty() => self.cell(results[0]),
            Op::BufferReplace { .. } if self.unique.replaced.contains_key(&results[0]) => {
                "replace in place (unique buffer proved)"
            }
            Op::BufferReplace { .. } => "replace in place if unique, copy if shared",
            Op::BufferAppend { .. } if self.unique.appended.contains(&results[0]) => {
                "append to unique buffer, may grow"
            }
            Op::BufferAppend { .. }
            | Op::BufferPush { .. }
            | Op::BufferPrepend { .. }
            | Op::BufferExtend { .. } => "extend buffer, may reuse storage or allocate",
            Op::BufferMove { .. } => "move elements, may copy shared buffer",
            Op::BufferConcat { .. } => "allocate concatenated buffer",
            Op::BufferRepeat { .. } => "build repeated buffer, may allocate",
            Op::BufferReserve { .. } => "reserve buffer capacity, may allocate",
            Op::Frame { .. } => "reserve stack space",
            _ => return None,
        })
    }

    fn cell(&self, result: ValueId) -> &'static str {
        if self
            .forest
            .is_some_and(|forest| self.source.class(result) == Class::Cell(forest.cell))
        {
            "build cell in supplied destination"
        } else if self.reuse.built.contains_key(&result) {
            "reuse released cell when possible, otherwise allocate"
        } else if matches!(self.form, CellForm::Region | CellForm::NullableRegion) {
            "allocate node in region"
        } else {
            "allocate counted cell"
        }
    }
}
