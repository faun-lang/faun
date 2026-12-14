use std::collections::BTreeMap;

use super::{ObjectLayout, Report, ValueLayout};
use crate::ir::data_layout::families::{self, BufferFacts, ShownFamily};
use crate::ir::{Class, Holds, Op, Program, TypeId, ValueId};
use barb::list_flow::{Family, SiteLabel};

#[derive(Debug, Default)]
pub(super) struct ReportFamilies {
    flow: Vec<Family>,
    uses: BTreeMap<TypeId, BufferFacts>,
    definitions: BTreeMap<String, String>,
    pub(super) shown: Vec<ShownFamily>,
}

impl Report {
    pub(in crate::ir) fn stored_accesses(
        &mut self,
        program: &Program,
        borrows: &crate::ir::data_layout::ByteBorrows,
    ) {
        if program.stored_lists.is_empty() {
            return;
        }
        self.stored_accesses = program
            .functions()
            .iter()
            .zip(&mut self.functions)
            .filter_map(|(function, contract)| {
                let body = function.body()?;
                let mut counts = Accesses::default();
                for (op, results) in program.walk_within(body) {
                    counts.note(program, *op, results, borrows);
                }
                if counts.owned > 0 {
                    contract.summary.note(super::effects::Effect::CopyText);
                }
                counts.report(program.name(function.name))
            })
            .collect();
    }

    pub(in crate::ir::data_layout) fn trace_families(
        &mut self,
        program: &barb::Program,
        flow: Vec<Family>,
    ) {
        self.families.flow = flow;
        self.families.definitions = program
            .function_ids()
            .filter_map(|id| {
                let (file, line) = program.source_location(id)?;
                let name = program.name(program.function(id).name).to_owned();
                Some((name, format!("{file}:{line}")))
            })
            .collect();
    }

    pub(in crate::ir) fn observe_buffer_uses(&mut self, program: &Program) {
        if self.families.flow.is_empty() {
            return;
        }
        for function in program.functions() {
            let Some(body) = function.body() else {
                continue;
            };
            let name = program.name(function.name);
            for (op, _) in program.walk_within(body) {
                if let Some((buffer, use_)) = buffer_use(program, *op) {
                    self.families.observe(program, buffer, name, use_);
                }
            }
        }
    }
}

#[derive(Default)]
struct Accesses {
    addresses: usize,
    lengths: usize,
    owned: usize,
    borrowed: usize,
}

impl Accesses {
    fn note(
        &mut self,
        program: &Program,
        op: Op,
        results: &[ValueId],
        borrows: &crate::ir::data_layout::ByteBorrows,
    ) {
        match op {
            Op::CellField { shape, index, .. } | Op::BufferField { shape, index, .. } => {
                let Some(fields) = program.stored_lists.get(&shape) else {
                    return;
                };
                let index = usize::try_from(index).expect("checked leaf index");
                self.addresses += usize::from(fields.iter().any(|field| field.index == index));
                self.lengths += usize::from(fields.iter().any(|field| field.length == index));
            }
            Op::Call { function, .. } if program.function(function).contract.bounded_copy => {
                if results
                    .first()
                    .is_some_and(|&result| borrows.contains(result))
                {
                    self.borrowed += 1;
                } else {
                    self.owned += 1;
                }
            }
            _ => {}
        }
    }

    fn report(&self, function: &str) -> Option<(String, String)> {
        let Self {
            addresses,
            lengths,
            owned,
            borrowed,
        } = self;
        (addresses + lengths + owned + borrowed != 0).then(|| {
            (
                function.to_owned(),
                format!(
                    "{addresses} view addresses, {lengths} lengths, \
             {borrowed} borrowed calls, {owned} owned copies",
                ),
            )
        })
    }
}

impl ReportFamilies {
    pub(super) fn finish(
        &mut self,
        values: &[ValueLayout],
        objects: &[ObjectLayout],
        word_bits: u16,
    ) {
        if self.flow.is_empty() {
            return;
        }
        let strides: BTreeMap<_, _> = objects
            .iter()
            .filter_map(|object| {
                let max = object.shapes.iter().map(|shape| shape.size).max()?;
                Some((object.id, max))
            })
            .collect();
        let facts: BTreeMap<_, _> = values
            .iter()
            .filter_map(|value| {
                let id = value.object?;
                let mut facts = self.uses.get(&id).cloned().unwrap_or_default();
                facts.stride = strides.get(&id).copied();
                Some((value.source, facts))
            })
            .collect();
        let read = |ty| facts.get(&ty).cloned().unwrap_or_default();
        self.shown = families::assess(std::mem::take(&mut self.flow), &read, word_bits);
    }

    fn observe(&mut self, program: &Program, buffer: ValueId, function: &str, use_: Use) {
        let Class::Buffer(type_) = program.class(buffer) else {
            return;
        };
        let object = program.type_(type_);
        if !matches!(object.holds, Holds::Elements(_)) {
            return;
        }
        let members = if object.members.is_empty() {
            std::slice::from_ref(&type_)
        } else {
            &object.members
        };
        for &ty in members {
            let facts = self.uses.entry(ty).or_default();
            match use_ {
                Use::Claim => &mut facts.claim,
                Use::Index => &mut facts.indexed,
                Use::Grow => &mut facts.grown,
            }
            .get_or_insert_with(|| SiteLabel {
                location: self.definitions.get(function).cloned(),
                function: function.to_owned(),
                expression: false,
            });
        }
    }
}

#[derive(Clone, Copy)]
enum Use {
    Claim,
    Index,
    Grow,
}

fn buffer_use(program: &Program, op: Op) -> Option<(ValueId, Use)> {
    match op {
        Op::Claim { value } => Some((value, Use::Claim)),
        Op::BufferField { buffer, .. } | Op::BufferAt { buffer, .. } => Some((buffer, Use::Index)),
        Op::BufferReplace { operands, .. } => Some((program.values(operands)[0], Use::Index)),
        Op::BufferAppend { operands, .. }
        | Op::BufferPush { operands, .. }
        | Op::BufferPrepend { operands, .. }
        | Op::BufferExtend { operands, .. }
        | Op::BufferReserve { operands, .. } => Some((program.values(operands)[0], Use::Grow)),
        _ => None,
    }
}
