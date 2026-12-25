//! Counts how each function reads the text stored inside its values.

use super::Report;
use crate::ir::{Op, Program, ValueId};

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
