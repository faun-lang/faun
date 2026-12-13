//! Inspect the chosen plans only when the driver requested a report.

use super::{CellForm, Class, Op, Pass, ValueId};
use crate::ir::{RegionId, Report, data_layout::StorageSite as Site};

impl Pass<'_> {
    pub(in crate::ir::legalize) fn record_sites(&self, report: &mut Report) {
        for (id, function) in self.source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            let form = CellForm::in_function(&self.plan, id);
            let map = self.reusable_map(id, body);
            if map.is_some() {
                report.site(id, Site::Map);
            }
            for (op, results) in self.source.walk_within(body) {
                if let Op::Loop { body, .. } = *op {
                    if map.is_none() && !self.scratch_at(body) {
                        self.loop_sites(body, &mut |site| report.site(id, site));
                    }
                    continue;
                }
                if let Some(site) = self.storage_site(op, results, form, map.is_some()) {
                    report.site(id, site);
                }
            }
        }
    }

    fn loop_sites(&self, body: RegionId, note: &mut impl FnMut(Site)) {
        let reserved = self.reserved.loops.get(&body);
        if reserved.is_some() {
            note(Site::Reserve);
        }
        if let Some(owned) = self.unique.owned.get(&body) {
            for buffer in owned {
                if reserved.is_none_or(|plan| plan.sequence != buffer.at.buffer) {
                    note(Site::LoopCopy);
                }
            }
        }
    }

    fn storage_site(
        &self,
        op: &Op,
        results: &[ValueId],
        form: CellForm,
        map: bool,
    ) -> Option<Site> {
        Some(match op {
            Op::Cell { fields, .. } if !fields.is_empty() => self.cell_site(results[0], form),
            Op::BufferReplace { .. } if self.unique.replaced.contains_key(&results[0]) => {
                Site::ReplaceUnique
            }
            Op::BufferReplace { .. } => Site::Replace,
            Op::BufferAppend { .. } if map => return None,
            Op::BufferAppend { operands, .. } | Op::BufferPush { operands, .. } => {
                self.append_site(self.source.values(*operands)[0], results[0])
            }
            Op::BufferPrepend { .. } | Op::BufferExtend { .. } => Site::Join,
            Op::BufferMove { .. } => Site::Move,
            Op::BufferConcat { .. } => Site::Concat,
            Op::BufferRepeat { .. } => Site::Repeat,
            Op::BufferReserve { .. } => Site::Reserve,
            Op::BufferRoom { .. } => Site::Room,
            Op::Frame { .. } => Site::Frame,
            _ => return None,
        })
    }

    fn append_site(&self, input: ValueId, result: ValueId) -> Site {
        if self.is_destination_buffer(input) {
            Site::Regional
        } else if self.scratch_append(result) {
            Site::AppendUnique
        } else if self.reserved.written.contains(&result) {
            Site::ReservedWrite
        } else if self.unique.appended.contains(&result) {
            Site::AppendUnique
        } else {
            Site::Extend
        }
    }

    fn cell_site(&self, result: ValueId, form: CellForm) -> Site {
        if self
            .forest
            .as_ref()
            .is_some_and(|forest| self.source.class(result) == Class::Cell(forest.plan.cell))
        {
            Site::Destination
        } else if self.reuse.built.contains_key(&result) {
            Site::ReuseCell
        } else if matches!(form, CellForm::Region | CellForm::NullableRegion) {
            Site::Region
        } else {
            Site::Counted
        }
    }
}
