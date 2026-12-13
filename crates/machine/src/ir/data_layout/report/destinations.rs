use std::collections::BTreeSet;
use std::fmt::{self, Display as _, Formatter};

use barb::{DestinationCall, ExprId, FnId, Program, Reset, TypeId};

use crate::ir::{Program as Machine, region::Forest};

use super::{Report, describe_path};

#[derive(Debug)]
pub(super) struct Call {
    caller: String,
    callee: String,
    place: String,
    fields: Vec<String>,
    reset: Placement,
    result_types: BTreeSet<TypeId>,
    releases: Vec<usize>,
    scratch: usize,
}

#[derive(Debug)]
enum Placement {
    Local { place: String, on_exit: bool },
    Rejected(&'static str),
}

impl Report {
    pub(in crate::ir) fn note_destination_calls(
        &mut self,
        program: &Program,
        calls: &[DestinationCall],
    ) {
        self.destination_calls = calls
            .iter()
            .map(|call| Call::describe(program, call))
            .collect();
    }

    pub(in crate::ir) fn allocated_destination(&mut self, p: &Machine, forest: &Forest) {
        let owner = p.function(p.entry());
        let name = p.name(owner.name);
        let root_types: BTreeSet<_> = self
            .values
            .iter()
            .filter(|value| value.object == Some(forest.buffer))
            .map(|value| value.source)
            .collect();
        let mut calls = self.destination_calls.iter_mut().filter(|call| {
            call.caller == name
                && matches!(call.reset, Placement::Local { .. })
                && !call.result_types.is_disjoint(&root_types)
        });
        if let Some(call) = calls.next()
            && calls.next().is_none()
            && let Some(body) = owner.body()
        {
            call.releases = forest.releases(p, body);
            call.scratch = forest.scratch.starts.len();
        }
        self.show_regional_cells(forest.cell);
        if forest.regional_buffers {
            self.show_regional_buffers(forest.buffer);
        }
    }

    fn show_regional_buffers(&mut self, buffer: crate::ir::TypeId) {
        if let Some(layout) = self.objects.iter_mut().find(|object| object.id == buffer) {
            for shape in &mut layout.shapes {
                if shape.label == "heap element" {
                    "destination buffer element".clone_into(&mut shape.label);
                    shape.header = 24;
                    shape.header_fields = "immortal marker, capacity, initialized end";
                    shape.reason = "all buffers are append-only within the forest";
                }
            }
        }
    }

    fn show_regional_cells(&mut self, cell: crate::ir::TypeId) {
        if let Some(layout) = self.objects.iter_mut().find(|object| object.id == cell) {
            for shape in &mut layout.shapes {
                if let Some(constructor) = shape.label.strip_prefix("cell run ") {
                    shape.label = format!("destination cell {constructor}");
                    shape.header_fields = "extent and address tag for boundary cleanup";
                    shape.reason =
                        "all calls build in one owner and every member reference ends before reset";
                }
            }
        }
    }

    pub(super) fn write_destination_calls(&self, out: &mut Formatter<'_>) -> fmt::Result {
        if !self.destination_calls.is_empty() {
            writeln!(out, "\nDestination calls")?;
            for call in &self.destination_calls {
                call.fmt(out)?;
            }
        }
        Ok(())
    }
}

impl Call {
    pub(super) fn involves(&self, name: &str) -> bool {
        [&self.caller, &self.callee]
            .into_iter()
            .any(|function| function == name || function.strip_prefix("start ") == Some(name))
    }

    fn write_reset(&self, out: &mut Formatter<'_>) -> fmt::Result {
        if let Placement::Local {
            place,
            on_exit: false,
        } = &self.reset
            && place.starts_with("line ")
        {
            return writeln!(out, " built in a region owned here, reset at {place}");
        }
        let regions = self
            .releases
            .iter()
            .map(|id| format!("r{id}"))
            .collect::<Vec<_>>();
        writeln!(
            out,
            " built in a region owned here, reset at the last forest releases in {}",
            regions.join(" and "),
        )
    }

    fn describe(program: &Program, call: &DestinationCall) -> Self {
        let name = |id| program.name(program.function(id).name).to_owned();
        let reset = match call.reset {
            Reset::After(expr) | Reset::OnExit(expr) => Placement::Local {
                place: location(program, call.caller, expr),
                on_exit: matches!(call.reset, Reset::OnExit(_)),
            },
            other => Placement::Rejected(rejection(other)),
        };
        Self {
            caller: name(call.caller),
            callee: name(call.callee),
            place: location(program, call.caller, call.expression),
            fields: describe_path(program, &call.fields),
            reset,
            result_types: result_types(program, call),
            releases: Vec::new(),
            scratch: 0,
        }
    }
}

impl fmt::Display for Call {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "{} calling {} at {}: result",
            self.caller, self.callee, self.place
        )?;
        for field in &self.fields {
            write!(out, " / {field}")?;
        }
        if !self.releases.is_empty() {
            self.write_reset(out)?;
            if self.scratch > 0 {
                writeln!(
                    out,
                    "  {} byte scan site(s) reuse 32 bytes of local payload",
                    self.scratch
                )?;
            }
            return Ok(());
        }
        match &self.reset {
            Placement::Local {
                place,
                on_exit: false,
            } => {
                writeln!(
                    out,
                    " may build in a region owned here, reset after {place}"
                )
            }
            Placement::Local {
                place,
                on_exit: true,
            } => {
                writeln!(
                    out,
                    " may build in a region owned here, reset on exit edges of {place}"
                )
            }
            Placement::Rejected(reason) => writeln!(out, " {reason}"),
        }
    }
}

fn result_types(program: &Program, call: &DestinationCall) -> BTreeSet<TypeId> {
    if let Some(field) = call.fields.last() {
        return [program.fields(field.constructor)[field.index]].into();
    }
    // A returned variant can contain the destination even when the report
    // shows the whole result. Match it by type and require a unique call.
    let result = program.function(call.callee).result;
    let mut types = BTreeSet::new();
    let mut work = vec![result];
    while let Some(ty) = work.pop() {
        if types.insert(ty) {
            for ctor in program.ctors(ty) {
                work.extend(program.types_of(ctor.fields));
            }
        }
    }
    types
}

fn location(program: &Program, caller: FnId, expr: ExprId) -> String {
    program.destination_location(caller, expr).map_or_else(
        || format!("generated expression {}", expr.index()),
        |(file, line)| format!("line {line} of {file}"),
    )
}

const fn rejection(reason: Reset) -> &'static str {
    match reason {
        Reset::Returned => "is returned, so the caller's caller owns it",
        Reset::Stored => "is stored in a structure that outlives this call",
        Reset::MemberEscapes => "has a member that escapes",
        Reset::AcrossRecursion => "is carried across a recursive call",
        Reset::AccumulatorNotFresh => "starts from an accumulator whose storage is not fresh",
        Reset::AccumulatorShared => "shares the accumulator with another live reference",
        Reset::OutsideStorage => "depends on storage outside the destination",
        Reset::After(_) | Reset::OnExit(_) => unreachable!(),
    }
}
