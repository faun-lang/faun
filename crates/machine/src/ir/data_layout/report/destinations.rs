use std::fmt::{self, Display as _, Formatter};

use barb::{DestinationCall, ExprId, FnId, Program, Reset};

use super::{Report, describe_path};

#[derive(Debug)]
pub(super) struct Call {
    caller: String,
    callee: String,
    place: String,
    fields: Vec<String>,
    reset: Placement,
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
