//! A bounded call walked apart sometimes returns an input verbatim.
//! Replay only its proven path, requiring every call on it to be total.

use super::{Block, Built, Kind, RecordedBounds, Term, reaches};
use crate::numeric::{Arm, Test};

pub(super) fn input(body: &Block, n: usize, written: &[RecordedBounds]) -> Option<u16> {
    // Bound the cost of looking up recorded terms. An incomplete walk
    // or an ambiguous branch is never evidence for a rewrite.
    if written.is_empty() || written.len() > 128 {
        return None;
    }
    let mut locals = (0..n).map(Some).collect();
    u16::try_from(block(body, &mut locals, written).ok()??).ok()
}

fn block(
    b: &Block,
    locals: &mut Vec<Option<usize>>,
    trace: &[RecordedBounds],
) -> Result<Option<usize>, ()> {
    let base = locals.len();
    for statement in &b.statements {
        let value = term(&statement.term, locals, trace)?;
        locals.push(value);
    }
    let answer = term(&b.tail, locals, trace);
    locals.truncate(base);
    answer
}

fn term(
    t: &Term,
    locals: &mut Vec<Option<usize>>,
    trace: &[RecordedBounds],
) -> Result<Option<usize>, ()> {
    let read = |v: usize| locals[v];
    match &t.kind {
        Kind::Copy(v) => Ok(read(*v)),
        Kind::Build {
            built: Built::Wrap,
            args,
            ..
        } => Ok(read(args[0])),
        Kind::Build { .. } | Kind::Const { .. } => Ok(None),
        Kind::Call(call) if call.recognition.arithmetic.is_some() => Ok(None),
        Kind::Call(call) => {
            let at = trace
                .iter()
                .find_map(|r| match *r {
                    RecordedBounds::Term { expr, from, .. } if expr == t.expr => from,
                    _ => None,
                })
                .ok_or(())?;
            Ok(read(call.args[usize::from(at)]))
        }
        Kind::Match { on, arms, .. } => {
            let arm = selected(t, arms, trace)?;
            let base = locals.len();
            let field = matches!(arm.test, Test::Wrapper)
                .then(|| read(*on))
                .flatten();
            locals.resize(base + arm.fields.len(), field);
            let answer = block(&arm.body, locals, trace);
            locals.truncate(base);
            answer
        }
    }
}

fn selected<'a>(t: &Term, arms: &'a [Arm], trace: &[RecordedBounds]) -> Result<&'a Arm, ()> {
    let bounds = trace
        .iter()
        .find_map(|r| match *r {
            RecordedBounds::Scrutinee { expr, bounds } if expr == t.expr => Some(bounds),
            _ => None,
        })
        .ok_or(())?;
    let mut possible = arms.iter().filter(|arm| reaches(bounds, arm.test));
    let arm = possible.next().ok_or(())?;
    if possible.next().is_some() {
        return Err(());
    }
    Ok(arm)
}
