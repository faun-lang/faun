//! Check that the clauses of a definition have as many parameters as its
//! signature, or as its first clause.

use super::failure;
use crate::ast::Span;
use crate::declarations as n;
use crate::diagnostic::{Advised, PassError, counted};
use crate::hir as h;
use crate::{ModuleId, Symbols};

pub(super) fn check(function: &n::Function, symbols: &Symbols) -> Result<(), PassError> {
    let expected = function.signature.as_ref().map_or_else(
        || function.clauses.first().map_or(0, |it| it.patterns.len()),
        |signature| signature.parameters.len(),
    );
    let differing = function
        .clauses
        .iter()
        .find(|clause| clause.patterns.len() != expected);
    differing.map_or(Ok(()), |clause| {
        Err(miscounted(function, clause, expected, symbols))
    })
}

fn miscounted(
    function: &n::Function,
    clause: &h::Clause,
    expected: usize,
    symbols: &Symbols,
) -> PassError {
    let module = function.module;
    let message = format!(
        "`{}` takes {}, but this clause has {}",
        symbols.spelling(function.name),
        counted(expected, "parameter"),
        clause.patterns.len()
    );
    let error = failure(module, parameters_span(clause, symbols), message);
    let Some(signature) = &function.signature else {
        let first = parameters_span(&function.clauses[0], symbols);
        return error.also(module, first, has_parameters("this clause", expected));
    };
    let error = point_at_signature(error, module, signature);
    if confuses_tuple(&signature.parameters, &clause.patterns) {
        error.note("`(A, B) -> C` takes 2 parameters, and `((A, B)) -> C` takes one tuple")
    } else {
        error
    }
}

fn confuses_tuple(types: &[h::Type], patterns: &[h::Pattern]) -> bool {
    match (types, patterns) {
        ([h::Type::Tuple(members)], _) => members.len() == patterns.len(),
        (_, [h::Pattern::Bind(_)]) => types.len() > 1,
        (_, [h::Pattern::Tuple(members)]) => members.len() == types.len(),
        _ => false,
    }
}

fn point_at_signature(
    error: PassError,
    module: ModuleId,
    signature: &h::SignatureDecl,
) -> PassError {
    let h::SignatureSource::Written { parameters, result } = &signature.source else {
        return error;
    };
    let span = match parameters.as_slice() {
        [] => *result,
        [first, .., last] => Span {
            start: first.start,
            end: last.end,
        },
        [only] => *only,
    };
    let label = has_parameters("the signature", parameters.len());
    error.also(module, span, label)
}

fn has_parameters(subject: &str, count: usize) -> String {
    match count {
        0 => format!("{subject} has no parameters"),
        _ => format!("{subject} has {}", counted(count, "parameter")),
    }
}

/// The name stands in for the parameters of a clause that has none.
fn parameters_span(clause: &h::Clause, symbols: &Symbols) -> Span {
    if let (Some(first), Some(last)) = (clause.pattern_spans.first(), clause.pattern_spans.last()) {
        return Span {
            start: first.start,
            end: last.end,
        };
    }
    let name = symbols.spelling(clause.name);
    let written = name.rsplit_once('.').map_or(name, |(_, member)| member);
    let start = usize::try_from(clause.span.start).expect("u32 fits usize");
    Span::new(start, start + written.len())
}
