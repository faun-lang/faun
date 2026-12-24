//! Warn of code that does nothing or cannot be what was meant, as its names
//! and types prove.

use crate::Symbols;
use crate::ast::Span;
use crate::blessed::PreludeIds;
use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::typed as t;
use faun_diagnostics::warnings::Warning;

mod decided_tests;
mod own_calls;
mod repeated_code;
mod same_code;

/// The clauses of a definition, with what their names mean.
#[derive(Clone, Copy)]
struct Written<'a> {
    clauses: &'a [t::Clause],
    source: &'a str,
    prelude: &'a PreludeIds,
    symbols: &'a Symbols,
}

struct Found {
    at: Span,
    warning: Warning,
}

pub(crate) fn warn(functions: &[t::Function], cx: &mut Context) {
    let mut found = Vec::new();
    for function in functions {
        let module = function.module;
        let t::Definition::Body(clauses) = &function.definition else {
            continue;
        };
        if !cx.package.contains(&module) || !clauses.iter().all(is_written) {
            continue;
        }
        let written = Written {
            clauses,
            source: cx.source(module).text(),
            prelude: &cx.prelude,
            symbols: &cx.symbols,
        };
        let warnings = (decided_tests::find(written).into_iter())
            .chain(repeated_code::find(written))
            .chain(own_calls::find(function.name, written));
        found.extend(warnings.map(|Found { at, warning }| {
            let at = ModuleSite { module, span: at };
            (at, warning)
        }));
    }
    for (at, warning) in found {
        cx.warnings.add_unless_warned(at, warning);
    }
}

/// The compiler writes a derived member's clauses.
const fn is_written(clause: &t::Clause) -> bool {
    clause.pattern_spans.len() == clause.patterns.len()
}
