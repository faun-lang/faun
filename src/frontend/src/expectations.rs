//! Generates the entry point for `faun test`.
//!
//! The expectations run in the order that their modules load. The result of
//! each is a record: the number of the expectation, counted from one, then `+`
//! if it is true or `-` if it is false, then the byte `0x1e`.
//! [`crate::Tests::parse_output`] reads the records. A second run prints the
//! values inside each expectation that failed. See [`crate::observe`].
//!
//! By default, only failures are printed, all together at the end.
//! [`Reporting::Each`] prints every result as soon as it is known, so that a
//! runner can tell which expectation stopped the program.

use std::borrow::Cow;
use std::path::{Path, PathBuf};

use crate::Expectation;
use crate::Symbol;
use crate::analysis::ResolvedPackage;
use crate::ast::Span;
use crate::context::Context;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use crate::host::Main;
use crate::lex::{self, Kind};
use crate::modules::LoadedProgram;
use faun_diagnostics::programs::{foreign_module, no_expectation_at};

/// Select which expectation results to print.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reporting {
    /// Print failures together after running every expectation.
    Failures,
    /// Print each result as soon as it is available.
    Each,
}

/// Terminates an expectation record.
pub(crate) const RECORD: u8 = 0x1e;
/// Introduces each value that a failed expectation shows.
pub(crate) const UNIT: u8 = 0x1f;

/// The complete records in what a runner printed.
pub(crate) fn records(printed: &[u8]) -> impl Iterator<Item = Cow<'_, str>> {
    // A record without its final separator was cut short.
    printed
        .split_inclusive(|&byte| byte == RECORD)
        .filter_map(|record| record.strip_suffix(&[RECORD]))
        .map(String::from_utf8_lossy)
}

/// The entry's name contains a space, so no source code can refer to it.
pub(crate) fn main(loaded: &mut LoadedProgram) -> Main {
    let entry = loaded.module(loaded.entry);
    let name = format!("{}$$expect main!", loaded.symbols.text(entry.namespace));
    Main {
        module: loaded.entry,
        symbol: loaded.symbols.intern(&name),
    }
}

/// An expectation and the definition it was resolved to.
#[derive(Debug)]
pub(crate) struct Indexed {
    pub(crate) symbol: Symbol,
    pub(crate) expectation: Expectation,
}

pub(crate) fn add_runner(
    mut package: ResolvedPackage,
    main: Main,
    only: Option<&Selection>,
    reporting: Reporting,
) -> Result<(ResolvedPackage, Vec<Indexed>), Diagnostic> {
    let ResolvedPackage {
        program, context, ..
    } = &mut package;
    let mut expectations = collect_expectations(program, context);
    if let Some(only) = only {
        expectations = only.select(expectations, program, context)?;
    }
    enter(program, context, &main, &expectations, reporting);
    package.main = Some(main);
    Ok((package, expectations))
}

/// The expectations of one module, or the one at a line of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Selection {
    pub module: PathBuf,
    /// Any line of the expectation, starting at one.
    pub line: Option<usize>,
}

impl Selection {
    fn select(
        &self,
        mut expectations: Vec<Indexed>,
        program: &h::Program,
        cx: &Context,
    ) -> Result<Vec<Indexed>, Diagnostic> {
        let module = canonical(&self.module);
        let modules = || {
            (program.modules.iter())
                .filter(|other| cx.package.contains(&other.source))
                .map(|other| canonical(cx.source(other.source).name()))
        };
        if !modules().any(|other| other == module) {
            let file = self.module.with_extension("fn");
            let is_module = file != self.module && modules().any(|other| other == canonical(&file));
            return Err(foreign_module(&self.module, is_module.then_some(&*file)));
        }
        expectations.retain(|indexed| canonical(&indexed.expectation.location.path) == module);
        let Some(line) = self.line else {
            return Ok(expectations);
        };
        let nearest = expectations
            .iter()
            .map(|indexed| indexed.expectation.location.line)
            .min_by_key(|start| start.abs_diff(line));
        expectations.retain(|indexed| indexed.expectation.lines().contains(&line));
        if expectations.is_empty() {
            return Err(no_expectation_at(line, &self.module, nearest));
        }
        Ok(expectations)
    }
}

fn canonical(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn enter(
    program: &mut h::Program,
    cx: &mut Context,
    main: &Main,
    expectations: &[Indexed],
    reporting: Reporting,
) {
    let clause = entry(cx, main, expectations, reporting);
    let spelling = cx.symbols.intern("expect main!");
    let signature = cx.host().main_signature(clause.span, main.symbol, spelling);
    let module = program
        .modules
        .iter_mut()
        .find(|module| module.source == main.module)
        .expect("the entry module was resolved");
    module.items.extend(signature);
    module.items.push(h::Item::Clause(clause));
}

fn collect_expectations(program: &h::Program, cx: &Context) -> Vec<Indexed> {
    let mut expectations = Vec::new();
    for module in &program.modules {
        if !cx.package.contains(&module.source) {
            continue;
        }
        for &expectation in &module.expectations {
            let span = module
                .items
                .iter()
                .find_map(|item| match item {
                    h::Item::Clause(clause) if clause.name == expectation => Some(clause.span),
                    _ => None,
                })
                .expect("an expectation is a clause of its module");
            let example_of = module
                .examples
                .iter()
                .find(|(example, _)| *example == expectation)
                .map(|&(_, definition)| cx.symbols.text(definition).to_owned());
            expectations.push(Indexed {
                symbol: expectation,
                expectation: Expectation {
                    location: cx.location(module.source, span),
                    source: closed(cx.source(module.source).text(), span).to_owned(),
                    start: span.start,
                    example_of,
                },
            });
        }
    }
    expectations
}

/// Returns the code at `span`. If the span stops before the `)` that closes a
/// block, the code continues up to that `)`.
fn closed(source: &str, span: Span) -> &str {
    let written = span.text(source);
    let mut open = 0_usize;
    for token in lex::lex(written).unwrap_or_default() {
        match token.kind {
            Kind::LParen | Kind::CallParen => open += 1,
            Kind::RParen => open = open.saturating_sub(1),
            _ => {}
        }
    }
    if open == 0 {
        return written;
    }
    let start = usize::try_from(span.start).expect("u32 fits usize");
    let mut in_comment = false;
    for (at, character) in source[start + written.len()..].char_indices() {
        match character {
            '#' => in_comment = true,
            '\n' => in_comment = false,
            ')' if !in_comment => {
                open -= 1;
                if open == 0 {
                    return &source[start..=start + written.len() + at];
                }
            }
            _ => {}
        }
    }
    written
}

struct Record {
    number: usize,
    reporting: Reporting,
}

impl Record {
    fn passed(&self) -> Vec<u8> {
        match self.reporting {
            Reporting::Failures => Vec::new(),
            Reporting::Each => self.ended("+"),
        }
    }

    fn ended(&self, mark: &str) -> Vec<u8> {
        let mut text = format!("{}{mark}", self.number).into_bytes();
        text.push(RECORD);
        text
    }
}

fn text(bytes: Vec<u8>) -> h::ExprKind {
    if bytes.is_empty() {
        return h::ExprKind::String(Vec::new());
    }
    h::ExprKind::String(vec![h::StringPart::Text(bytes)])
}

/// Exits with status 0. The runner reads the results from the records, so the
/// status doesn't show whether an expectation failed.
fn exiting(sites: &mut h::Sites, span: Span, exit: Symbol) -> h::Expr {
    let status = sites.expr(span, h::ExprKind::Number(0u8.into()));
    let receiver = sites.expr(span, h::ExprKind::Local(h::LocalId(0)));
    sites.expr(
        span,
        h::ExprKind::Method(Box::new(receiver), exit, span, vec![status]),
    )
}

fn entry(
    cx: &mut Context,
    main: &Main,
    expectations: &[Indexed],
    reporting: Reporting,
) -> h::Clause {
    let written = cx.source(main.module).text().len();
    let span = Span::new(written, written);
    let (print, exit, select) = (
        cx.symbols.intern("print!"),
        cx.symbols.intern("exit!"),
        cx.symbols.intern("select"),
    );
    let sites = &mut cx.sites;
    let parts = (1..)
        .zip(expectations)
        .map(|(number, expectation)| {
            let record = Record { number, reporting };
            h::StringPart::Interpolation(recorded(sites, span, expectation.symbol, &record, select))
        })
        .collect::<Vec<_>>();
    let lines: Vec<Vec<h::StringPart>> = match reporting {
        Reporting::Failures => vec![grouped(sites, span, parts)],
        Reporting::Each => parts.into_iter().map(|part| vec![part]).collect(),
    };
    let bindings = lines
        .into_iter()
        .map(|line| printing(sites, span, print, line))
        .collect();
    let exited = exiting(sites, span, exit);
    h::Clause {
        site: sites.fresh(),
        span,
        name: main.symbol,
        patterns: vec![h::Pattern::Bind(h::LocalId(0))],
        pattern_spans: Vec::new(),
        guard: None,
        body: h::Body {
            bindings,
            result: exited,
        },
        locals: 1,
        effects: Vec::new(),
    }
}

const GROUP: usize = 64;

/// Joins the records in batches of [`GROUP`]. The joins are nested, so a
/// package with many expectations would otherwise need deep recursion. The
/// output is the same.
fn grouped(sites: &mut h::Sites, span: Span, mut parts: Vec<h::StringPart>) -> Vec<h::StringPart> {
    while parts.len() > GROUP {
        let mut groups = Vec::with_capacity(parts.len().div_ceil(GROUP));
        let mut parts_left = parts.into_iter().peekable();
        while parts_left.peek().is_some() {
            let group: Vec<_> = parts_left.by_ref().take(GROUP).collect();
            groups.push(h::StringPart::Interpolation(
                sites.expr(span, h::ExprKind::String(group)),
            ));
        }
        parts = groups;
    }
    parts
}

/// The record of an expectation's result.
fn recorded(
    sites: &mut h::Sites,
    span: Span,
    expectation: Symbol,
    record: &Record,
    select: Symbol,
) -> h::Expr {
    let called = sites.expr(span, h::ExprKind::Global(expectation));
    let result = sites.expr(span, h::ExprKind::Call(Box::new(called), Vec::new()));
    let passed = sites.expr(span, text(record.passed()));
    let failed = sites.expr(span, text(record.ended("-")));
    sites.expr(
        span,
        h::ExprKind::Method(Box::new(result), select, span, vec![passed, failed]),
    )
}

fn printing(
    sites: &mut h::Sites,
    span: Span,
    print: Symbol,
    line: Vec<h::StringPart>,
) -> h::Binding {
    let text = sites.expr(span, h::ExprKind::String(line));
    let receiver = sites.expr(span, h::ExprKind::Local(h::LocalId(0)));
    let printed = sites.expr(
        span,
        h::ExprKind::Method(Box::new(receiver), print, span, vec![text]),
    );
    h::Binding {
        pattern: h::Pattern::Wild,
        pattern_span: span,
        value: printed,
    }
}
