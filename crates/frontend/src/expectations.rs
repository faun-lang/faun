//! Generate the entry point for `faun test`.
//!
//! Run expectations in module load order. A record contains a one-based test
//! number and a status, `-` for failure or `+` for success, and ends at byte
//! `0x1e`. A failed comparison includes both operands, each introduced by byte
//! `0x1f`. An operand without `inspect` uses a null byte and its type name. See
//! [`crate::hir::Sites::show`] and [`crate::Tests::parse_output`].
//!
//! The default reports failures together. [`Reporting::Each`] streams every
//! result so a runner can identify where execution stopped.

use crate::Expectation;
use crate::Symbol;
use crate::analysis::ResolvedPackage;
use crate::ast::{BinaryOp, Span};
use crate::context::Context;
use crate::hir as h;
use crate::host::Main;
use crate::modules::LoadedProgram;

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
/// Introduces each displayed comparison operand.
pub(crate) const UNIT: u8 = 0x1f;

/// A space in the generated entry name prevents source references.
pub(crate) fn main(loaded: &mut LoadedProgram) -> Main {
    let entry = loaded.module(loaded.entry);
    let name = format!("{}$$expect main!", loaded.symbols.text(entry.namespace));
    Main {
        module: loaded.entry,
        symbol: loaded.symbols.intern(&name),
    }
}

struct IndexedExpectation {
    symbol: Symbol,
    expectation: Expectation,
}

struct ExpectationRecord {
    symbol: Symbol,
    record: Record,
    source: RecordSource,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RecordSource {
    Predicate,
    Comparison,
}

pub(crate) fn add_runner(
    mut package: ResolvedPackage,
    main: Main,
    reporting: Reporting,
) -> (ResolvedPackage, Vec<Expectation>) {
    let expectations = enter(&mut package.program, &mut package.context, &main, reporting);
    package.main = Some(main);
    (package, expectations)
}

fn enter(
    program: &mut h::Program,
    cx: &mut Context,
    main: &Main,
    reporting: Reporting,
) -> Vec<Expectation> {
    let indexed = collect_expectations(program, cx);
    let mut records = Vec::with_capacity(indexed.len());
    for (at, expectation) in indexed.iter().enumerate() {
        let record = Record {
            number: at + 1,
            reporting,
        };
        let symbol = expectation.symbol;
        let source = if shows_sides(program, cx, symbol, &record) {
            RecordSource::Comparison
        } else {
            RecordSource::Predicate
        };
        records.push(ExpectationRecord {
            symbol,
            record,
            source,
        });
    }
    let clause = entry(cx, main, &records, reporting);
    let spelling = cx.symbols.intern("expect main!");
    let signature = cx
        .host()
        .main_signature(program, clause.span, main.symbol, spelling);
    let module = program
        .modules
        .iter_mut()
        .find(|module| module.source == main.module)
        .expect("the entry module was resolved");
    module.items.extend(signature);
    module.items.push(h::Item::Clause(clause));
    indexed.into_iter().map(|entry| entry.expectation).collect()
}

fn collect_expectations(program: &h::Program, cx: &Context) -> Vec<IndexedExpectation> {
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
            expectations.push(IndexedExpectation {
                symbol: expectation,
                expectation: Expectation {
                    location: cx.location(module.source, span),
                    example_of,
                },
            });
        }
    }
    expectations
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

fn shows_sides(
    program: &mut h::Program,
    cx: &mut Context,
    expectation: Symbol,
    record: &Record,
) -> bool {
    let str_ = cx.prelude.str_;
    let defines =
        |item: &h::Item| matches!(item, h::Item::Clause(clause) if clause.name == expectation);
    let Some(module) = program
        .modules
        .iter_mut()
        .find(|module| module.items.iter().any(defines))
    else {
        return false;
    };
    let mut shown = false;
    for item in &mut module.items {
        if let h::Item::Clause(clause) = item
            && clause.name == expectation
        {
            shown |= record_comparison(clause, cx, record);
        }
    }
    if shown {
        for item in &mut module.items {
            if let h::Item::Signature(signature) = item
                && signature.name == expectation
            {
                signature.result = h::Type::Named(str_, Vec::new());
            }
        }
    }
    shown
}

const fn compares(operator: BinaryOp) -> bool {
    matches!(
        operator,
        BinaryOp::Equal
            | BinaryOp::NotEqual
            | BinaryOp::Less
            | BinaryOp::LessEqual
            | BinaryOp::Greater
            | BinaryOp::GreaterEqual
    )
}

/// Bind both operands before comparing so diagnostics can display each value
/// without reevaluating it.
fn record_comparison(clause: &mut h::Clause, cx: &mut Context, record: &Record) -> bool {
    let inspect = cx.symbols.intern("inspect");
    let locals = clause.locals;
    let last = last_line(&mut clause.body.result);
    if !matches!(last.kind, h::ExprKind::Binary(operator, ..) if compares(operator)) {
        return false;
    }
    let placeholder = h::ExprKind::Tuple(Vec::new());
    let h::ExprKind::Binary(operator, first, second) =
        std::mem::replace(&mut last.kind, placeholder)
    else {
        unreachable!("matched above")
    };
    let both = Sides {
        left: Operand {
            span: first.span,
            local: h::LocalId(locals),
        },
        right: Operand {
            span: second.span,
            local: h::LocalId(locals + 1),
        },
        inspect,
    };
    let span = last.span;
    let pair = cx
        .sites
        .expr(span, h::ExprKind::Tuple(vec![*first, *second]));
    if matches!(operator, BinaryOp::Equal | BinaryOp::NotEqual) {
        cx.sites.compare(pair.site);
    }
    let arm = arm(&mut cx.sites, span, operator, &both, record);
    last.kind = h::ExprKind::Match(Box::new(pair), vec![arm]);
    clause.locals += 2;
    true
}

fn arm(
    sites: &mut h::Sites,
    span: Span,
    operator: BinaryOp,
    both: &Sides,
    record: &Record,
) -> h::Arm {
    let x = sites.expr(both.left.span, h::ExprKind::Local(both.left.local));
    let y = sites.expr(both.right.span, h::ExprKind::Local(both.right.local));
    let compared = sites.expr(
        span,
        h::ExprKind::Binary(operator, Box::new(x), Box::new(y)),
    );
    let passed = sites.expr(span, text(record.passed()));
    let failed = failed(sites, span, both, record);
    let result = sites.expr(
        span,
        h::ExprKind::If(Box::new(compared), Box::new(passed), Box::new(failed)),
    );
    let pattern = h::Pattern::Tuple(vec![
        h::Pattern::Bind(both.left.local),
        h::Pattern::Bind(both.right.local),
    ]);
    h::Arm {
        pattern,
        pattern_span: span,
        guard: None,
        body: result,
    }
}

struct Sides {
    left: Operand,
    right: Operand,
    inspect: Symbol,
}

struct Operand {
    span: Span,
    local: h::LocalId,
}

fn last_line(mut result: &mut h::Expr) -> &mut h::Expr {
    while matches!(result.kind, h::ExprKind::Block(_)) {
        let h::ExprKind::Block(body) = &mut result.kind else {
            unreachable!("matched above")
        };
        result = &mut body.result;
    }
    result
}

fn text(bytes: Vec<u8>) -> h::ExprKind {
    if bytes.is_empty() {
        return h::ExprKind::String(Vec::new());
    }
    h::ExprKind::String(vec![h::StringPart::Text(bytes)])
}

/// A failed comparison appends both operands to its record.
fn failed(sites: &mut h::Sites, span: Span, both: &Sides, record: &Record) -> h::Expr {
    let mut side = |local, place| {
        let value = sites.expr(place, h::ExprKind::Local(local));
        let written = sites.expr(
            place,
            h::ExprKind::Method(Box::new(value), both.inspect, place, Vec::new()),
        );
        sites.show(written.site);
        h::StringPart::Splice(written)
    };
    let first = side(both.left.local, both.left.span);
    let second = side(both.right.local, both.right.span);
    let opening = [format!("{}-", record.number).into_bytes(), vec![UNIT]].concat();
    let parts = vec![
        h::StringPart::Text(opening),
        first,
        h::StringPart::Text(vec![UNIT]),
        second,
        h::StringPart::Text(vec![RECORD]),
    ];
    sites.expr(span, h::ExprKind::String(parts))
}

/// The runner reads the results from records even when the program exits
/// successfully.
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
    records: &[ExpectationRecord],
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
    let parts = records
        .iter()
        .map(|record| {
            let build_record_expression = build_record_expression(sites, span, record, select);
            h::StringPart::Splice(build_record_expression)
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

/// Bound the nesting of string joins for packages with many expectations.
const GROUP: usize = 64;

/// Join batches of [`GROUP`] records to reduce recursion depth without changing
/// output.
fn grouped(sites: &mut h::Sites, span: Span, mut parts: Vec<h::StringPart>) -> Vec<h::StringPart> {
    while parts.len() > GROUP {
        let mut groups = Vec::with_capacity(parts.len().div_ceil(GROUP));
        let mut parts_left = parts.into_iter().peekable();
        while parts_left.peek().is_some() {
            let group: Vec<_> = parts_left.by_ref().take(GROUP).collect();
            groups.push(h::StringPart::Splice(
                sites.expr(span, h::ExprKind::String(group)),
            ));
        }
        parts = groups;
    }
    parts
}

/// A comparison can return its own record. Interpret other expectations as
/// booleans.
fn build_record_expression(
    sites: &mut h::Sites,
    span: Span,
    ExpectationRecord {
        symbol,
        record,
        source,
    }: &ExpectationRecord,
    select: Symbol,
) -> h::Expr {
    let called = sites.expr(span, h::ExprKind::Global(*symbol));
    let result = sites.expr(span, h::ExprKind::Call(Box::new(called), Vec::new()));
    if *source == RecordSource::Comparison {
        return result;
    }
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
