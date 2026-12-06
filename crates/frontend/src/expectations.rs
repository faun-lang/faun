//! The entry `faun test` builds: one that asks every expectation in the
//! entry's package and says which do not hold, and what each comparison
//! that does not hold saw.
//!
//! Resolution has already made each `expect` a definition answering a
//! `Bool`. The test entry is the build's entry in place of the package's
//! `main!`, which is still checked as any definition is, and is what this
//! would be, were its names writable:
//!
//! ```text
//! expect main!(host) ->
//!   host.print!("${expect_1().select("" "1-␞")}${expect_2()}")
//!   host.exit!(0)
//! ```
//!
//! So what it prints is a record for each expectation that does not hold,
//! each ended by a record separator, `␞` (`0x1e`): its number, counted from
//! one across the package in the order its modules were loaded, and `-`.
//! Printing nothing is every one holding. An expectation whose last line
//! is a comparison, `expect a == b` or any of `!=`, `<`, `<=`, `>` and
//! `>=`, answers its record itself, with both sides after it, each after a
//! unit separator, `␟` (`0x1f`):
//!
//! ```text
//! expect_2() -> (a, b) is ((left, right) -> if left == right then "" else "2-␟${left}␟${right}␞")
//! ```
//!
//! A side is written by its `to_str`, and where its type has none, by a
//! nought byte and that type's name, rather than the build being refused:
//! see [`crate::hir::Sites::show`]. [`crate::Tests::parse_output`] reads the
//! records back.
//!
//! [`Reporting::Each`] prints a record for every expectation, a held one's
//! number and `+`, each as soon as it is asked: whoever runs it can tell
//! which expectation was being asked when the program stopped, and what
//! each before it cost. Every expectation is asked whichever others fail,
//! and what the compiler settles while compiling is settled before the
//! program runs.

use crate::Expectation;
use crate::Symbol;
use crate::ast::{BinaryOp, Span};
use crate::context::Context;
use crate::hir as h;
use crate::host::Main;
use crate::modules::LoadedProgram;

/// Which expectations the test entry prints a record of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reporting {
    /// Only those that do not hold, all at once when every one is asked.
    Failures,
    /// Every one, each as soon as it is asked.
    Each,
}

/// Ends each record the test entry prints.
pub(crate) const RECORD: u8 = 0x1e;
/// Comes before each side of a comparison that does not hold.
pub(crate) const UNIT: u8 = 0x1f;

/// The entry a test build enters by: a definition of the entry module that
/// no source can name, since its name holds a space.
pub(crate) fn main(loaded: &mut LoadedProgram) -> Main {
    let entry = loaded.module(loaded.entry);
    let name = format!("{}$$expect main!", loaded.symbols.text(entry.namespace));
    Main {
        module: loaded.entry,
        symbol: loaded.symbols.intern(&name),
    }
}

pub(crate) struct TestProgram {
    pub(crate) program: h::Program,
    pub(crate) expectations: Vec<Expectation>,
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

/// `program` with `main` the test entry, and each expectation it asks, in
/// the order it numbers them.
pub(crate) fn enter(
    mut program: h::Program,
    cx: &mut Context,
    main: &Main,
    reporting: Reporting,
) -> TestProgram {
    let indexed = collect_expectations(&program, cx);
    let mut records = Vec::with_capacity(indexed.len());
    for (at, expectation) in indexed.iter().enumerate() {
        let record = Record {
            number: at + 1,
            reporting,
        };
        let symbol = expectation.symbol;
        let source = if shows_sides(&mut program, cx, symbol, &record) {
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
    let module = program
        .modules
        .iter_mut()
        .find(|module| module.source == main.module)
        .expect("the entry module was resolved");
    module.items.push(
        cx.host()
            .entry_signature(clause.span, main.symbol, spelling),
    );
    module.items.push(h::Item::Clause(clause));
    TestProgram {
        program,
        expectations: indexed.into_iter().map(|entry| entry.expectation).collect(),
    }
}

/// Every expectation in the package, in the order the test entry numbers
/// them, and where each was written and what it is an example of.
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

/// What one expectation's record says.
struct Record {
    number: usize,
    reporting: Reporting,
}

impl Record {
    /// What it prints where it holds.
    fn passed(&self) -> Vec<u8> {
        match self.reporting {
            Reporting::Failures => Vec::new(),
            Reporting::Each => self.ended("+"),
        }
    }

    /// Its number and `mark`, ended.
    fn ended(&self, mark: &str) -> Vec<u8> {
        let mut text = format!("{}{mark}", self.number).into_bytes();
        text.push(RECORD);
        text
    }
}

/// Make `expectation`, where its last line is a comparison, answer its own
/// record, both sides shown where it does not hold; whether it does.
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

/// Whether `operator` compares.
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

/// Make `clause`, an expectation, answer `record` where its last line is a
/// comparison: `a == b` becomes
/// `(a, b) is ((x, y) -> if x == y then held else failed)`, its two
/// locals the clause's next. Whether it was one.
fn record_comparison(clause: &mut h::Clause, cx: &mut Context, record: &Record) -> bool {
    let to_str = cx.symbols.intern("to_str");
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
        to_str,
    };
    let span = last.span;
    let pair = cx
        .sites
        .expr(span, h::ExprKind::Tuple(vec![*first, *second]));
    let arm = arm(&mut cx.sites, span, operator, &both, record);
    last.kind = h::ExprKind::Match(Box::new(pair), vec![arm]);
    clause.locals += 2;
    true
}

/// The one arm of a comparison's record: its sides bound, compared by
/// `operator` as written at `span`, and the record its answer says.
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
        guard: None,
        body: result,
    }
}

/// Where a comparison's two sides were written, the locals they are bound
/// to, and the member that writes each.
struct Sides {
    left: Operand,
    right: Operand,
    to_str: Symbol,
}

struct Operand {
    span: Span,
    local: h::LocalId,
}

/// The last line of `result`, inside any block it is.
fn last_line(mut result: &mut h::Expr) -> &mut h::Expr {
    while matches!(result.kind, h::ExprKind::Block(_)) {
        let h::ExprKind::Block(body) = &mut result.kind else {
            unreachable!("matched above")
        };
        result = &mut body.result;
    }
    result
}

/// A string of `bytes`.
fn text(bytes: Vec<u8>) -> h::ExprKind {
    if bytes.is_empty() {
        return h::ExprKind::String(Vec::new());
    }
    h::ExprKind::String(vec![h::StringPart::Text(bytes)])
}

/// The record of a comparison that does not hold: its number, `-`, and
/// each side by its `to_str`.
fn failed(sites: &mut h::Sites, span: Span, both: &Sides, record: &Record) -> h::Expr {
    let mut side = |local, place| {
        let value = sites.expr(place, h::ExprKind::Local(local));
        let written = sites.expr(
            place,
            h::ExprKind::Method(Box::new(value), both.to_str, place, Vec::new()),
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

/// The host, the entry's one parameter, finishing with status nought.
fn exiting(sites: &mut h::Sites, span: Span, exit: Symbol) -> h::Expr {
    let status = sites.expr(span, h::ExprKind::Number(0u8.into()));
    let receiver = sites.expr(span, h::ExprKind::Local(h::LocalId(0)));
    sites.expr(
        span,
        h::ExprKind::Method(Box::new(receiver), exit, span, vec![status]),
    )
}

/// The test entry's one clause, printing each of `records`.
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

/// How many records one string of the test entry joins. A string's pieces
/// are joined one after another, each join holding the ones before it, so
/// a string of a record for each of a package's hundreds of expectations
/// would nest as deep as it has records, and every pass that walks it
/// would recurse as deep.
const GROUP: usize = 64;

/// `parts` as one string's, in groups of [`GROUP`], each group a string of
/// its own spliced into the next, so the joins nest no deeper than a
/// group's records and the groups' count. Joining is associative, so the
/// text is the same.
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

/// What `expectation` prints: its own answer where it `shows` its sides,
/// and otherwise its `Bool` read as `record` says.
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

/// A line of the test entry printing `line`, handed the host as its first
/// local.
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
        value: printed,
    }
}
