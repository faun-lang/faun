//! Checks pattern matching against a model, on functions drawn at random.
//!
//! Each function takes one or two of `Bool`, `Nat`, `List(Bool)` and `Opt`,
//! written as clauses, as one `is ( arms )`, or as a chain of `if`s. Clauses
//! and arms with the same patterns share them, each with its guard. Where
//! some sampled value is matched by no clause without a guard, checking must
//! reject the function; otherwise each value must return the clause the model
//! picks. A clause or arm the model never reaches is dropped first, since
//! checking rejects one. The coverage check and pattern compilation are each held to the
//! model rather than to each other: planning trusts that a way checking found
//! covered is one no value takes, and a disagreement would be a program that
//! compiles and never returns.

use std::collections::HashMap;
use std::fmt::Write as _;

use crate::support::{Exited, Package, run_file};
use faun_x86_64_linux::X86_64_LINUX;

/// `FAUN_PATTERN_CASES` overrides this.
const CASES: usize = 120;

const BATCH: usize = 12;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Bool,
    Nat,
    List,
    Opt,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Value {
    Bool(bool),
    Nat(u32),
    List(Vec<bool>),
    Opt(Option<u32>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Pattern {
    Wild,
    Bind(String),
    Bool(bool),
    Num(u32),
    Succ(Box<Self>),
    Nil,
    Head(Box<Self>, Option<String>),
    Last(Box<Self>),
    One(Box<Self>),
    Two(Box<Self>, Box<Self>),
    LastTwo(Box<Self>, Box<Self>),
    Some(Box<Self>),
    None,
    /// The alternatives bind nothing.
    Or(Vec<Self>),
}

#[derive(Clone, Debug)]
enum Guard {
    IsTrue(String),
    Above(String, u32),
    IsSomeAbove {
        name: String,
        inner: String,
        bound: u32,
    },
}

struct Clause {
    patterns: Vec<Pattern>,
    guard: Option<Guard>,
}

struct Function {
    name: String,
    parameters: Vec<Ty>,
    clauses: Vec<Clause>,
    form: Form,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    Clauses,
    Arms,
    Chain,
}

/// Draws the same numbers each run.
struct Draw(u64);

impl Draw {
    const fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound).expect("a small bound"))
            .expect("below a usize")
    }

    fn weighted(&mut self, choices: &[usize]) -> usize {
        let total = choices.iter().sum();
        let mut at = self.below(total);
        for (index, &weight) in choices.iter().enumerate() {
            if at < weight {
                return index;
            }
            at -= weight;
        }
        unreachable!("the draw is below the total")
    }
}

struct Binding<'a> {
    draw: &'a mut Draw,
    bound: Vec<Bound>,
}

#[derive(Clone)]
struct Bound {
    name: String,
    ty: Ty,
}

impl Binding<'_> {
    fn name(&mut self, ty: Ty) -> String {
        let name = format!("v{}", self.bound.len());
        self.bound.push(Bound {
            name: name.clone(),
            ty,
        });
        name
    }

    fn pattern(&mut self, ty: Ty, depth: usize) -> Pattern {
        if ty != Ty::List && depth > 0 && self.draw.below(8) == 0 {
            return self.alternatives(ty, depth - 1);
        }
        match ty {
            Ty::Bool => match self.draw.weighted(&[2, 1, 2, 2]) {
                0 => Pattern::Wild,
                1 => Pattern::Bind(self.name(Ty::Bool)),
                choice => Pattern::Bool(choice == 2),
            },
            Ty::Nat => match self.draw.weighted(&[2, 1, 3, usize::from(depth > 0) * 2]) {
                0 => Pattern::Wild,
                1 => Pattern::Bind(self.name(Ty::Nat)),
                2 => Pattern::Num([0, 1, 2, 3, 70][self.draw.below(5)]),
                _ => Pattern::Succ(Box::new(self.pattern(Ty::Nat, depth - 1))),
            },
            Ty::List => self.list(),
            Ty::Opt => match self.draw.weighted(&[1, 1, 3, 2]) {
                0 => Pattern::Wild,
                1 => Pattern::Bind(self.name(Ty::Opt)),
                2 => Pattern::Some(Box::new(self.pattern(Ty::Nat, depth))),
                _ => Pattern::None,
            },
        }
    }

    fn list(&mut self) -> Pattern {
        let element = |binding: &mut Self| Box::new(binding.pattern(Ty::Bool, 0));
        match self.draw.weighted(&[1, 1, 2, 2, 2, 1, 1, 1]) {
            0 => Pattern::Wild,
            1 => Pattern::Bind(self.name(Ty::List)),
            2 => Pattern::Nil,
            3 => {
                let head = element(self);
                let rest = (self.draw.below(2) == 0).then(|| self.name(Ty::List));
                Pattern::Head(head, rest)
            }
            4 => Pattern::Last(element(self)),
            5 => Pattern::One(element(self)),
            6 => Pattern::Two(element(self), element(self)),
            _ => Pattern::LastTwo(element(self), element(self)),
        }
    }

    /// The alternatives bind nothing, as each must bind what the others do.
    fn alternatives(&mut self, ty: Ty, depth: usize) -> Pattern {
        let bound = std::mem::take(&mut self.bound);
        let count = 2 + self.draw.below(2);
        let each = (0..count)
            .map(|_| unbind(self.pattern(ty, depth)))
            .collect();
        self.bound = bound;
        Pattern::Or(each)
    }

    fn guard(&mut self) -> Option<Guard> {
        let guardable: Vec<Bound> = self
            .bound
            .iter()
            .filter(|bound| bound.ty != Ty::List)
            .cloned()
            .collect();
        if guardable.is_empty() {
            return None;
        }
        let Bound { name, ty } = guardable[self.draw.below(guardable.len())].clone();
        let bound = [0, 1, 3, 70][self.draw.below(4)];
        Some(match ty {
            Ty::Bool => Guard::IsTrue(name),
            Ty::Nat => Guard::Above(name, bound),
            Ty::Opt => Guard::IsSomeAbove {
                name,
                inner: format!("m{}", self.bound.len()),
                bound,
            },
            Ty::List => unreachable!("generated guards must exclude list bindings"),
        })
    }
}

fn unbind(pattern: Pattern) -> Pattern {
    let inner = |inner: Box<Pattern>| Box::new(unbind(*inner));
    match pattern {
        Pattern::Bind(_) => Pattern::Wild,
        Pattern::Succ(p) => Pattern::Succ(inner(p)),
        Pattern::Head(head, _) => Pattern::Head(inner(head), None),
        Pattern::Last(p) => Pattern::Last(inner(p)),
        Pattern::One(p) => Pattern::One(inner(p)),
        Pattern::Two(p, q) => Pattern::Two(inner(p), inner(q)),
        Pattern::LastTwo(p, q) => Pattern::LastTwo(inner(p), inner(q)),
        Pattern::Some(p) => Pattern::Some(inner(p)),
        Pattern::Or(each) => Pattern::Or(each.into_iter().map(unbind).collect()),
        other => other,
    }
}

fn draw_function(draw: &mut Draw, name: String) -> Function {
    let parameters: Vec<Ty> = (0..=draw.below(2))
        .map(|_| [Ty::Bool, Ty::Nat, Ty::List, Ty::Opt][draw.below(4)])
        .collect();
    let mut clauses: Vec<Clause> = (0..=draw.below(6))
        .flat_map(|_| draw_clauses(draw, &parameters))
        .collect();
    // Half end taking anything, so that half are likely to cover every case.
    let ends_taking_anything = draw.below(2) == 0;
    if ends_taking_anything {
        clauses.push(Clause {
            patterns: vec![Pattern::Wild; parameters.len()],
            guard: None,
        });
    }
    let has_list_end = clauses
        .iter()
        .flat_map(|clause| &clause.patterns)
        .any(|pattern| matches!(pattern, Pattern::Last(_) | Pattern::LastTwo(..)));
    let form = match draw.below(3) {
        _ if has_list_end => Form::Clauses,
        1 => Form::Arms,
        2 if ends_taking_anything => Form::Chain,
        _ => Form::Clauses,
    };
    Function {
        name,
        parameters,
        clauses,
        form,
    }
}

/// After a guarded clause, others may share its patterns.
fn draw_clauses(draw: &mut Draw, parameters: &[Ty]) -> Vec<Clause> {
    let mut binding = Binding {
        draw,
        bound: Vec::new(),
    };
    let patterns: Vec<Pattern> = parameters
        .iter()
        .map(|&ty| binding.pattern(ty, 2))
        .collect();
    let mut clauses = Vec::new();
    let mut is_guarded = binding.draw.below(3) == 0;
    loop {
        let guard = if is_guarded { binding.guard() } else { None };
        let ends = guard.is_none() || binding.draw.below(2) == 0;
        clauses.push(Clause {
            patterns: patterns.clone(),
            guard,
        });
        if ends {
            return clauses;
        }
        is_guarded = binding.draw.below(2) == 0;
    }
}

const fn spell_type(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "Bool",
        Ty::Nat => "Nat",
        Ty::List => "List(Bool)",
        Ty::Opt => "Opt",
    }
}

fn spell_pattern(pattern: &Pattern) -> String {
    let one = |inner: &Pattern| spell_pattern(inner);
    match pattern {
        Pattern::Wild => "_".to_owned(),
        Pattern::Bind(name) => name.clone(),
        Pattern::Bool(value) => if *value { "True" } else { "False" }.to_owned(),
        Pattern::Num(number) => number.to_string(),
        Pattern::Succ(inner) => format!("Succ({})", one(inner)),
        Pattern::Nil => "[]".to_owned(),
        Pattern::Head(head, rest) => {
            format!("[{}, *{}]", one(head), rest.as_deref().unwrap_or("_"))
        }
        Pattern::Last(last) => format!("[*_, {}]", one(last)),
        Pattern::One(only) => format!("[{}]", one(only)),
        Pattern::Two(first, second) => format!("[{}, {}]", one(first), one(second)),
        Pattern::LastTwo(first, second) => format!("[*_, {}, {}]", one(first), one(second)),
        Pattern::Some(inner) => format!("Some({})", one(inner)),
        Pattern::None => "None".to_owned(),
        Pattern::Or(each) => format!("({})", join_parts(each.iter().map(spell_pattern), " | ")),
    }
}

fn join_parts(parts: impl Iterator<Item = String>, between: &str) -> String {
    parts.collect::<Vec<_>>().join(between)
}

fn join_as_tuple(parts: impl Iterator<Item = String>) -> String {
    let parts: Vec<_> = parts.collect();
    match parts.as_slice() {
        [one] => one.clone(),
        many => format!("({})", many.join(", ")),
    }
}

fn spell_guard(guard: &Guard) -> String {
    match guard {
        Guard::IsTrue(name) => name.clone(),
        Guard::Above(name, bound) => format!("{name} > {bound}"),
        Guard::IsSomeAbove { name, inner, bound } => {
            format!("{name} is Some({inner}) & {inner} > {bound}")
        }
    }
}

fn spell_guard_after(clause: &Clause, lead: &str) -> String {
    clause
        .guard
        .as_ref()
        .map(|guard| format!(" {lead} {}", spell_guard(guard)))
        .unwrap_or_default()
}

fn shares_patterns(clauses: &[Clause], at: usize) -> bool {
    at > 0 && clauses[at - 1].guard.is_some() && clauses[at - 1].patterns == clauses[at].patterns
}

/// The result of a clause or an arm after its patterns, or after the guard of
/// the one whose patterns it shares.
fn spell_result(clause: &Clause, at: usize, unguarded: &str) -> String {
    clause.guard.as_ref().map_or_else(
        || format!("{unguarded} {at}"),
        |guard| format!("if {} then {at}", spell_guard(guard)),
    )
}

fn spell_function(function: &Function) -> String {
    let types = function
        .parameters
        .iter()
        .map(|&ty| spell_type(ty).to_owned());
    let mut written = format!("{} : {} -> Nat\n", function.name, join_as_tuple(types));
    let names = || (0..function.parameters.len()).map(|at| format!("a{at}"));
    let head = format!("{}({})", function.name, join_parts(names(), ", "));
    let subject = join_as_tuple(names());
    match function.form {
        Form::Clauses => {
            for (at, clause) in function.clauses.iter().enumerate() {
                let patterns = join_parts(clause.patterns.iter().map(spell_pattern), ", ");
                let line = if shares_patterns(&function.clauses, at) {
                    format!("  {}", spell_result(clause, at, "else"))
                } else {
                    let result = spell_result(clause, at, "->");
                    format!("{}({patterns}) {result}", function.name)
                };
                writeln!(written, "{line}").expect("writing to a string");
            }
        }
        Form::Arms => written.push_str(&spell_arms(function, &head, &subject)),
        Form::Chain => written.push_str(&spell_chain(function, &head, &subject)),
    }
    written
}

fn spell_tested(clause: &Clause) -> String {
    join_as_tuple(clause.patterns.iter().map(spell_pattern))
}

fn spell_arms(function: &Function, head: &str, subject: &str) -> String {
    let mut written = format!("{head} -> {subject} is (\n");
    for (at, clause) in function.clauses.iter().enumerate() {
        let line = if shares_patterns(&function.clauses, at) {
            format!("    {}", spell_result(clause, at, "else"))
        } else {
            let result = spell_result(clause, at, "then");
            format!("  {} {result}", spell_tested(clause))
        };
        writeln!(written, "{line}").expect("writing to a string");
    }
    written.push_str(")\n");
    written
}

fn spell_chain(function: &Function, head: &str, subject: &str) -> String {
    let tests = &function.clauses[..function.clauses.len() - 1];
    let mut written = format!("{head} ->");
    for (at, clause) in tests.iter().enumerate() {
        let guard = spell_guard_after(clause, "&");
        write!(
            written,
            " if {subject} is {}{guard} then {at}",
            spell_tested(clause)
        )
        .expect("writing to a string");
    }
    let otherwise = if tests.is_empty() { "" } else { " else" };
    writeln!(written, "{otherwise} {}", tests.len()).expect("writing to a string");
    written
}

fn spell_value(value: &Value) -> String {
    let spell_bool = |value: bool| if value { "True" } else { "False" }.to_owned();
    match value {
        Value::Bool(value) => spell_bool(*value),
        Value::Nat(number) => number.to_string(),
        Value::List(elements) => format!(
            "[{}]",
            join_parts(elements.iter().map(|&e| spell_bool(e)), ", ")
        ),
        Value::Opt(None) => "None".to_owned(),
        Value::Opt(Some(number)) => format!("Some({number})"),
    }
}

/// Holds at least one value in each part the drawn patterns tell apart: the
/// numerals they name and those beside them, two successors deep, and every
/// list as long as a pattern reads into from either end, and one more.
fn sample(ty: Ty) -> Vec<Value> {
    const NATURALS: [u32; 9] = [0, 1, 2, 3, 4, 69, 70, 71, 200];
    match ty {
        Ty::Bool => vec![Value::Bool(false), Value::Bool(true)],
        Ty::Nat => NATURALS.into_iter().map(Value::Nat).collect(),
        Ty::List => (0..=3)
            .flat_map(|length| {
                (0..1_u32 << length).map(move |bits| {
                    Value::List((0..length).map(|at| bits >> at & 1 == 1).collect())
                })
            })
            .collect(),
        Ty::Opt => std::iter::once(Value::Opt(None))
            .chain(NATURALS.into_iter().map(|number| Value::Opt(Some(number))))
            .collect(),
    }
}

fn sample_arguments(parameters: &[Ty]) -> Vec<Vec<Value>> {
    parameters.iter().fold(vec![Vec::new()], |prefixes, &ty| {
        prefixes
            .iter()
            .flat_map(|before| {
                sample(ty).into_iter().map(move |value| {
                    let mut after = before.clone();
                    after.push(value);
                    after
                })
            })
            .collect()
    })
}

fn matches(pattern: &Pattern, value: &Value, bound: &mut HashMap<String, Value>) -> bool {
    match (pattern, value) {
        (Pattern::Wild, _) | (Pattern::None, Value::Opt(None)) => true,
        (Pattern::Bind(name), _) => {
            bound.insert(name.clone(), value.clone());
            true
        }
        (Pattern::Bool(expected), Value::Bool(found)) => expected == found,
        (Pattern::Num(expected), Value::Nat(found)) => expected == found,
        (Pattern::Succ(inner), Value::Nat(found)) => {
            *found > 0 && matches(inner, &Value::Nat(found - 1), bound)
        }
        (Pattern::Some(inner), Value::Opt(Some(found))) => {
            matches(inner, &Value::Nat(*found), bound)
        }
        (Pattern::Or(each), _) => each.iter().any(|pattern| matches(pattern, value, bound)),
        (_, Value::List(elements)) => matches_list(pattern, elements, bound),
        _ => false,
    }
}

fn matches_list(pattern: &Pattern, elements: &[bool], bound: &mut HashMap<String, Value>) -> bool {
    let mut element =
        |pattern: &Pattern, at: usize| matches(pattern, &Value::Bool(elements[at]), bound);
    let length = elements.len();
    match pattern {
        Pattern::Nil => length == 0,
        Pattern::Head(head, rest) => {
            if length == 0 {
                return false;
            }
            let matched = element(head, 0);
            if let Some(rest) = rest {
                bound.insert(rest.clone(), Value::List(elements[1..].to_vec()));
            }
            matched
        }
        Pattern::Last(last) => length > 0 && element(last, length - 1),
        Pattern::One(only) => length == 1 && element(only, 0),
        Pattern::Two(first, second) => length == 2 && element(first, 0) && element(second, 1),
        Pattern::LastTwo(first, second) => {
            length >= 2 && element(first, length - 2) && element(second, length - 1)
        }
        _ => false,
    }
}

fn is_guard_satisfied(guard: &Guard, bound: &HashMap<String, Value>) -> bool {
    match guard {
        Guard::IsTrue(name) => bound[name] == Value::Bool(true),
        Guard::Above(name, expected) => {
            matches!(bound[name], Value::Nat(found) if found > *expected)
        }
        Guard::IsSomeAbove {
            name,
            bound: expected,
            ..
        } => {
            matches!(bound[name], Value::Opt(Some(found)) if found > *expected)
        }
    }
}

/// Counts a list's end that tests its elements as covering nothing whole, as
/// checking reads it only as a test.
fn is_covering(pattern: &Pattern) -> bool {
    let anything = |inner: &Pattern| matches!(inner, Pattern::Wild | Pattern::Bind(_));
    match pattern {
        Pattern::Last(last) => anything(last),
        Pattern::LastTwo(first, second) => anything(first) && anything(second),
        Pattern::Succ(inner)
        | Pattern::Some(inner)
        | Pattern::One(inner)
        | Pattern::Head(inner, _) => is_covering(inner),
        Pattern::Two(first, second) => is_covering(first) && is_covering(second),
        Pattern::Or(each) => each.iter().all(is_covering),
        _ => true,
    }
}

struct Modelled {
    answering: Option<usize>,
    covered: bool,
}

fn evaluate_model(function: &Function, values: &[Value]) -> Modelled {
    let mut result = None;
    let mut covered = false;
    for (at, clause) in function.clauses.iter().enumerate() {
        let mut bound = HashMap::new();
        let matched = clause
            .patterns
            .iter()
            .zip(values)
            .all(|(pattern, value)| matches(pattern, value, &mut bound));
        if !matched {
            continue;
        }
        covered |= clause.guard.is_none() && clause.patterns.iter().all(is_covering);
        let is_admitted = clause
            .guard
            .as_ref()
            .is_none_or(|guard| is_guard_satisfied(guard, &bound));
        if result.is_none() && is_admitted {
            result = Some(at);
        }
    }
    Modelled {
        answering: result,
        covered,
    }
}

/// Drops the clauses and arms no value reaches, which checking rejects. What is
/// left must be accepted, so a clause wrongly called unreachable is found. An
/// `if` chain may keep its own.
fn without_unreachable(mut function: Function) -> Function {
    if function.form == Form::Chain {
        return function;
    }
    let mut waiting = sample_arguments(&function.parameters);
    function.clauses.retain(|clause| {
        let is_matched = |values: &Vec<Value>| {
            let mut bound = HashMap::new();
            clause
                .patterns
                .iter()
                .zip(values)
                .all(|(pattern, value)| matches(pattern, value, &mut bound))
        };
        let is_reached = waiting.iter().any(is_matched);
        if clause.guard.is_none() {
            waiting.retain(|values| !is_matched(values));
        }
        is_reached
    });
    function
}

fn write_program(functions: &[&Function], spell_calls: impl Fn(&Function) -> String) -> String {
    let mut written = "import std {Succ}\n\nOpt : [Some(Nat), None]\n\n".to_owned();
    for function in functions {
        written.push_str(&spell_function(function));
        written.push('\n');
    }
    written.push_str("main! : Host => []\nmain!(host) -> (\n");
    for function in functions {
        let called = spell_calls(function);
        if !called.is_empty() {
            writeln!(written, "  host.println!([{called}].inspect())")
                .expect("writing to a string");
        }
    }
    written.push_str("  host.exit!(0)\n)\n");
    written
}

fn spell_calls(function: &Function) -> String {
    let each = sample_arguments(&function.parameters)
        .into_iter()
        .map(|values| {
            let spelled = join_parts(values.iter().map(spell_value), ", ");
            format!("{}({spelled})", function.name)
        });
    join_parts(each, ", ")
}

fn check_program(entry: &std::path::Path) -> Result<(), CheckFailure> {
    match std::panic::catch_unwind(|| {
        faun_frontend::lower_to_barb(entry, &faun_driver::platform(&X86_64_LINUX))
    }) {
        Ok(Ok(_)) => Ok(()),
        Ok(Err(error)) => Err(CheckFailure::Rejected(error.message)),
        Err(panic) => Err(CheckFailure::Panicked(panic_message(&*panic))),
    }
}

enum CheckFailure {
    Rejected(String),
    Panicked(String),
}

impl CheckFailure {
    fn message(&self) -> String {
        match self {
            Self::Rejected(message) => message.clone(),
            Self::Panicked(message) => format!("the compiler broke: {message}"),
        }
    }
}

fn panic_message(panic: &(dyn std::any::Any + Send)) -> String {
    panic
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| panic.downcast_ref::<&str>().map(|said| (*said).to_owned()))
        .unwrap_or_default()
}

fn parse_clause_numbers(line: &str) -> Vec<usize> {
    line.trim_matches(|c| c == '[' || c == ']')
        .split(", ")
        .filter(|part| !part.is_empty())
        .map(|part| part.parse().expect("a clause's place"))
        .collect()
}

fn contains_pattern(pattern: &Pattern, expected: &dyn Fn(&Pattern) -> bool) -> bool {
    expected(pattern)
        || match pattern {
            Pattern::Succ(p)
            | Pattern::Head(p, _)
            | Pattern::Last(p)
            | Pattern::One(p)
            | Pattern::Some(p) => contains_pattern(p, expected),
            Pattern::Two(p, q) | Pattern::LastTwo(p, q) => {
                contains_pattern(p, expected) || contains_pattern(q, expected)
            }
            Pattern::Or(each) => each.iter().any(|p| contains_pattern(p, expected)),
            _ => false,
        }
}

/// Drawn functions hold few clauses, so they seldom hold a run of numerals
/// that planning searches rather than asks in turn.
fn build_numeral_run(name: String, form: Form) -> Function {
    let numbered = [2, 0, 3, 1, 2, 70].map(|number| Clause {
        patterns: vec![Pattern::Num(number)],
        guard: None,
    });
    let anything = Clause {
        patterns: vec![Pattern::Wild],
        guard: None,
    };
    Function {
        name,
        parameters: vec![Ty::Nat],
        clauses: numbered.into_iter().chain([anything]).collect(),
        form,
    }
}

/// Rejects a draw missing a case, so a change to the weights cannot quietly
/// stop asking about one.
fn assert_draw_is_complete(functions: &[Function]) {
    let clauses = || functions.iter().flat_map(|function| &function.clauses);
    let is_drawn = |expected: &dyn Fn(&Pattern) -> bool| {
        clauses()
            .flat_map(|clause| &clause.patterns)
            .any(|pattern| contains_pattern(pattern, expected))
    };
    for form in [Form::Clauses, Form::Arms, Form::Chain] {
        let found = functions.iter().any(|function| function.form == form);
        assert!(found, "no {form:?} drawn");
    }
    assert!(is_drawn(&|p| matches!(p, Pattern::Or(_))), "no `|` drawn");
    assert!(
        is_drawn(&|p| matches!(p, Pattern::LastTwo(..))),
        "no end drawn"
    );
    assert!(is_drawn(&|p| matches!(p, Pattern::Num(70))), "no 70 drawn");
    // Four numerals in a row, matched in one place, are searched rather
    // than asked in turn.
    let has_numeral_run = functions.iter().any(|function| {
        (0..function.parameters.len()).any(|at| {
            (0..4).all(|number| {
                function
                    .clauses
                    .iter()
                    .any(|clause| matches!(clause.patterns[at], Pattern::Num(n) if n == number))
            })
        })
    });
    assert!(has_numeral_run, "no run of four numerals drawn");
    let has_is_guard =
        clauses().any(|clause| matches!(clause.guard, Some(Guard::IsSomeAbove { .. })));
    assert!(has_is_guard, "no `is` guard drawn");
}

fn find_uncovered(function: &Function) -> Option<Vec<Value>> {
    sample_arguments(&function.parameters)
        .into_iter()
        .find(|values| !evaluate_model(function, values).covered)
}

fn check_rejected_as_uncovering(function: &Function, values: &[Value]) -> Option<String> {
    let package = Package::new(
        &format!("patterns-{}", function.name),
        &write_program(&[function], |_| String::new()),
    );
    let said = match check_program(&package.entry()) {
        Err(CheckFailure::Rejected(message)) if message.contains("does not handle every") => {
            return None;
        }
        Err(error) => format!("refused as `{}`", error.message()),
        Ok(()) => "accepted".to_owned(),
    };
    Some(format!(
        "{}{said}, where it does not cover {values:?}",
        spell_function(function)
    ))
}

fn check_results_as_modelled(batch: usize, functions: &[&Function]) -> Vec<String> {
    let source = write_program(functions, spell_calls);
    let package = Package::new(&format!("patterns-batch-{batch}"), &source);
    if let Err(error) = check_program(&package.entry()) {
        let first = functions.iter().find(|function| {
            let alone = Package::new(
                &format!("patterns-alone-{}", function.name),
                &write_program(&[function], |_| String::new()),
            );
            check_program(&alone.entry()).is_err()
        });
        let written = first.map_or_else(String::new, |function| spell_function(function));
        return vec![format!(
            "{written}refused as `{}`, where it covers every case",
            error.message()
        )];
    }
    let Ok(Exited { status, written }) =
        std::panic::catch_unwind(|| run_file(&package.entry(), &[]))
    else {
        return vec![format!("{source}broke where it ran")];
    };
    assert_eq!(status, 0, "{source}");
    functions
        .iter()
        .zip(written.lines())
        .filter_map(|(function, line)| compare_results(function, line))
        .collect()
}

fn compare_results(function: &Function, line: &str) -> Option<String> {
    let values = sample_arguments(&function.parameters);
    let found = parse_clause_numbers(line);
    let expected = values.iter().map(|values| {
        evaluate_model(function, values)
            .answering
            .expect("a covered value must produce a result")
    });
    let mismatch = values
        .iter()
        .zip(found.iter().zip(expected))
        .find(|(_, (said, expected))| **said != *expected);
    if let Some((values, (said, expected))) = mismatch {
        return Some(format!(
            "{}answers {values:?} by clause {said}, where clause {expected} matches first",
            spell_function(function)
        ));
    }
    (found.len() != values.len()).then(|| {
        format!(
            "{}answered {} values of {}",
            spell_function(function),
            found.len(),
            values.len()
        )
    })
}

#[test]
fn clauses_match_patterns() {
    let cases = std::env::var("FAUN_PATTERN_CASES")
        .ok()
        .and_then(|cases| cases.parse().ok())
        .unwrap_or(CASES);
    let mut draw = Draw(0x9e37_79b9_7f4a_7c15);
    let mut functions: Vec<Function> = (0..cases)
        .map(|at| draw_function(&mut draw, format!("f{at}")))
        .collect();
    functions.extend(
        [Form::Clauses, Form::Arms, Form::Chain]
            .into_iter()
            .enumerate()
            .map(|(at, form)| build_numeral_run(format!("s{at}"), form)),
    );
    assert_draw_is_complete(&functions);
    let mut wrong = Vec::new();
    let mut covering = Vec::new();
    for function in functions {
        match find_uncovered(&function) {
            // The coverage check can need a catch-all the model does not.
            None => covering.extend(
                Some(without_unreachable(function)).filter(|left| find_uncovered(left).is_none()),
            ),
            Some(values) => wrong.extend(check_rejected_as_uncovering(&function, &values)),
        }
    }
    let covering: Vec<_> = covering.iter().collect();
    for (batch, functions) in covering.chunks(BATCH).enumerate() {
        wrong.extend(check_results_as_modelled(batch, functions));
    }
    assert!(
        wrong.is_empty(),
        "{} of {cases} functions disagree with the model:\n\n{}",
        wrong.len(),
        wrong.iter().take(8).cloned().collect::<Vec<_>>().join("\n")
    );
}
