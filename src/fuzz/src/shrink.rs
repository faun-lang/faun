//! Reduces a program that fails to a small one that still does.
//!
//! Start at [`shrink`]. Each step removes a part of the program, such as a
//! statement or a match arm, or replaces an expression by a smaller one of the
//! same type. The steps change the generator's typed program, so types still
//! match.
//!
//! A step can remove a name that is still used. The program then fails to
//! compile, the test reports that the failure is gone, and the step is undone.

use crate::program::{
    Arm, Binding, Declared, Expr, Kind, Leave, Line, ListPattern, Pattern, Program, Statement,
};

/// Reduces `program` until no step gives a smaller program that still fails.
/// Stops early if `fails` returns `None`.
pub(crate) fn shrink(
    program: &Program,
    fails: &mut dyn FnMut(&Program) -> Option<bool>,
) -> Program {
    let mut smallest = program.clone();
    loop {
        let before = smallest.clone();
        for pass in [
            without_statements,
            without_helpers,
            without_clauses,
            with_smaller_exprs,
            with_smaller_patterns,
            without_types,
        ] {
            match pass(&smallest, fails) {
                Some(smaller) => smallest = smaller,
                None => return smallest,
            }
        }
        if smallest == before {
            return smallest;
        }
    }
}

type Test<'a> = &'a mut dyn FnMut(&Program) -> Option<bool>;

/// Tries removing each of the program's `count(program)` parts. It starts with
/// the last, so that the uses of a name are removed before its binding.
fn without_each(
    program: &Program,
    fails: Test<'_>,
    count: fn(&Program) -> usize,
    remove: fn(&mut Program, usize),
) -> Option<Program> {
    let mut smallest = program.clone();
    for index in (0..count(program)).rev() {
        let mut trial = smallest.clone();
        remove(&mut trial, index);
        if fails(&trial)? {
            smallest = trial;
        }
    }
    Some(smallest)
}

fn without_statements(program: &Program, fails: Test<'_>) -> Option<Program> {
    without_each(
        program,
        fails,
        |program| program.main.len(),
        |program, index| {
            program.main.remove(index);
        },
    )
}

fn without_helpers(program: &Program, fails: Test<'_>) -> Option<Program> {
    without_each(
        program,
        fails,
        |program| program.helpers.len(),
        |program, index| {
            program.helpers.remove(index);
        },
    )
}

/// Removes declared types, starting with the last. No other type can name that
/// one.
fn without_types(program: &Program, fails: Test<'_>) -> Option<Program> {
    let mut smallest = program.clone();
    while !smallest.types.is_empty() {
        let mut trial = smallest.clone();
        trial.types.pop();
        if !fails(&trial)? {
            break;
        }
        smallest = trial;
    }
    Some(smallest)
}

fn without_clauses(program: &Program, fails: Test<'_>) -> Option<Program> {
    let mut smallest = program.clone();
    for helper in 0..program.helpers.len() {
        for clause in (0..program.helpers[helper].clauses.len()).rev() {
            let mut trial = smallest.clone();
            trial.helpers[helper].clauses.remove(clause);
            if !trial.helpers[helper].clauses.is_empty() && fails(&trial)? {
                smallest = trial;
            }
        }
    }
    Some(smallest)
}

fn with_smaller_exprs(program: &Program, fails: Test<'_>) -> Option<Program> {
    let mut smallest = program.clone();
    let mut index = 0;
    while let Some(found) = nth(&smallest, index) {
        let smaller = candidates(&found, &smallest.types)
            .into_iter()
            .find_map(|candidate| {
                let trial = replaced(&smallest, index, candidate);
                match fails(&trial) {
                    Some(true) => Some(Some(trial)),
                    Some(false) => None,
                    None => Some(None),
                }
            });
        match smaller {
            Some(Some(trial)) => smallest = trial,
            Some(None) => return None,
            None => index += 1,
        }
    }
    Some(smallest)
}

fn with_smaller_patterns(program: &Program, fails: Test<'_>) -> Option<Program> {
    let mut smallest = program.clone();
    let mut index = 0;
    while let Some(found) = nth_pattern(&smallest, index) {
        let mut shrunk = false;
        for candidate in simpler(&found) {
            let mut trial = smallest.clone();
            let mut at = 0;
            visit_patterns(&mut trial, &mut |pattern| {
                if at == index {
                    *pattern = candidate.clone();
                }
                at += 1;
            });
            if fails(&trial)? {
                smallest = trial;
                shrunk = true;
                break;
            }
        }
        index += usize::from(!shrunk);
    }
    Some(smallest)
}

fn nth_pattern(program: &Program, index: usize) -> Option<Pattern> {
    let mut patterns = Vec::new();
    visit_patterns(&mut program.clone(), &mut |pattern| {
        patterns.push(pattern.clone());
    });
    patterns.into_iter().nth(index)
}

/// What to try in place of `pattern`, the simplest first.
fn simpler(pattern: &Pattern) -> Vec<Pattern> {
    match pattern {
        // A name nothing reads is as simple as no name.
        Pattern::Wildcard | Pattern::Bind(_) => Vec::new(),
        Pattern::Number(0) => vec![Pattern::Wildcard],
        Pattern::Number(value) => vec![
            Pattern::Wildcard,
            Pattern::Number(0),
            Pattern::Number(value / 2),
        ],
        Pattern::Whole(name, pattern) => vec![Pattern::Bind(name.clone()), (**pattern).clone()],
        Pattern::Either(patterns) => patterns.clone(),
        Pattern::List(list) => {
            let mut lists = vec![Pattern::Wildcard];
            for dropped in 0..list.front.len() {
                lists.push(Pattern::List(ListPattern {
                    front: without(&list.front, dropped),
                    ..list.clone()
                }));
            }
            for dropped in 0..list.back.len() {
                lists.push(Pattern::List(ListPattern {
                    back: without(&list.back, dropped),
                    ..list.clone()
                }));
            }
            lists
        }
        _ => vec![Pattern::Wildcard],
    }
}

/// Returns smaller expressions of the same type to try in place of `expr`,
/// starting with the smallest.
fn candidates(expr: &Expr, types: &[Declared]) -> Vec<Expr> {
    let mut smaller = Vec::new();
    let least = Expr::least(&expr.ty, types);
    let is_literal = matches!(
        expr.kind,
        Kind::Number(_) | Kind::Truth(_) | Kind::Text(_) | Kind::Lambda(..)
    );
    if !is_literal && *expr != least {
        smaller.push(least);
    }
    smaller.extend(with_part_dropped(expr));
    if !matches!(expr.kind, Kind::Lambda(..)) {
        smaller.extend(
            children(expr)
                .into_iter()
                .filter(|child| child.ty == expr.ty)
                .cloned(),
        );
    }
    smaller
}

/// Returns versions of `expr` that have a smaller numeral, or that lack one
/// arm, binding or element.
fn with_part_dropped(expr: &Expr) -> Vec<Expr> {
    let mut smaller = Vec::new();
    let with = |kind| Expr::new(expr.ty.clone(), kind);
    match &expr.kind {
        Kind::Number(value) if *value > 1 => {
            smaller.extend([0, 1, value / 2].map(|value| with(Kind::Number(value))));
        }
        Kind::Match(value, arms) if arms.len() > 1 => {
            smaller.extend(
                (0..arms.len())
                    .map(|dropped| with(Kind::Match(value.clone(), without(arms, dropped)))),
            );
        }
        Kind::Block(lines, result) => {
            smaller.extend(
                (0..lines.len())
                    .rev()
                    .map(|dropped| with(Kind::Block(without(lines, dropped), result.clone()))),
            );
        }
        Kind::List(elements) => {
            smaller.extend(
                (0..elements.len()).map(|dropped| with(Kind::List(without(elements, dropped)))),
            );
        }
        _ => {}
    }
    smaller
}

fn without<T: Clone>(items: &[T], dropped: usize) -> Vec<T> {
    let mut kept = items.to_vec();
    kept.remove(dropped);
    kept
}

pub(crate) fn children(expr: &Expr) -> Vec<&Expr> {
    match &expr.kind {
        Kind::Number(_) | Kind::Truth(_) | Kind::Text(_) | Kind::Var(_) => Vec::new(),
        Kind::Template(_, parts)
        | Kind::Apply(_, parts)
        | Kind::Call(_, parts)
        | Kind::Tuple(parts)
        | Kind::Record(parts)
        | Kind::List(parts)
        | Kind::Construct(_, parts) => parts.iter().collect(),
        Kind::If(test, yes, no) => vec![test, yes, no],
        Kind::Match(value, arms) => std::iter::once(&**value)
            .chain(
                arms.iter()
                    .flat_map(|arm| arm.guard.iter().chain([&arm.body])),
            )
            .collect(),
        Kind::Is(value, _) => vec![value],
        Kind::Block(lines, result) => lines
            .iter()
            .flat_map(|line| match line {
                Line::Bind(binding) => vec![&binding.value],
                Line::Leave(Leave { test, value, .. }) => vec![test, value],
            })
            .chain([&**result])
            .collect(),
        Kind::Lambda(_, body) => vec![body],
    }
}

fn children_mut(expr: &mut Expr) -> Vec<&mut Expr> {
    match &mut expr.kind {
        Kind::Number(_) | Kind::Truth(_) | Kind::Text(_) | Kind::Var(_) => Vec::new(),
        Kind::Template(_, parts)
        | Kind::Apply(_, parts)
        | Kind::Call(_, parts)
        | Kind::Tuple(parts)
        | Kind::Record(parts)
        | Kind::List(parts)
        | Kind::Construct(_, parts) => parts.iter_mut().collect(),
        Kind::If(test, yes, no) => vec![test, yes, no],
        Kind::Match(value, arms) => std::iter::once(&mut **value)
            .chain(arms.iter_mut().flat_map(arm_exprs))
            .collect(),
        Kind::Is(value, _) => vec![value],
        Kind::Block(lines, result) => lines
            .iter_mut()
            .flat_map(|line| match line {
                Line::Bind(binding) => vec![&mut binding.value],
                Line::Leave(Leave { test, value, .. }) => vec![test, value],
            })
            .chain([&mut **result])
            .collect(),
        Kind::Lambda(_, body) => vec![body],
    }
}

fn arm_exprs(arm: &mut Arm) -> impl Iterator<Item = &mut Expr> {
    arm.guard.iter_mut().chain([&mut arm.body])
}

/// Calls `visit` on every expression of `program`. An expression is visited
/// before its parts.
fn visit_all(program: &mut Program, visit: &mut dyn FnMut(&mut Expr)) {
    let clauses = program
        .helpers
        .iter_mut()
        .flat_map(|helper| &mut helper.clauses);
    let statements = program.main.iter_mut().map(|statement| match statement {
        Statement::Bind(binding) => &mut binding.value,
        Statement::Print(value) | Statement::Exit(value) => value,
    });
    let clauses = clauses.flat_map(|clause| clause.guard.iter_mut().chain([&mut clause.body]));
    for root in clauses.chain(statements) {
        visit_within(root, visit);
    }
}

fn visit_within(expr: &mut Expr, visit: &mut dyn FnMut(&mut Expr)) {
    visit(expr);
    for child in children_mut(expr) {
        visit_within(child, visit);
    }
}

/// Calls `visit` on every pattern of `program`, each before its parts.
fn visit_patterns(program: &mut Program, visit: &mut dyn FnMut(&mut Pattern)) {
    for helper in &mut program.helpers {
        for clause in &mut helper.clauses {
            for pattern in &mut clause.patterns {
                visit_pattern(pattern, visit);
            }
        }
    }
    visit_all(program, &mut |expr| match &mut expr.kind {
        Kind::Match(_, arms) => {
            for arm in arms {
                visit_pattern(&mut arm.pattern, visit);
            }
        }
        Kind::Is(_, pattern) => visit_pattern(pattern, visit),
        Kind::Block(lines, _) => {
            for line in lines {
                if let Line::Bind(Binding { pattern, .. }) = line {
                    visit_pattern(pattern, visit);
                }
            }
        }
        Kind::Lambda(parameters, _) => {
            for pattern in parameters {
                visit_pattern(pattern, visit);
            }
        }
        _ => {}
    });
}

fn visit_pattern(pattern: &mut Pattern, visit: &mut dyn FnMut(&mut Pattern)) {
    visit(pattern);
    match pattern {
        Pattern::Tuple(parts)
        | Pattern::Record(parts)
        | Pattern::Construct(_, parts)
        | Pattern::Either(parts) => {
            for part in parts {
                visit_pattern(part, visit);
            }
        }
        Pattern::List(ListPattern { front, rest, back }) => {
            let rest = rest.iter_mut().map(|rest| &mut **rest);
            for part in front.iter_mut().chain(rest).chain(back) {
                visit_pattern(part, visit);
            }
        }
        Pattern::Whole(_, pattern) => visit_pattern(pattern, visit),
        _ => {}
    }
}

fn nth(program: &Program, index: usize) -> Option<Expr> {
    let mut found = None;
    let mut at = 0;
    visit_all(&mut program.clone(), &mut |expr| {
        if at == index {
            found = Some(expr.clone());
        }
        at += 1;
    });
    found
}

fn replaced(program: &Program, index: usize, with: Expr) -> Program {
    let mut changed = program.clone();
    let mut with = Some(with);
    let mut at = 0;
    visit_all(&mut changed, &mut |expr| {
        if at == index
            && let Some(with) = with.take()
        {
            *expr = with;
        }
        at += 1;
    });
    changed
}

#[cfg(test)]
mod tests {
    use super::shrink;
    use crate::generate::generate;

    #[test]
    fn keeps_only_what_fails() {
        let fails = |program: &crate::program::Program| program.render().contains("List.range");
        let program = (0..100)
            .map(generate)
            .find(|program| fails(program))
            .expect("a program that builds a range");
        let smallest = shrink(&program, &mut |program| Some(fails(program)));
        assert!(fails(&smallest));
        assert!(smallest.helpers.is_empty() || smallest.main.is_empty());
        assert!(smallest.render().len() < program.render().len() / 4);
    }
}
