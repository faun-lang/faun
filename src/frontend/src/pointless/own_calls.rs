//! Finds a parameter that a function reads only to call itself, and a function
//! that calls itself with the same arguments on every path.
//!
//! The second check skips effects, because the result of an effect can differ
//! the next time, as when a read is tried again. It also skips a call that only
//! some paths reach, since the case may be impossible. A call passed to another
//! function may never be evaluated, so it doesn't count either.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{Found, Written};
use crate::Symbol;
use crate::ast::Span;
use crate::blessed::PreludeIds;
use crate::check::View;
use crate::hir::LocalId;
use crate::typed as t;
use faun_diagnostics::warnings::Warning;

pub(super) fn find(function: Symbol, written: Written<'_>) -> Vec<Found> {
    let spelling = written.symbols.spelling(function);
    let calls: Vec<_> = (written.clauses.iter())
        .map(|clause| OwnCalls::of(function, clause, written.prelude))
        .collect();
    let endless: Option<Vec<Span>> = calls.iter().map(OwnCalls::endless).collect();
    if let Some(endless) = endless.filter(|_| !spelling.ends_with('!')) {
        let found = endless.into_iter().map(|at| Found {
            at,
            warning: Warning::EndlessCall {
                function: spelling.to_owned(),
            },
        });
        return found.collect();
    }
    let uses = calls.iter().map(|calls| calls.uses(written.source));
    let uses = uses.reduce(|one, other| {
        let both = one.into_iter().zip(other);
        both.map(|(one, other)| one.and(other)).collect()
    });
    let passed = uses.unwrap_or_default().into_iter().filter_map(|used| {
        let Use::Passed { bound, passed } = used else {
            return None;
        };
        Some(Found {
            at: bound,
            warning: Warning::IdleParameter {
                name: bound.text(written.source).to_owned(),
                function: spelling.to_owned(),
                passed,
            },
        })
    });
    passed.collect()
}

/// The way a function's clauses use one parameter.
#[derive(Clone, Copy)]
enum Use {
    None,
    /// The parameter is only passed to the function itself, in the same
    /// position.
    Passed {
        bound: Span,
        passed: Span,
    },
    Read,
}

impl Use {
    const fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Read, _) | (_, Self::Read) => Self::Read,
            (Self::None, used) | (used, _) => used,
        }
    }
}

/// The calls that a clause makes of its own function.
struct OwnCalls<'a> {
    function: Symbol,
    clause: &'a t::Clause,
    prelude: &'a PreludeIds,
    /// The local that each parameter is bound to as a whole, if it has a name.
    parameters: Vec<Option<LocalId>>,
    passed: HashMap<LocalId, Span>,
    read: HashSet<LocalId>,
}

impl<'a> OwnCalls<'a> {
    fn of(function: Symbol, clause: &'a t::Clause, prelude: &'a PreludeIds) -> Self {
        let whole = |pattern: &t::Pattern| match pattern {
            t::Pattern::Bind(local) | t::Pattern::As(local, _) => Some(*local),
            _ => None,
        };
        let mut calls = Self {
            function,
            clause,
            prelude,
            parameters: clause.patterns.iter().map(whole).collect(),
            passed: HashMap::default(),
            read: HashSet::default(),
        };
        for expression in clause.exprs() {
            calls.visit(expression);
        }
        calls
    }

    fn visit(&mut self, expression: &t::Expr) {
        if let t::ExprKind::Local(local) = expression.kind {
            self.read.insert(local);
        }
        let Some(arguments) = self.own_arguments(expression) else {
            expression.for_each_child(|child| self.visit(child));
            return;
        };
        for (at, argument) in arguments.into_iter().enumerate() {
            match self.parameter(at, argument) {
                Some(local) => {
                    self.passed.entry(local).or_insert(argument.span);
                }
                None => self.visit(argument),
            }
        }
    }

    /// The local of the parameter at `at`, if `argument` is that parameter.
    fn parameter(&self, at: usize, argument: &t::Expr) -> Option<LocalId> {
        match argument.kind {
            t::ExprKind::Local(local) if self.parameters.get(at) == Some(&Some(local)) => {
                Some(local)
            }
            _ => None,
        }
    }

    /// The arguments, if `expression` calls the function itself.
    fn own_arguments<'e>(&self, expression: &'e t::Expr) -> Option<Vec<&'e t::Expr>> {
        match &expression.kind {
            t::ExprKind::Call(head, arguments) if matches!(head.kind, t::ExprKind::Function(name) if name == self.function) => {
                Some(arguments.iter().collect())
            }
            t::ExprKind::Method(t::Target::Direct(name), arguments) if *name == self.function => {
                Some(arguments.iter().collect())
            }
            t::ExprKind::Connective(t::Target::Direct(name), left, right)
                if *name == self.function =>
            {
                Some(vec![left, right])
            }
            t::ExprKind::Interpolated {
                target: t::Target::Direct(name),
                value,
                ..
            } if *name == self.function => Some(vec![value]),
            _ => None,
        }
    }

    /// The use of each parameter in this clause. A pattern that is more than a
    /// name tests or reads its parameter. A name with a leading `_` counts as
    /// read too, because it is meant to be unused.
    fn uses(&self, source: &str) -> Vec<Use> {
        let parameters = self.clause.patterns.iter().zip(&self.clause.pattern_spans);
        let used = parameters.map(|(pattern, &bound)| match pattern {
            t::Pattern::Wild => Use::None,
            t::Pattern::Bind(local)
                if !self.read.contains(local) && !bound.text(source).starts_with('_') =>
            {
                (self.passed.get(local)).map_or(Use::None, |&passed| Use::Passed { bound, passed })
            }
            _ => Use::Read,
        });
        used.collect()
    }

    /// The first call with the same arguments that every path through the
    /// clause reaches.
    ///
    /// A definition without parameters is a value. If it needs itself, that is
    /// already an error.
    fn endless(&self) -> Option<Span> {
        let body = &self.clause.body;
        (!self.parameters.is_empty())
            .then(|| self.first_of(self.clause.guard.iter().chain(body.exprs())))
            .flatten()
    }

    fn first_of<'e>(&self, steps: impl IntoIterator<Item = &'e t::Expr>) -> Option<Span> {
        for step in steps {
            let reached = self.reached(step);
            if reached.is_some() || may_leave(step) {
                return reached;
            }
        }
        None
    }

    fn reached(&self, expression: &t::Expr) -> Option<Span> {
        let arguments = self.own_arguments(expression);
        let is_same = arguments.is_some_and(|arguments| {
            let mut arguments = arguments.into_iter().enumerate();
            arguments.len() == self.parameters.len()
                && arguments.all(|(at, argument)| self.parameter(at, argument).is_some())
        });
        if is_same {
            return Some(expression.span);
        }
        let every = |tested: &t::Expr, branches: Vec<&t::Expr>| {
            let mut each = branches.into_iter().map(|branch| self.reached(branch));
            self.reached(tested).or_else(|| {
                let first = each.next()??;
                let is_every = !may_leave(tested) && each.all(|reached| reached.is_some());
                is_every.then_some(first)
            })
        };
        match &expression.kind {
            t::ExprKind::Lambda(..) => None,
            t::ExprKind::If(condition, yes, no) => every(condition, vec![yes, no]),
            t::ExprKind::Match(value, arms) => {
                every(value, arms.iter().map(|arm| &arm.body).collect())
            }
            t::ExprKind::Connective(_, first, _) | t::ExprKind::Call(first, _) => {
                self.reached(first)
            }
            t::ExprKind::Method(_, arguments) if !self.needs_all(arguments) => {
                self.reached(arguments.first()?)
            }
            _ => {
                let mut steps = Vec::new();
                expression.for_each_child(|child| steps.push(child));
                self.first_of(steps)
            }
        }
    }

    /// Returns whether a method certainly evaluates its arguments, as the
    /// methods of numbers, text and comparisons do.
    fn needs_all(&self, arguments: &[t::Expr]) -> bool {
        let prelude = self.prelude;
        arguments.iter().all(|argument| {
            matches!(argument.ty.view(), View::Named(name, _)
                if [prelude.nat, prelude.int, prelude.str_, prelude.order, prelude.bool_]
                    .contains(&name)
                    || prelude.words.iter().any(|word| word.ty == name)
                    || prelude.floats.iter().any(|float| float.ty == name))
        })
    }
}

/// Returns whether a `?` or a `return` in `expression` can leave its clause.
fn may_leave(expression: &t::Expr) -> bool {
    match &expression.kind {
        t::ExprKind::Try(_) | t::ExprKind::Return(_) => true,
        t::ExprKind::Lambda(..) => false,
        _ => {
            let mut found = false;
            expression.for_each_child(|child| found |= may_leave(child));
            found
        }
    }
}
