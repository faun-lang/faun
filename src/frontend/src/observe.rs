//! Rewrites failed expectations to record the values of their parts.
//!
//! The first run reports only which expectations are false. This pass turns
//! each of those into a definition that returns a record of its values, and the
//! rewritten program runs again. Expectations are pure, so the values are the
//! same as in the first run. An expectation that passes costs nothing extra.
//!
//! The rewrite works on checked definitions, because the types say which parts
//! have an `inspect`. It also means that a failed expectation is checked in the
//! usual way.
//!
//! The value of each shown part is bound to a local, so it is computed once.
//! The rewritten code builds up a string with the values seen so far. A branch
//! returns a pair of its value and that string.

use rustc_hash::FxHashMap as HashMap;

use crate::Symbol;
use crate::analysis::CheckedProgram;
use crate::ast::Span;
use crate::blessed::{self, PreludeIds};
use crate::check::{self, InferredScheme, Ty, View};
use crate::expectations::{RECORD, UNIT};
use crate::hir::{self as h, LocalId};
use crate::typed as t;

/// The meaning of an observation's number in a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Mark {
    pub(crate) span: Span,
    pub(crate) kind: MarkKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum MarkKind {
    Value,
    /// The value isn't shown because this type has no `inspect`.
    Unshown(String),
    Skipped,
    /// The sides of the `==` that made the expectation false.
    Left,
    Right,
}

/// An expectation's definition and its one-based number in a record.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Failed {
    pub(crate) symbol: Symbol,
    pub(crate) number: usize,
}

/// Makes `main!` print a record of the values in each failed expectation.
pub(crate) fn rewrite(checked: &mut CheckedProgram, failed: &[Failed]) -> Vec<Mark> {
    let CheckedProgram {
        program,
        context: cx,
        main,
    } = checked;
    let main = main.as_ref().expect("the runner is the entry").symbol;
    let at: HashMap<Symbol, usize> = (program.functions.iter().enumerate())
        .map(|(at, function)| (function.name, at))
        .collect();
    let mut marks = Vec::new();
    let types = Inspected::of(program, &cx.prelude);
    let recorded: Vec<_> = failed
        .iter()
        .map(|expectation| {
            let index = at[&expectation.symbol];
            let mut function = program.functions[index].clone();
            let source = cx.modules[function.module.index()].source;
            let source = cx.sources.get(source).expect("a module has a source");
            let mut recorder = Recorder {
                types: &types,
                prelude: &cx.prelude,
                symbols: &cx.symbols,
                sites: &mut cx.sites,
                source: source.text(),
                marks: &mut marks,
                locals: 0,
                bindings: Vec::new(),
                seen: Vec::new(),
            };
            recorder.expectation(&mut function, expectation.number);
            (index, function)
        })
        .collect();
    for (index, function) in recorded {
        program.functions[index] = function;
    }
    print_records(program, &mut cx.sites, at[&main], failed, &at);
    marks
}

/// Makes the generated `main!` print the records, with the same host method
/// that it already prints with.
fn print_records(
    program: &mut t::Program,
    sites: &mut h::Sites,
    main: usize,
    failed: &[Failed],
    at: &HashMap<Symbol, usize>,
) {
    let types: Vec<_> = failed
        .iter()
        .map(|expectation| program.functions[at[&expectation.symbol]].scheme.ty)
        .collect();
    let t::Definition::Body(clauses) = &mut program.functions[main].definition else {
        unreachable!("the runner has a body");
    };
    let bindings = &mut clauses[0].body.bindings;
    let printing = bindings[0].clone();
    *bindings = (failed.iter().zip(types))
        .map(|(expectation, ty)| {
            let mut printing = printing.clone();
            let t::ExprKind::Method(_, arguments) = &mut printing.value.kind else {
                unreachable!("the runner prints with a method of the host");
            };
            let text = arguments.last_mut().expect("`print!` takes the text");
            let mut expr = |ty, kind| t::Expr {
                site: sites.fresh(),
                span: text.span,
                ty,
                kind,
            };
            let called = expr(ty, t::ExprKind::Function(expectation.symbol));
            *text = expr(text.ty, t::ExprKind::Call(Box::new(called), Vec::new()));
            printing
        })
        .collect();
}

/// Finds out which types have an `inspect`.
struct Inspected<'a> {
    inspect: Option<Symbol>,
    members: &'a HashMap<(Symbol, Symbol), Symbol>,
    schemes: HashMap<Symbol, &'a InferredScheme>,
}

impl<'a> Inspected<'a> {
    fn of(program: &'a t::Program, prelude: &PreludeIds) -> Self {
        Self {
            inspect: prelude.inspect,
            members: &program.members,
            schemes: (program.functions.iter())
                .map(|function| (function.name, &*function.scheme))
                .collect(),
        }
    }

    /// The first type in `ty` that prevents its values from being shown.
    fn missing(&self, ty: Ty) -> Option<Ty> {
        match ty.view() {
            // No value has an undetermined type. An example is the element type
            // of `[]`.
            View::Var(_) => None,
            View::Rigid(_) | View::Function(..) => Some(ty),
            View::Named(name, arguments) => self.missing_in_named(ty, name, arguments),
            View::Tuple(_) | View::Record(..) | View::Variants(..) => {
                ty.parts().into_iter().find_map(|part| self.missing(part))
            }
        }
    }

    fn missing_in_named(&self, ty: Ty, name: Symbol, arguments: &[Ty]) -> Option<Ty> {
        let scheme = self
            .inspect
            .and_then(|inspect| self.members.get(&(name, inspect)))
            .and_then(|member| self.schemes.get(member));
        let Some(scheme) = scheme else {
            return Some(ty);
        };
        let View::Function([receiver], _) = scheme.ty.view() else {
            return Some(ty);
        };
        let View::Named(_, parameters) = receiver.view() else {
            return Some(ty);
        };
        scheme.bounds.iter().find_map(|bound| {
            let parameter = parameters.iter().position(|ty| *ty == bound.owner);
            let Some(&argument) = parameter.and_then(|at| arguments.get(at)) else {
                return Some(ty);
            };
            if Some(bound.member) == self.inspect {
                return self.missing(argument);
            }
            match argument.view() {
                View::Named(name, _) if !self.members.contains_key(&(name, bound.member)) => {
                    Some(argument)
                }
                _ => None,
            }
        })
    }
}

/// The way a call is written, which decides where its result is shown.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Written {
    /// `left + right`, shown at the operator.
    Infix(usize, &'static str),
    /// `value.name` and `value.name()`, shown at the name. Also `-value` and
    /// `"${value}"`, shown at their start.
    At(usize),
    /// A call that desugaring added, whose result has no place in the source.
    Nowhere,
}

/// The role of an expression within an expectation.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Part {
    show: Show,
    /// Whether the value is the expectation's result, or an operand of `&` or
    /// `|` in it.
    deciding: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Show {
    /// The value is shown elsewhere, or desugaring added the expression.
    No,
    Yes,
    /// An operand of a comparison. A list, tuple or record written here is
    /// shown whole. If the type has no `inspect`, a note names the type.
    Side,
}

const INNER: Part = Part {
    show: Show::Yes,
    deciding: false,
};

struct Recorder<'a> {
    types: &'a Inspected<'a>,
    prelude: &'a PreludeIds,
    symbols: &'a crate::Symbols,
    sites: &'a mut h::Sites,
    source: &'a str,
    marks: &'a mut Vec<Mark>,
    locals: u32,
    /// The bindings of the branch being rewritten.
    bindings: Vec<t::Binding>,
    /// The record so far, as strings to join.
    seen: Vec<t::Expr>,
}

impl Recorder<'_> {
    fn expectation(&mut self, function: &mut t::Function, number: usize) {
        let t::Definition::Body(clauses) = &mut function.definition else {
            unreachable!("an expectation has a body");
        };
        let [clause] = &mut clauses[..] else {
            unreachable!("an expectation is one clause");
        };
        self.locals = clause.locals;
        self.seen = vec![self.text(clause.span, format!("{number}-").as_bytes())];
        self.body(
            &clause.body,
            Part {
                show: Show::Yes,
                deciding: true,
            },
        );
        let result = self.record(clause.span);
        clause.body = t::Body {
            bindings: std::mem::take(&mut self.bindings),
            result,
        };
        clause.locals = self.locals;
        clause.signature.result = self.str();
        let arrow = function.scheme.ty.arrow();
        function.scheme.ty = Ty::function(Vec::new(), arrow, self.str());
    }

    /// Rewrites an expression to record its value, and returns the expression
    /// to use in its place.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per expression form, so a new form must say what it shows"
    )]
    fn value(&mut self, expression: &t::Expr, part: Part) -> t::Expr {
        let span = expression.span;
        match &expression.kind {
            t::ExprKind::Literal(_)
            | t::ExprKind::Numeral(_)
            | t::ExprKind::Constructor(_)
            | t::ExprKind::Lambda(..)
            | t::ExprKind::Try(_) => expression.clone(),
            t::ExprKind::Local(_) | t::ExprKind::Function(_) => {
                let named = span.text(self.source).chars().all(is_name_character);
                if named && !matches!(expression.ty.view(), View::Function(..)) {
                    self.show(expression, start(span), part.show);
                }
                expression.clone()
            }
            t::ExprKind::Block(body) => self.body(body, part),
            t::ExprKind::Return(value) => {
                self.value(value, part);
                let returned = self.record(span);
                self.expr(span, expression.ty, t::ExprKind::Return(Box::new(returned)))
            }
            t::ExprKind::If(condition, yes, no) => {
                let condition = self.condition(condition);
                self.gather(span);
                let when_yes = self.branch(&[no], expression.ty, yes, part);
                let when_no = self.branch(&[yes], expression.ty, no, part);
                let chosen =
                    t::ExprKind::If(Box::new(condition), Box::new(when_yes), Box::new(when_no));
                self.join(expression, chosen)
            }
            t::ExprKind::Match(value, arms) => {
                let value = self.value(value, INNER);
                self.gather(span);
                let arms = (0..arms.len())
                    .map(|at| {
                        let others: Vec<_> = (arms.iter().enumerate())
                            .filter(|(other, _)| *other != at)
                            .map(|(_, arm)| &arm.body)
                            .collect();
                        t::Arm {
                            body: self.branch(&others, expression.ty, &arms[at].body, part),
                            ..arms[at].clone()
                        }
                    })
                    .collect();
                self.join(expression, t::ExprKind::Match(Box::new(value), arms))
            }
            t::ExprKind::Is(value, pattern) => {
                let at = self.after(value.span, "is");
                let value = self.value(value, INNER);
                let tested = t::ExprKind::Is(Box::new(value), pattern.clone());
                self.computed(expression, tested, at, part.show)
            }
            t::ExprKind::Connective(target, left, right) => {
                if let Some(connective) = self.short_circuit(target) {
                    self.connective(expression, connective, (left, right), part)
                } else {
                    let at = self.operator(left.span).map(|(at, _)| at);
                    let left = Box::new(self.value(left, INNER));
                    let right = Box::new(self.value(right, INNER));
                    let kind = t::ExprKind::Connective(target.clone(), left, right);
                    self.computed(expression, kind, at, part.show)
                }
            }
            t::ExprKind::Method(target, arguments) => {
                self.method(expression, target, arguments, part)
            }
            t::ExprKind::Call(head, arguments) => {
                let arguments = self.each(span, arguments);
                let kind = t::ExprKind::Call(head.clone(), arguments);
                self.computed(expression, kind, Some(start(span)), part.show)
            }
            t::ExprKind::Interpolated {
                target,
                value,
                string,
            } => {
                let value = self.value(value, INNER);
                let kind = t::ExprKind::Interpolated {
                    target: target.clone(),
                    value: Box::new(value),
                    string: *string,
                };
                let interpolated = self.text_at(start(span)).starts_with('"');
                self.computed(
                    expression,
                    kind,
                    interpolated.then(|| start(span)),
                    part.show,
                )
            }
            t::ExprKind::Project(value, field) => {
                let at = self.member(value.span);
                let value = self.value(value, INNER);
                let kind = t::ExprKind::Project(Box::new(value), *field);
                self.computed(expression, kind, at, part.show)
            }
            t::ExprKind::Construct(..)
            | t::ExprKind::List(..)
            | t::ExprKind::Record(_)
            | t::ExprKind::Update(..)
            | t::ExprKind::Tuple(_) => self.written_out(expression, part.show),
        }
    }

    /// Rewrites a list, tuple, record or construction. The values of its parts
    /// already show what it is. It is shown whole only as an operand of a
    /// comparison, and only if it isn't made of literals.
    fn written_out(&mut self, expression: &t::Expr, show: Show) -> t::Expr {
        let span = expression.span;
        let kind = match &expression.kind {
            t::ExprKind::Construct(name, fields) => {
                t::ExprKind::Construct(*name, self.each(span, fields))
            }
            t::ExprKind::List(elements, rest) => {
                let elements = self.each(span, elements);
                let rest = rest.as_deref().map(|rest| self.value(rest, INNER));
                t::ExprKind::List(elements, rest.map(Box::new))
            }
            t::ExprKind::Tuple(members) => t::ExprKind::Tuple(self.each(span, members)),
            t::ExprKind::Record(fields) => t::ExprKind::Record(self.fields(fields)),
            t::ExprKind::Update(base, fields) => {
                let base = Box::new(self.value(base, INNER));
                t::ExprKind::Update(base, self.fields(fields))
            }
            _ => unreachable!("only data is written out"),
        };
        let shown = show == Show::Side && !is_literal(expression);
        // Show a value of several lines at its closing bracket, which has room
        // below it.
        let at = if span.text(self.source).contains('\n') {
            start(span) + span.text(self.source).len() - 1
        } else {
            start(span)
        };
        self.computed(expression, kind, shown.then_some(at), show)
    }

    fn fields(&mut self, fields: &[(Symbol, t::Expr)]) -> Vec<(Symbol, t::Expr)> {
        fields
            .iter()
            .map(|(name, value)| (*name, self.value(value, INNER)))
            .collect()
    }

    /// Desugaring gives a nested call the span of the whole expression. Such a
    /// call isn't shown separately.
    fn each(&mut self, whole: Span, parts: &[t::Expr]) -> Vec<t::Expr> {
        parts
            .iter()
            .map(|part| {
                let show = if part.span == whole {
                    Show::No
                } else {
                    Show::Yes
                };
                self.value(part, Part { show, ..INNER })
            })
            .collect()
    }

    fn method(
        &mut self,
        expression: &t::Expr,
        target: &t::Target,
        arguments: &[t::Expr],
        part: Part,
    ) -> t::Expr {
        let written = self.written(expression, arguments);
        let (at, operator) = match written {
            Written::Infix(at, operator) => (Some(at), operator),
            Written::At(at) => (Some(at), ""),
            Written::Nowhere => (None, ""),
        };
        if !matches!(operator, "==" | "!=" | "<" | "<=" | ">" | ">=") {
            let arguments = self.each(expression.span, arguments);
            let is_literal = operator.is_empty()
                && arguments.iter().all(is_literal)
                && self.text_at(start(expression.span)).starts_with('-');
            let kind = t::ExprKind::Method(target.clone(), arguments);
            return self.computed(expression, kind, at.filter(|_| !is_literal), part.show);
        }
        self.comparison(expression, (target, arguments), (at, operator), part)
    }

    fn comparison(
        &mut self,
        expression: &t::Expr,
        (target, arguments): (&t::Target, &[t::Expr]),
        (at, operator): (Option<usize>, &str),
        part: Part,
    ) -> t::Expr {
        // `!=` and the orderings call a method on the result of `equals` or
        // `compare`.
        let (view, target, sides) = match arguments {
            [compared] if compared.span == expression.span => match &compared.kind {
                t::ExprKind::Method(inner, sides) => (Some((target, compared)), inner, sides),
                _ => unreachable!("an operator's result is of a method"),
            },
            sides => (None, target, &sides.to_vec()),
        };
        let sides: Vec<_> = sides
            .iter()
            .map(|side| {
                let part = Part {
                    show: Show::Side,
                    deciding: false,
                };
                self.value(side, part)
            })
            .collect();
        let mut kind = t::ExprKind::Method(target.clone(), sides.clone());
        if let Some((view, compared)) = view {
            let compared = self.expr(compared.span, compared.ty, kind);
            kind = t::ExprKind::Method(view.clone(), vec![compared]);
        }
        let result = self.computed(expression, kind, at, part.show);
        if operator == "==" && part.deciding && matches!(result.kind, t::ExprKind::Local(_)) {
            self.sides(&result, &sides);
        }
        result
    }

    /// Records both sides in full if `equal` is false.
    fn sides(&mut self, equal: &t::Expr, sides: &[t::Expr]) {
        let [left, right] = sides else {
            return;
        };
        if self.types.missing(left.ty).is_some() || self.types.missing(right.ty).is_some() {
            return;
        }
        let mut pieces = Vec::new();
        for (side, kind) in [(left, MarkKind::Left), (right, MarkKind::Right)] {
            pieces.push(self.mark(side.span, kind, true));
            pieces.push(self.inspected(side));
        }
        let differ = self.joined(equal.span, pieces);
        let nothing = self.text(equal.span, b"");
        let shown = t::ExprKind::If(Box::new(equal.clone()), Box::new(nothing), Box::new(differ));
        let shown = self.expr(equal.span, self.str(), shown);
        self.seen.push(shown);
    }

    fn connective(
        &mut self,
        expression: &t::Expr,
        connective: Connective,
        (left, right): (&t::Expr, &t::Expr),
        part: Part,
    ) -> t::Expr {
        // A pattern such as `[==limit]` desugars to a test and then a
        // condition. The left side then has the span of the whole expression.
        if left.span == expression.span {
            let mut test = left;
            while let t::ExprKind::Connective(_, first, _) = &test.kind {
                test = first;
            }
            let t::ExprKind::Is(value, _) = &test.kind else {
                return expression.clone();
            };
            let at = self.after(value.span, "is");
            self.value(value, INNER);
            return self.computed(expression, expression.kind.clone(), at, part.show);
        }
        let at = self.operator(left.span).map(|(at, _)| at);
        let decided = Part {
            show: Show::Yes,
            deciding: part.deciding,
        };
        let condition = self.condition_of(left, decided);
        self.gather(expression.span);
        let evaluated = self.branch(&[], expression.ty, right, decided);
        let known = match connective {
            Connective::And => self.prelude.bool_false,
            Connective::Or => self.prelude.bool_true,
        };
        let known = self.expr(left.span, expression.ty, t::ExprKind::Constructor(known));
        let skipped = self.branch(&[right], expression.ty, &known, INNER);
        let (yes, no) = match connective {
            Connective::And => (evaluated, skipped),
            Connective::Or => (skipped, evaluated),
        };
        let chosen = t::ExprKind::If(Box::new(condition), Box::new(yes), Box::new(no));
        let value = self.join(expression, chosen);
        if let (Some(at), Show::Yes | Show::Side) = (at, part.show) {
            self.show(&value, at, part.show);
        }
        value
    }

    fn condition(&mut self, condition: &t::Expr) -> t::Expr {
        self.condition_of(condition, INNER)
    }

    /// A test such as `x is Ok(v)` binds names that its branch reads, so the
    /// test must stay in the `if` as written. It is evaluated once for the
    /// record and once more there.
    fn condition_of(&mut self, condition: &t::Expr, part: Part) -> t::Expr {
        let value = self.value(condition, part);
        if binds(condition) {
            condition.clone()
        } else {
            value
        }
    }

    fn body(&mut self, body: &t::Body, part: Part) -> t::Expr {
        for binding in &body.bindings {
            let between = Span {
                start: binding.pattern_span.end,
                end: binding.value.span.start.max(binding.pattern_span.end),
            };
            // A name shows its value where it is read, so its binding shows
            // nothing.
            let is_named = matches!(binding.pattern, t::Pattern::Bind(_))
                && between.text(self.source).contains('=');
            let show = if is_named { Show::No } else { Show::Yes };
            let value = self.value(&binding.value, Part { show, ..INNER });
            self.bindings.push(t::Binding {
                pattern: binding.pattern.clone(),
                pattern_span: binding.pattern_span,
                value,
            });
        }
        self.value(&body.result, part)
    }

    /// Rewrites a branch to return a pair of its value and the record so far.
    /// The record marks `others` as skipped.
    fn branch(&mut self, others: &[&t::Expr], ty: Ty, result: &t::Expr, part: Part) -> t::Expr {
        let outer = std::mem::take(&mut self.bindings);
        let seen = self.seen.clone();
        for other in others {
            if let Some(span) = skipped(other) {
                let mark = self.mark(span, MarkKind::Skipped, false);
                self.seen.push(mark);
            }
        }
        let value = self.value(result, part);
        let ty = Ty::tuple(vec![ty, self.str()]);
        let result = if let t::ExprKind::Return(_) = value.kind {
            t::Expr { ty, ..value }
        } else {
            let pieces = std::mem::take(&mut self.seen);
            let seen = self.joined(result.span, pieces);
            self.expr(result.span, ty, t::ExprKind::Tuple(vec![value, seen]))
        };
        self.seen = seen;
        let bindings = std::mem::replace(&mut self.bindings, outer);
        let body = Box::new(t::Body { bindings, result });
        self.expr(body.result.span, ty, t::ExprKind::Block(body))
    }

    /// Continues after the branches with the value and the record that the
    /// chosen branch returned.
    fn join(&mut self, expression: &t::Expr, chosen: t::ExprKind) -> t::Expr {
        let span = expression.span;
        let ty = Ty::tuple(vec![expression.ty, self.str()]);
        let (value, seen) = (self.fresh(), self.fresh());
        let chosen = self.expr(span, ty, chosen);
        self.bindings.push(t::Binding {
            pattern: t::Pattern::Tuple(vec![t::Pattern::Bind(value), t::Pattern::Bind(seen)]),
            pattern_span: span,
            value: chosen,
        });
        self.seen = vec![self.expr(span, self.str(), t::ExprKind::Local(seen))];
        self.expr(span, expression.ty, t::ExprKind::Local(value))
    }

    /// Binds the record so far to a local, which each branch extends.
    fn gather(&mut self, span: Span) {
        let pieces = std::mem::take(&mut self.seen);
        let seen = self.joined(span, pieces);
        self.seen = vec![self.bound(seen)];
    }

    /// Makes an expression of `kind`, whose parts are already rewritten. If it
    /// has a place `at` to be shown, its value is also bound and shown.
    fn computed(
        &mut self,
        expression: &t::Expr,
        kind: t::ExprKind,
        at: Option<usize>,
        show: Show,
    ) -> t::Expr {
        let value = t::Expr {
            kind,
            ..expression.clone()
        };
        let Some(at) = at.filter(|_| show != Show::No) else {
            return value;
        };
        if self.types.missing(value.ty).is_some() {
            self.show(&value, at, show);
            return value;
        }
        let value = self.bound(value);
        self.show(&value, at, show);
        value
    }

    fn show(&mut self, value: &t::Expr, at: usize, show: Show) {
        if show == Show::No {
            return;
        }
        let span = Span::new(at, at + 1);
        if let Some(missing) = self.types.missing(value.ty) {
            if show == Show::Side {
                let kind = MarkKind::Unshown(check::written(missing, self.symbols));
                let mark = self.mark(span, kind, false);
                self.seen.push(mark);
            }
            return;
        }
        let mark = self.mark(span, MarkKind::Value, true);
        let inspected = self.inspected(value);
        self.seen.extend([mark, inspected]);
    }

    fn mark(&mut self, span: Span, kind: MarkKind, has_text: bool) -> t::Expr {
        let mut opening = vec![UNIT];
        opening.extend_from_slice(self.marks.len().to_string().as_bytes());
        if has_text {
            opening.push(b':');
        }
        self.marks.push(Mark { span, kind });
        self.text(span, &opening)
    }

    fn inspected(&mut self, value: &t::Expr) -> t::Expr {
        let member = self.prelude.inspect.expect("a shown type has an `inspect`");
        let target = t::Target::Bound {
            owner: value.ty,
            member,
            bare: false,
        };
        let kind = t::ExprKind::Method(target, vec![value.clone()]);
        self.expr(value.span, self.str(), kind)
    }

    /// The finished record, which the rewritten definition returns.
    fn record(&mut self, span: Span) -> t::Expr {
        let mut pieces = std::mem::take(&mut self.seen);
        pieces.push(self.text(span, &[RECORD]));
        self.joined(span, pieces)
    }

    fn joined(&mut self, span: Span, pieces: Vec<t::Expr>) -> t::Expr {
        let concat = t::Target::Direct(self.prelude.str_concat);
        pieces
            .into_iter()
            .reduce(|joined, piece| {
                let kind = t::ExprKind::Method(concat.clone(), vec![joined, piece]);
                self.expr(span, self.str(), kind)
            })
            .expect("a record starts with its number")
    }

    fn text(&mut self, span: Span, text: &[u8]) -> t::Expr {
        let literal = blessed::string(text, self.prelude);
        self.expr(span, self.str(), t::ExprKind::Literal(literal))
    }

    fn bound(&mut self, value: t::Expr) -> t::Expr {
        let local = self.fresh();
        let (span, ty) = (value.span, value.ty);
        self.bindings.push(t::Binding {
            pattern: t::Pattern::Bind(local),
            pattern_span: span,
            value,
        });
        self.expr(span, ty, t::ExprKind::Local(local))
    }

    const fn fresh(&mut self) -> LocalId {
        let local = LocalId(self.locals);
        self.locals = self.locals.checked_add(1).expect("fewer than 2^32 locals");
        local
    }

    const fn expr(&mut self, span: Span, ty: Ty, kind: t::ExprKind) -> t::Expr {
        t::Expr {
            site: self.sites.fresh(),
            span,
            ty,
            kind,
        }
    }

    fn str(&self) -> Ty {
        Ty::named(self.prelude.str_, Vec::new())
    }

    /// Only the operators on `Bool` leave their right side unevaluated.
    fn short_circuit(&self, target: &t::Target) -> Option<Connective> {
        match target {
            t::Target::Direct(name) if *name == self.prelude.bool_and => Some(Connective::And),
            t::Target::Direct(name) if *name == self.prelude.bool_or => Some(Connective::Or),
            _ => None,
        }
    }

    fn written(&self, expression: &t::Expr, arguments: &[t::Expr]) -> Written {
        let whole = expression.span;
        let Some(mut receiver) = arguments.first() else {
            return Written::At(start(whole));
        };
        let text = self.text_at(start(whole));
        // An interpolated string joins its pieces.
        if text.starts_with('"')
            && (receiver.span == whole || matches!(receiver.kind, t::ExprKind::Interpolated { .. }))
        {
            return Written::At(start(whole));
        }
        while receiver.span == whole
            && let t::ExprKind::Method(_, inner) = &receiver.kind
            && let Some(first) = inner.first()
        {
            receiver = first;
        }
        if receiver.span.start > whole.start && text.starts_with(['-', '!']) {
            return Written::At(start(whole));
        }
        if let Some(at) = self.member(receiver.span) {
            return Written::At(at);
        }
        match self.operator(receiver.span) {
            Some((at, operator)) if at < end(whole) => Written::Infix(at, operator),
            _ => Written::Nowhere,
        }
    }

    /// The place and the text of the operator after `left`.
    fn operator(&self, left: Span) -> Option<(usize, &'static str)> {
        let at = self.next(left)?;
        let text = self.text_at(at);
        // Longer operators come first, so that `<=` isn't read as `<`.
        let operators = [
            "==", "!=", "<=", ">=", "<<", ">>", "<", ">", "+", "-", "*", "/", "%", "&", "|", "^",
        ];
        operators
            .into_iter()
            .find(|operator| text.starts_with(operator))
            .map(|operator| (at, operator))
    }

    /// The place of the name after `receiver` and a dot.
    fn member(&self, receiver: Span) -> Option<usize> {
        let at = self.next(receiver)?;
        let name = self.text_at(at).strip_prefix('.')?;
        Some(at + 1 + (name.len() - name.trim_start().len()))
    }

    fn after(&self, value: Span, word: &str) -> Option<usize> {
        self.next(value)
            .filter(|&at| self.text_at(at).starts_with(word))
    }

    /// The place of the first character after an expression, past any closing
    /// parentheses, spaces and comments.
    fn next(&self, expression: Span) -> Option<usize> {
        let mut at = end(expression);
        loop {
            let rest = self.text_at(at);
            let next = rest.chars().next()?;
            at += match next {
                '#' => rest.find('\n').unwrap_or(rest.len()),
                ')' => 1,
                _ if next.is_whitespace() => next.len_utf8(),
                _ => return Some(at),
            };
        }
    }

    fn text_at(&self, at: usize) -> &str {
        self.source.get(at..).unwrap_or_default()
    }
}

#[derive(Clone, Copy)]
enum Connective {
    And,
    Or,
}

const fn is_name_character(character: char) -> bool {
    character.is_ascii_alphanumeric() || matches!(character, '_' | '!' | '.')
}

/// Returns whether the source writes the value itself, as `[1, 2]` does.
fn is_literal(expression: &t::Expr) -> bool {
    match &expression.kind {
        t::ExprKind::Literal(_) | t::ExprKind::Numeral(_) | t::ExprKind::Constructor(_) => true,
        t::ExprKind::Construct(_, parts) | t::ExprKind::Tuple(parts) => {
            parts.iter().all(is_literal)
        }
        t::ExprKind::List(elements, rest) => elements.iter().chain(rest.as_deref()).all(is_literal),
        t::ExprKind::Record(fields) => fields.iter().all(|(_, value)| is_literal(value)),
        _ => false,
    }
}

/// Returns whether a condition binds names for the branch it guards.
fn binds(condition: &t::Expr) -> bool {
    match &condition.kind {
        t::ExprKind::Is(_, pattern) => names(pattern),
        t::ExprKind::Connective(_, left, right) => binds(left) || binds(right),
        _ => false,
    }
}

fn names(pattern: &t::Pattern) -> bool {
    matches!(pattern, t::Pattern::Bind(_) | t::Pattern::As(..)) || pattern.parts().any(names)
}

/// The source of a branch that didn't run. A line that returns early is left
/// out, because its condition already shows whether it ran.
fn skipped(branch: &t::Expr) -> Option<Span> {
    match &branch.kind {
        t::ExprKind::Return(_) => None,
        t::ExprKind::Block(body) => {
            let first = body.bindings.first().map(|binding| binding.pattern_span);
            let last = skipped(&body.result);
            match (first, last) {
                (Some(first), Some(last)) => Some(first.through(last)),
                (first, last) => first.or(last),
            }
        }
        _ => Some(branch.span),
    }
    .filter(|span| span.start < span.end)
}

fn start(span: Span) -> usize {
    usize::try_from(span.start).expect("u32 fits usize")
}

fn end(span: Span) -> usize {
    usize::try_from(span.end).expect("u32 fits usize")
}
