//! Builds the typed HIR from the resolved program and the results of inference.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{Facts, ModuleSite, Ty, View};
use crate::ast::{BinaryOp, Span};
use crate::blessed::{self, LiteralExpr, PreludeIds};
use crate::context::Context;
use crate::debug;
use crate::hir as h;
use crate::typed as t;
use crate::{ModuleId, Symbol};

pub(super) fn finish(
    program: crate::declarations::Program,
    mut facts: Facts,
    cx: &mut Context,
) -> t::Program {
    let mut members = std::mem::take(&mut facts.unsigned_members);
    for function in &program.functions {
        if let (Some(owner), Some(signature)) = (function.owner, &function.signature) {
            members.insert((owner, signature.spelling), function.name);
        }
    }
    let prelude = &cx.prelude;
    let printed_enums = (program.data.values())
        .filter(|data| (data.constructors.iter()).all(|constructor| constructor.fields.is_empty()))
        .filter(|data| data.wrapper.is_none())
        .map(|data| data.name)
        .filter(|&name| {
            (prelude.inspect).is_some_and(|inspect| members.contains_key(&(name, inspect)))
        })
        .collect();
    let narrowed = std::mem::take(&mut facts.narrowed);
    let deciding_uses = std::mem::take(&mut facts.deciding_uses);
    let mut elaborator = Elaborator {
        facts,
        prelude,
        sites: &mut cx.sites,
        printed_enums,
        arithmetic: HashMap::default(),
        plain_values: HashMap::default(),
        plain_locals: HashMap::default(),
        value: None,
        is_generic: false,
        module: ModuleId::new(0),
        dbg_shown: cx.host.as_ref().and_then(|host| host.dbg_shown),
        source: "",
    };
    let source = |module: ModuleId| {
        let source = cx.sources.get(cx.module_sources[module.index()]);
        source.expect("a resolved module has a source").text()
    };
    let functions = program
        .functions
        .into_iter()
        .map(|function| {
            elaborator.source = source(function.module);
            elaborator.module = function.module;
            let is_value = matches!(&function.clauses[..], [only] if only.patterns.is_empty());
            elaborator.value = is_value.then_some(function.name);
            elaborator.is_generic = !elaborator.facts.values[&function.name].variables.is_empty();
            let span = function.clauses.first().map_or_else(
                || {
                    function
                        .signature
                        .as_ref()
                        .expect("a bodyless declaration has a signature")
                        .span
                },
                |clause| clause.span,
            );
            let signature = function.signature.as_ref();
            let signature = signature.and_then(t::WrittenSignature::of);
            let definition = if function.clauses.is_empty() {
                let signature = function.signature;
                let signature = signature.expect("a bodyless declaration has a signature");
                t::Definition::External(h::Routine {
                    provider: signature.spelling,
                    marks: signature.marks,
                })
            } else {
                t::Definition::Body(
                    function
                        .clauses
                        .into_iter()
                        .map(|clause| elaborator.clause(clause))
                        .collect::<Vec<_>>()
                        .into(),
                )
            };
            t::Function {
                module: function.module,
                span,
                name: function.name,
                scheme: elaborator
                    .facts
                    .values
                    .remove(&function.name)
                    .expect("every definition has a scheme"),
                signature,
                definition,
            }
        })
        .collect();
    t::Program {
        functions,
        data: program.data,
        members,
        narrowed,
        arithmetic: elaborator.arithmetic,
        plain_values: elaborator.plain_values,
        deciding_uses,
    }
}

struct Elaborator<'a> {
    facts: Facts,
    prelude: &'a PreludeIds,
    sites: &'a mut h::Sites,
    /// The types with an `inspect` whose constructors have no fields.
    printed_enums: HashSet<Symbol>,
    arithmetic: HashMap<h::SiteId, t::Arithmetic>,
    plain_values: HashMap<Symbol, t::Plain>,
    /// The names in the clause being elaborated that are plain numbers.
    plain_locals: HashMap<h::LocalId, t::Plain>,
    /// The top-level value being elaborated.
    value: Option<Symbol>,
    /// Whether the definition being elaborated is generic.
    is_generic: bool,
    module: ModuleId,
    dbg_shown: Option<Symbol>,
    /// The text of the module being elaborated.
    source: &'a str,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberAccess {
    Call,
    Bare,
}

impl Elaborator<'_> {
    fn clause(&mut self, clause: h::Clause) -> t::Clause {
        let super::ClauseSignature { signature, bounds } = self.facts.clauses[&clause.site].clone();
        self.plain_locals.clear();
        let guard = clause.guard.map(|expr| self.expr(expr));
        let body = self.body(clause.body);
        if let Some(value) = self.value
            && let Some(plain) = self.plain(&body.result)
        {
            self.plain_values.insert(value, plain);
        }
        t::Clause {
            span: clause.span,
            signature,
            bounds,
            patterns: clause.patterns,
            pattern_spans: clause.pattern_spans,
            guard,
            body,
            locals: clause.locals,
            effects: clause.effects,
        }
    }

    fn body(&mut self, body: h::Body) -> t::Body {
        t::Body {
            bindings: body
                .bindings
                .into_iter()
                .map(|binding| {
                    let value = self.expr(binding.value);
                    if let h::Pattern::Bind(local) = binding.pattern
                        && let Some(plain) = self.plain(&value)
                    {
                        self.plain_locals.insert(local, plain);
                    }
                    t::Binding {
                        pattern: binding.pattern,
                        pattern_span: binding.pattern_span,
                        value,
                    }
                })
                .collect(),
            result: self.expr(body.result),
        }
    }

    /// Returns the method or bound member that a site uses. A member read
    /// without a call is marked, because specialization may find that it's a
    /// field.
    fn target(&self, site: h::SiteId, access: MemberAccess) -> t::Target {
        if let Some(super::BoundMember { owner, member }) = self.facts.bound_sites.get(&site) {
            t::Target::Bound {
                owner: *owner,
                member: *member,
                bare: access == MemberAccess::Bare,
            }
        } else {
            t::Target::Direct(self.facts.methods[&site])
        }
    }

    /// Fills in the last argument of a `dbg`, which is a list, with the name
    /// and text of each small local that the value reads.
    ///
    /// The generated expressions have the span of the whole call, because the
    /// source has nothing for them.
    fn fill_locals(&mut self, span: Span, arguments: &mut [t::Expr]) {
        let [_, value, locals] = arguments else {
            return;
        };
        let t::ExprKind::List(elements, _) = &mut locals.kind else {
            unreachable!("a located `dbg` ends in a list");
        };
        let Some(member) = self.prelude.inspect else {
            return;
        };
        let str_ = Ty::named(self.prelude.str_, Vec::new());
        let read = debug::small_locals(value, self.source, |ty| self.is_small(ty));
        for read in read {
            let name = blessed::string(read.name.as_bytes(), self.prelude);
            let name = self.generated(span, str_, t::ExprKind::Literal(name));
            let local = self.generated(span, read.ty, t::ExprKind::Local(read.local));
            let target = t::Target::Bound {
                owner: read.ty,
                member,
                bare: false,
            };
            let text = self.generated(span, str_, t::ExprKind::Method(target, vec![local]));
            let pair = t::ExprKind::Tuple(vec![name, text]);
            elements.push(self.generated(span, Ty::tuple(vec![str_, str_]), pair));
        }
    }

    /// Returns whether `ty` is a number, a string or a type whose constructors
    /// have no fields. Their values take little room to print, and the host
    /// leaves out a long string.
    fn is_small(&self, ty: Ty) -> bool {
        let View::Named(name, []) = ty.view() else {
            return false;
        };
        let prelude = self.prelude;
        [
            prelude.nat,
            prelude.int,
            prelude.str_,
            prelude.bool_,
            prelude.order,
        ]
        .contains(&name)
            || prelude.words.iter().any(|word| word.ty == name)
            || prelude.floats.iter().any(|float| float.ty == name)
            || self.printed_enums.contains(&name)
    }

    /// Returns `expression` as a plain number, if it has the form of one.
    fn plain(&self, expression: &t::Expr) -> Option<t::Plain> {
        match &expression.kind {
            t::ExprKind::Literal(
                LiteralExpr::Natural(number)
                | LiteralExpr::Narrowed {
                    written: number, ..
                },
            ) => Some(t::Plain::Numeral(number.clone())),
            t::ExprKind::Numeral(numeral)
                if numeral.scale.is_none() && !numeral.sign.is_negative() =>
            {
                Some(t::Plain::Numeral(numeral.magnitude.clone()))
            }
            t::ExprKind::Local(local) => self.plain_locals.get(local).cloned(),
            t::ExprKind::Block(body) => self.plain(&body.result),
            t::ExprKind::Call(head, arguments) if arguments.is_empty() => match head.kind {
                t::ExprKind::Function(name) => Some(t::Plain::Value(name)),
                _ => None,
            },
            _ => {
                let site = expression.site;
                let is_plain = self.arithmetic.contains_key(&site);
                is_plain.then_some(t::Plain::Arithmetic(site))
            }
        }
    }

    fn note_arithmetic(
        &mut self,
        site: h::SiteId,
        span: Span,
        ty: Ty,
        operator: BinaryOp,
        arguments: &[t::Expr],
    ) {
        let operator = match operator {
            BinaryOp::Add => t::ArithmeticOperator::Add,
            BinaryOp::Subtract => t::ArithmeticOperator::Subtract,
            BinaryOp::Multiply => t::ArithmeticOperator::Multiply,
            BinaryOp::ShiftLeft => t::ArithmeticOperator::ShiftLeft,
            _ => return,
        };
        let [left, right] = arguments else {
            return;
        };
        let (Some(left), Some(right)) = (self.plain(left), self.plain(right)) else {
            return;
        };
        let arithmetic = t::Arithmetic {
            operator,
            sides: [left, right],
            at: ModuleSite::new(self.module, span),
            ty: (!self.is_generic).then_some(ty),
            value: self.value,
        };
        self.arithmetic.insert(site, arithmetic);
    }

    const fn generated(&mut self, span: Span, ty: Ty, kind: t::ExprKind) -> t::Expr {
        t::Expr {
            site: self.sites.fresh(),
            span,
            ty,
            kind,
        }
    }

    fn expr(&mut self, expression: h::Expr) -> t::Expr {
        let h::Expr { site, span, kind } = expression;
        let ty = *self
            .facts
            .expressions
            .get(site)
            .expect("checking records each expression's type");
        let kind = if let Some(literal) = self.facts.literals.get(site) {
            t::ExprKind::Literal(literal.clone())
        } else if let Some(numeral) = self.facts.deferred_numerals.get(site) {
            t::ExprKind::Numeral(numeral.clone())
        } else {
            match kind {
                h::ExprKind::Block(body) => t::ExprKind::Block(Box::new(self.body(*body))),
                h::ExprKind::Local(local) => t::ExprKind::Local(local),
                h::ExprKind::Global(name) => t::ExprKind::Function(name),
                h::ExprKind::Constructor(name) | h::ExprKind::Tag(name) => {
                    t::ExprKind::Constructor(name)
                }
                h::ExprKind::Associated(..) => {
                    t::ExprKind::Method(self.target(site, MemberAccess::Call), Vec::new())
                }
                h::ExprKind::Hole => unreachable!("a survey is not elaborated"),
                h::ExprKind::Number(_) | h::ExprKind::Character(_) | h::ExprKind::Decimal(..) => {
                    unreachable!("every numeral was elaborated or deferred")
                }
                h::ExprKind::String(parts) => {
                    let mut pieces = Vec::new();
                    for part in parts {
                        match part {
                            h::StringPart::Text(bytes) if bytes.is_empty() => {}
                            h::StringPart::Text(bytes) => {
                                let literal = blessed::string(&bytes, self.prelude);
                                pieces.push(self.generated(
                                    span,
                                    ty,
                                    t::ExprKind::Literal(literal),
                                ));
                            }
                            h::StringPart::Interpolation(value) => {
                                let mut piece = self.expr(value);
                                if let t::ExprKind::Interpolated { string, .. } = &mut piece.kind {
                                    *string = span;
                                }
                                pieces.push(piece);
                            }
                        }
                    }
                    let mut pieces = pieces.into_iter();
                    let mut joined = pieces
                        .next()
                        .expect("an interpolated string has an interpolation");
                    for piece in pieces {
                        joined = self.generated(
                            span,
                            ty,
                            t::ExprKind::Method(
                                t::Target::Direct(self.prelude.str_concat),
                                vec![joined, piece],
                            ),
                        );
                    }
                    return joined;
                }
                h::ExprKind::List(elements, Some(rest)) if elements.is_empty() => {
                    return self.expr(*rest);
                }
                h::ExprKind::List(elements, rest) => t::ExprKind::List(
                    elements.into_iter().map(|e| self.expr(e)).collect(),
                    rest.map(|rest| Box::new(self.expr(*rest))),
                ),
                h::ExprKind::Record(fields) => t::ExprKind::Record(
                    fields
                        .into_iter()
                        .map(|(name, value)| (name, self.expr(value)))
                        .collect(),
                ),
                h::ExprKind::Update(base, fields) => t::ExprKind::Update(
                    Box::new(self.expr(*base)),
                    fields
                        .into_iter()
                        .map(|(name, value)| (name, self.expr(value)))
                        .collect(),
                ),
                h::ExprKind::Tuple(members) => {
                    t::ExprKind::Tuple(members.into_iter().map(|e| self.expr(e)).collect())
                }
                h::ExprKind::Lambda(patterns, body) => {
                    t::ExprKind::Lambda(patterns, Box::new(self.expr(*body)))
                }
                h::ExprKind::Call(head, arguments) => {
                    let mut arguments: Vec<_> =
                        arguments.into_iter().map(|e| self.expr(e)).collect();
                    match &head.kind {
                        h::ExprKind::Global(name) if Some(*name) == self.dbg_shown => {
                            self.fill_locals(span, &mut arguments);
                            t::ExprKind::Call(Box::new(self.expr(*head)), arguments)
                        }
                        h::ExprKind::Associated(..) => {
                            t::ExprKind::Method(self.target(site, MemberAccess::Call), arguments)
                        }
                        h::ExprKind::Constructor(name) | h::ExprKind::Tag(name) => {
                            t::ExprKind::Construct(*name, arguments)
                        }
                        _ => t::ExprKind::Call(Box::new(self.expr(*head)), arguments),
                    }
                }
                h::ExprKind::Member(receiver, _) => {
                    let receiver = self.expr(*receiver);
                    match self.facts.projections.get(&site) {
                        Some(field) => t::ExprKind::Project(Box::new(receiver), *field),
                        None => t::ExprKind::Method(
                            self.target(site, MemberAccess::Bare),
                            vec![receiver],
                        ),
                    }
                }
                h::ExprKind::Method(receiver, _, _, arguments)
                    if self.sites.is_interpolated(site) =>
                {
                    debug_assert!(
                        arguments.is_empty(),
                        "an interpolation's `inspect` takes no arguments"
                    );
                    let target = self.target(site, MemberAccess::Call);
                    t::ExprKind::Interpolated {
                        target,
                        value: Box::new(self.expr(*receiver)),
                        string: span,
                    }
                }
                h::ExprKind::Method(receiver, _, _, arguments) => {
                    let target = self.target(site, MemberAccess::Call);
                    let arguments = std::iter::once(*receiver)
                        .chain(arguments)
                        .map(|e| self.expr(e))
                        .collect();
                    t::ExprKind::Method(target, arguments)
                }
                h::ExprKind::Try(value) => t::ExprKind::Try(Box::new(self.expr(*value))),
                h::ExprKind::Return(value) => t::ExprKind::Return(Box::new(self.expr(*value))),
                h::ExprKind::Is(test) => {
                    let h::Test { value, pattern, .. } = *test;
                    t::ExprKind::Is(Box::new(self.expr(value)), pattern)
                }
                h::ExprKind::Match(value, arms) => t::ExprKind::Match(
                    Box::new(self.expr(*value)),
                    arms.into_iter()
                        .map(|arm| t::Arm {
                            pattern: arm.pattern,
                            pattern_span: arm.pattern_span,
                            guard: arm.guard.map(|guard| self.expr(guard)),
                            body: self.expr(arm.body),
                        })
                        .collect(),
                ),
                h::ExprKind::If(condition, yes, no) => t::ExprKind::If(
                    Box::new(self.expr(*condition)),
                    Box::new(self.expr(*yes)),
                    Box::new(self.expr(*no)),
                ),
                h::ExprKind::Unary(_, value) => t::ExprKind::Method(
                    self.target(site, MemberAccess::Call),
                    vec![self.expr(*value)],
                ),
                h::ExprKind::Binary(BinaryOp::And | BinaryOp::Or, left, right) => {
                    let target = self.target(site, MemberAccess::Call);
                    let left = Box::new(self.expr(*left));
                    let right = Box::new(self.expr(*right));
                    t::ExprKind::Connective(target, left, right)
                }
                h::ExprKind::Binary(operator, left, right) => {
                    let target = self.target(site, MemberAccess::Call);
                    let arguments = vec![self.expr(*left), self.expr(*right)];
                    self.note_arithmetic(site, span, ty, operator, &arguments);
                    let call = t::ExprKind::Method(target, arguments);
                    let view = match operator {
                        BinaryOp::Less => Some((self.prelude.order, self.prelude.order_lt)),
                        BinaryOp::LessEqual => Some((self.prelude.order, self.prelude.order_le)),
                        BinaryOp::Greater => Some((self.prelude.order, self.prelude.order_gt)),
                        BinaryOp::GreaterEqual => Some((self.prelude.order, self.prelude.order_ge)),
                        BinaryOp::NotEqual => Some((self.prelude.bool_, self.prelude.bool_not)),
                        _ => None,
                    };
                    if let Some((comparison_type, view)) = view {
                        let compared =
                            self.generated(span, Ty::named(comparison_type, Vec::new()), call);
                        t::ExprKind::Method(t::Target::Direct(view), vec![compared])
                    } else {
                        call
                    }
                }
            }
        };
        t::Expr {
            site,
            span,
            ty,
            kind,
        }
    }
}
