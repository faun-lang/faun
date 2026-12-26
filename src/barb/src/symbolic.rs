//! Partially evaluate a function on symbolic arguments. Operations on
//! constants use the ordinary evaluator. The remaining arithmetic is a
//! shared expression in the parameters, so using a value twice costs two
//! references even when it stands for a large computation.

use std::rc::Rc;

use super::budget::{Budget, FoldLimits};
use super::constant::OwnedConstant;
use super::evaluate::Evaluator;
use super::recognised::Recognised;
use super::{
    Atom, Body, ConstantView, Expr, ExprId, FnId, Operation, Program, TypeShape, type_shape,
};

pub(super) enum Term {
    Parameter(usize),
    Known(OwnedConstant),
    Call(Operation, Rc<Self>, Rc<Self>),
}

impl Term {
    pub(super) fn number(&self, program: &Program) -> Option<num_bigint::BigUint> {
        let Self::Known(constant) = self else {
            return None;
        };
        let value =
            super::single_field_constant(program, constant.as_constant(program.type_info()));
        let ConstantView::Natural(number) = value.view() else {
            return None;
        };
        Some(number.to_biguint())
    }
}

/// Charge the whole definition for its constant work, including calls in
/// helpers. The expression limit also charges bindings whose result is unused.
pub(super) fn evaluate(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
    remaining: usize,
    depth: usize,
) -> Option<Rc<Term>> {
    let body = program.function(id).body()?;
    let mut args = (0..program.params(id).len())
        .map(|i| Rc::new(Term::Parameter(i)))
        .collect();
    Reader {
        evaluator: Evaluator {
            program,
            recognised,
        },
        remaining,
        depth,
        nesting: 64,
        budget: Budget::new(FoldLimits {
            work: 100_000,
            work_per_function: 100_000,
            max_bytes: 1024,
            max_depth: 64,
        }),
    }
    .body(body, &mut args)
}

struct Reader<'a> {
    evaluator: Evaluator<'a>,
    remaining: usize,
    depth: usize,
    nesting: usize,
    budget: Budget,
}

impl Reader<'_> {
    fn body(&mut self, body: Body, scope: &mut Vec<Rc<Term>>) -> Option<Rc<Term>> {
        for &id in self.evaluator.program.bindings(body.bindings) {
            let value = self.expr(id, scope)?;
            scope.push(value);
        }
        self.expr(body.tail, scope)
    }

    fn expr(&mut self, id: ExprId, scope: &mut Vec<Rc<Term>>) -> Option<Rc<Term>> {
        self.remaining = self.remaining.checked_sub(1)?;
        let atom = |a: Atom| scope[a.0.index()].clone();
        let program = self.evaluator.program;
        let args = |range| {
            program
                .atoms(range)
                .iter()
                .copied()
                .map(atom)
                .collect::<Vec<_>>()
        };
        match program.expr(id) {
            Expr::Atom(a) => Some(atom(a)),
            Expr::Static(value) => Some(Rc::new(Term::Known(
                program.constant(value).to_owned(&mut self.budget).ok()?,
            ))),
            Expr::Call(callee, fields) => self.call(callee, args(fields)),
            Expr::Con(ctor, fields) => self.construct(ctor, &args(fields)),
            Expr::Match(on, arms) => self.matched(atom(on), arms, scope),
        }
    }

    /// Evaluates a construction whose fields are all constants. Otherwise only
    /// a wrapper is accepted, and its term is that of its field.
    fn construct(&mut self, ctor: super::CtorId, fields: &[Rc<Term>]) -> Option<Rc<Term>> {
        if let Some(known) = known_all(fields) {
            let constant = self
                .evaluator
                .construct(ctor, &known, &mut self.budget)
                .ok()?;
            return Some(Rc::new(Term::Known(constant)));
        }
        let program = self.evaluator.program;
        matches!(
            type_shape(program, program.ctor(ctor).owner),
            TypeShape::Wrapper { .. }
        )
        .then(|| fields[0].clone())
    }

    /// Follows the arm that a constant selects, or the only arm of a match on a
    /// wrapper. Returns `None` for any other match.
    fn matched(
        &mut self,
        on: Rc<Term>,
        arms: super::Range,
        scope: &mut Vec<Rc<Term>>,
    ) -> Option<Rc<Term>> {
        let program = self.evaluator.program;
        let arms = program.arms(arms);
        let mark = scope.len();
        let body = if let Term::Known(constant) = &*on {
            let parts = constant
                .as_constant(program.type_info())
                .parts(&mut self.budget)
                .ok()?;
            let arm = arms.iter().find(|arm| arm.ctor == parts.ctor)?;
            scope.extend(parts.fields.into_iter().map(|c| Rc::new(Term::Known(c))));
            arm.body
        } else {
            let [arm] = arms else { return None };
            super::single_field(program, program.ctor(arm.ctor).owner)?;
            scope.push(on);
            arm.body
        };
        self.nesting = self.nesting.checked_sub(1)?;
        let result = self.body(body, scope);
        self.nesting += 1;
        scope.truncate(mark);
        result
    }

    /// Evaluates a call whose arguments are all constants. Otherwise returns a
    /// term for a recognized operation, or follows the callee's body.
    fn call(&mut self, callee: FnId, mut args: Vec<Rc<Term>>) -> Option<Rc<Term>> {
        let operation = self.evaluator.recognised.operation(callee);
        if operation.is_none() && self.depth == 0 {
            return None;
        }
        if let Some(known) = known_all(&args) {
            let constant = self.evaluator.call(callee, known, &mut self.budget).ok()?;
            return Some(Rc::new(Term::Known(constant)));
        }
        if let Some(operation) = operation {
            let [a, b] = <[_; 2]>::try_from(args).ok()?;
            return Some(Rc::new(Term::Call(operation, a, b)));
        }
        let body = self.evaluator.program.function(callee).body()?;
        self.depth = self.depth.checked_sub(1)?;
        let result = self.body(body, &mut args);
        self.depth += 1;
        result
    }
}

fn known_all(terms: &[Rc<Term>]) -> Option<Vec<OwnedConstant>> {
    terms
        .iter()
        .map(|term| match &**term {
            Term::Known(constant) => Some(constant.clone()),
            _ => None,
        })
        .collect()
}
