//! Returns a value at a wider type than the one it's built at.
//!
//! For example, a function whose result is `[A, B]` may end in a call whose
//! result is `[A]`. If the called definition can give the wider type, it's
//! specialized to do so, and the value doesn't have to be rebuilt. If a lambda
//! is written as an argument of that call, it's built at the wider type too.

use super::{
    Callable, Expr, ExprKind, FunctionKey, HashMap, Instance, ModuleId, ModuleSite, PassError,
    Signature, Specializer, StepError, Type, TypeKind, TypeVariable, defect, h, match_parameters,
    match_type, ordinary_variables, substitute_type, t,
};
use crate::check::{Ty, View};

impl Specializer<'_> {
    /// Specializes the value of a `return` at the type that the function
    /// returns.
    pub(super) fn returned(
        &mut self,
        module: ModuleId,
        value: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Expr, StepError> {
        match self.answer {
            Some(answer) => self.widened(module, value, substitution, answer),
            None => Ok(self.expr(module, value, substitution)?),
        }
    }

    /// Specializes the operand of `?`. If the operand is a call that can give
    /// it, the `Error` is built at the type that the enclosing function
    /// returns.
    pub(super) fn tried(
        &mut self,
        module: ModuleId,
        value: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Expr, StepError> {
        if let Some(answer) = self.answer
            && let TypeKind::Named(result, answered) = answer.kind()
            && *result == self.prelude.result
            && let TypeKind::Named(_, given) = self.site_type(&value.ty, substitution)?.kind()
            && let ([ok, _], [_, error]) = (given.as_slice(), answered.as_slice())
        {
            let target = Type::named(*result, vec![*ok, *error]);
            return self.giving(module, value, substitution, target);
        }
        self.expr(module, value, substitution).map_err(Into::into)
    }

    /// Specializes `value` and gives it the type `target`.
    pub(super) fn widened(
        &mut self,
        module: ModuleId,
        value: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
        target: Type,
    ) -> Result<Expr, StepError> {
        let span = value.span;
        let given = self.site_type(&value.ty, substitution)?;
        // An `if` can have the right type although its branches don't, so look
        // inside.
        let branches = matches!(
            value.kind,
            t::ExprKind::If(..) | t::ExprKind::Match(..) | t::ExprKind::Block(_)
        );
        // The value already has the type, or it has the type `[]` and is never
        // returned.
        if (given == target && !branches) || given == Type::empty() {
            return Ok(self.expr(module, value, substitution)?);
        }
        let at = |kind| Expr {
            module,
            span,
            ty: target,
            kind,
        };
        match &value.kind {
            t::ExprKind::Construct(name, fields) => {
                if let Some(types) = target.fields_of(*name, &self.data, self.symbols)?
                    && types.len() == fields.len()
                {
                    let fields = self.each_widened(module, fields, substitution, &types)?;
                    return Ok(at(ExprKind::Construct(*name, fields)));
                }
            }
            t::ExprKind::Constructor(name)
                if !matches!(target.kind(), TypeKind::Function(_))
                    && target
                        .fields_of(*name, &self.data, self.symbols)?
                        .is_some_and(|types| types.is_empty()) =>
            {
                return Ok(at(ExprKind::Construct(*name, Vec::new())));
            }
            t::ExprKind::Tuple(members) => {
                if let TypeKind::Tuple(types) = target.kind()
                    && types.len() == members.len()
                {
                    let members = self.each_widened(module, members, substitution, types)?;
                    return Ok(at(ExprKind::Tuple(members)));
                }
            }
            t::ExprKind::If(condition, yes, no) => {
                let condition = self.expr(module, condition, substitution)?;
                let yes = self.widened(module, yes, substitution, target)?;
                let no = self.widened(module, no, substitution, target)?;
                return Ok(at(ExprKind::If(
                    Box::new(condition),
                    Box::new(yes),
                    Box::new(no),
                )));
            }
            t::ExprKind::Match(value, arms) => {
                let kind = self.matched(module, span, value, arms, substitution, Some(target))?;
                return Ok(at(kind));
            }
            t::ExprKind::Block(body) => {
                let body = self.lines(
                    module,
                    &body.bindings,
                    &body.result,
                    substitution,
                    Some(target),
                )?;
                return Ok(at(ExprKind::Block(Box::new(body))));
            }
            t::ExprKind::Lambda(patterns, body)
                if let (TypeKind::Function(wanted), TypeKind::Function(written)) =
                    (target.kind(), given.kind())
                    && wanted.parameters == written.parameters =>
            {
                let kind = self.lambda(module, value.site, patterns, body, substitution, target)?;
                return Ok(at(kind));
            }
            // An early return gives no value here, so only the value it returns
            // is widened.
            t::ExprKind::Return(returned) => {
                let returned = self.returned(module, returned, substitution)?;
                return Ok(at(ExprKind::Return(Box::new(returned))));
            }
            _ => {}
        }
        let value = self.giving(module, value, substitution, target)?;
        if value.ty == target {
            return Ok(value);
        }
        Ok(Expr {
            module,
            span,
            ty: target,
            kind: ExprKind::Widen(Box::new(value)),
        })
    }

    /// Specializes `value`. If it's a call and every clause of the definition
    /// can give `target`, the definition is specialized to give it. Otherwise
    /// the value keeps its own type.
    fn giving(
        &mut self,
        module: ModuleId,
        value: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
        target: Type,
    ) -> Result<Expr, StepError> {
        let span = value.span;
        let given = self.site_type(&value.ty, substitution)?;
        let (name, arguments) = match &value.kind {
            t::ExprKind::Call(head, arguments) if let t::ExprKind::Function(name) = head.kind => {
                (name, arguments)
            }
            t::ExprKind::Method(method @ t::Target::Direct(_), arguments)
                if !arguments.is_empty() =>
            {
                (self.target_name(method, substitution)?, arguments)
            }
            _ => return Ok(self.expr(module, value, substitution)?),
        };
        let written = arguments
            .iter()
            .map(|argument| self.site_type(&argument.ty, substitution))
            .collect::<Result<Vec<_>, _>>()?;
        let original = Signature {
            parameters: written.clone(),
            result: given,
        };
        let Some(parameters) = self.given_parameters(name, arguments, &original, target) else {
            return Ok(self.expr(module, value, substitution)?);
        };
        let arguments = arguments
            .iter()
            .zip(written.iter().zip(&parameters))
            .map(|(argument, (written, wanted))| {
                if written == wanted {
                    Ok(self.expr(module, argument, substitution)?)
                } else {
                    self.widened(module, argument, substitution, *wanted)
                }
            })
            .collect::<Result<Vec<_>, StepError>>()?;
        Ok(Expr {
            module,
            span,
            ty: target,
            kind: if let t::ExprKind::Call(..) = value.kind {
                self.direct_call(module, span, name, arguments, target)?
            } else {
                self.method_call(module, span, target, name, arguments)?
            },
        })
    }

    /// Returns a call of the definition `name` that gives `result`, and
    /// requests that copy of the definition for the call at `span`.
    pub(super) fn direct_call(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        name: crate::Symbol,
        arguments: Vec<Expr>,
        result: Type,
    ) -> Result<ExprKind, PassError> {
        let key = FunctionKey {
            name,
            signature: Signature {
                parameters: arguments.iter().map(|argument| argument.ty).collect(),
                result,
            },
            instance: Instance::Written,
        };
        self.request_from(key.clone(), ModuleSite { module, span })?;
        Ok(ExprKind::DirectCall(key, arguments))
    }

    /// Returns the parameter types with which `name` gives `target` in place of
    /// the original result.
    ///
    /// These are the types of the arguments as they are. If that doesn't work,
    /// each lambda written as an argument gets the wider type that `target`
    /// requires.
    fn given_parameters(
        &self,
        name: crate::Symbol,
        arguments: &[t::Expr],
        original: &Signature,
        target: Type,
    ) -> Option<Vec<Type>> {
        if original.result == target {
            return None;
        }
        let same = Signature {
            parameters: original.parameters.clone(),
            result: target,
        };
        if self.gives(name, original, &same) {
            return Some(same.parameters);
        }
        let lambda = |argument: &t::Expr| matches!(argument.kind, t::ExprKind::Lambda(..));
        if !arguments.iter().any(lambda) {
            return None;
        }
        let t::Definition::Body(clauses) = &self.definitions.get(&name)?.definition else {
            return None;
        };
        let clause = clauses.first()?;
        let mut matched = HashMap::default();
        match_type(&clause.signature.result, target, &mut matched).ok()?;
        for ((parameter, argument), ty) in clause
            .signature
            .parameters
            .iter()
            .zip(arguments)
            .zip(&original.parameters)
        {
            if !lambda(argument) {
                match_type(parameter, *ty, &mut matched).ok()?;
            }
        }
        let parameters = clause
            .signature
            .parameters
            .iter()
            .zip(arguments)
            .zip(&original.parameters)
            .map(|((parameter, argument), ty)| {
                if !lambda(argument) {
                    return Some(*ty);
                }
                let mut variables = Vec::new();
                ordinary_variables(parameter, &mut variables);
                if !variables
                    .iter()
                    .all(|variable| matched.contains_key(variable))
                {
                    return None;
                }
                substitute_type(parameter, &matched, self.symbols).ok()
            })
            .collect::<Option<Vec<_>>>()?;
        let wider = Signature {
            parameters,
            result: target,
        };
        self.gives(name, original, &wider)
            .then_some(wider.parameters)
    }

    /// Specializes a lambda at the type `ty`, and builds its body at the result
    /// type of `ty`.
    pub(super) fn lambda(
        &mut self,
        module: ModuleId,
        site: h::SiteId,
        patterns: &[t::Pattern],
        body: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
        ty: Type,
    ) -> Result<ExprKind, StepError> {
        let TypeKind::Function(signature) = ty.kind() else {
            return Err(defect("a lambda's type is not a function").into());
        };
        let outer = self.answer.replace(signature.result);
        let specialized = self.widened(module, body, substitution, signature.result);
        self.answer = outer;
        let written = ModuleSite {
            module,
            span: body.span,
        };
        let rows = self.rows(written, patterns, &signature.parameters, None)?;
        Ok(ExprKind::Lambda(
            site,
            rows,
            Box::new(specialized?),
            Callable,
        ))
    }

    fn each_widened(
        &mut self,
        module: ModuleId,
        values: &[t::Expr],
        substitution: &HashMap<TypeVariable, Type>,
        targets: &[Type],
    ) -> Result<Vec<Expr>, StepError> {
        values
            .iter()
            .zip(targets)
            .map(|(value, target)| self.widened(module, value, substitution, *target))
            .collect()
    }

    /// Returns whether every clause of `name` that gives `original` can also
    /// give `signature`. A type variable may only change if no bound mentions
    /// it, so that the same bounds are met.
    fn gives(&self, name: crate::Symbol, original: &Signature, signature: &Signature) -> bool {
        if self.is_structural(name, &signature.parameters) {
            return false;
        }
        let Some(function) = self.definitions.get(&name) else {
            return false;
        };
        let t::Definition::Body(clauses) = &function.definition else {
            return false;
        };
        clauses.iter().all(|clause| {
            let (mut before, mut after) = (HashMap::default(), HashMap::default());
            let parameters = &clause.signature.parameters;
            let result = &clause.signature.result;
            if match_parameters(parameters, result, original, &mut before).is_err()
                || match_parameters(parameters, result, signature, &mut after).is_err()
            {
                return false;
            }
            clause.bounds.iter().all(|bound| {
                after.iter().all(|(variable, ty)| {
                    before.get(variable) == Some(ty)
                        || !(mentions(bound.owner, *variable) || mentions(bound.ty, *variable))
                })
            })
        })
    }
}

fn mentions(ty: Ty, variable: TypeVariable) -> bool {
    if !ty.has_variables() {
        return false;
    }
    match ty.view() {
        View::Var(_) | View::Rigid(_) => ty.as_variable() == Some(variable),
        _ => ty.parts().into_iter().any(|part| mentions(part, variable)),
    }
}
