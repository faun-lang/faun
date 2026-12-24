//! A value returned at a wider type than it is built at. Where it is a call
//! to a definition that can give the wider type itself, that definition is
//! specialized to give it, so nothing is rebuilt on the way out. A
//! callback written in place in such a call is built at the wider type too.

use super::{
    Binding, Body, Callable, Expr, ExprKind, FunctionKey, HashMap, Instance, LocateDefect,
    ModuleId, ModuleSite, PassError, Signature, Specializer, StepError, Type, TypeKind,
    TypeVariable, convert_pattern, h, match_parameters, match_type, ordinary_variables,
    substitute_type, t,
};
use crate::check::{Ty, View};

impl Specializer<'_> {
    /// A function's body, its value given at the type the function answers.
    pub(super) fn answered(
        &mut self,
        module: ModuleId,
        body: &t::Body,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Body, PassError> {
        match self.answer {
            Some(answer) => self.body_at(module, body, substitution, answer),
            None => self.body(module, body, substitution),
        }
    }

    /// The value of a `return`, at the type the function answers.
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

    fn body_at(
        &mut self,
        module: ModuleId,
        body: &t::Body,
        substitution: &HashMap<TypeVariable, Type>,
        target: Type,
    ) -> Result<Body, PassError> {
        let bindings = body
            .bindings
            .iter()
            .map(|binding| {
                Ok(Binding {
                    pattern: convert_pattern(&binding.pattern),
                    value: self.expr(module, &binding.value, substitution)?,
                })
            })
            .collect::<Result<_, PassError>>()?;
        let result = self
            .widened(module, &body.result, substitution, target)
            .or_defect_at(ModuleSite {
                module,
                span: body.result.span,
            })?;
        Ok(Body { bindings, result })
    }

    /// The operand of `?`, its failure built at the type the enclosing
    /// function returns it at where the call can give that.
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

    /// `value`, built at `target`.
    pub(super) fn widened(
        &mut self,
        module: ModuleId,
        value: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
        target: Type,
    ) -> Result<Expr, StepError> {
        let span = value.span;
        let given = self.site_type(&value.ty, substitution)?;
        // The branches of a value already at the type may not be.
        let branches = matches!(
            value.kind,
            t::ExprKind::If(..) | t::ExprKind::Match(..) | t::ExprKind::Block(_)
        );
        // A value already at the type, or one that never arrives.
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
                let body = self.body_at(module, body, substitution, target)?;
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
            // An early return gives no value here.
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

    /// `value` from a definition specialized to give `target` where it is
    /// a call and every clause of the definition can, and as written
    /// otherwise.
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

    /// A call of the definition `name` that gives `result`, requested at
    /// `span`.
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

    /// The parameters at which `name` gives `target` where it gave
    /// `original`: its arguments' own types, or with each callback written
    /// in place given at the wider type the callback's result then has.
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

    /// A lambda at `ty`, its body given at the result `ty` has.
    pub(super) fn lambda(
        &mut self,
        module: ModuleId,
        site: h::SiteId,
        patterns: &[t::Pattern],
        body: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
        ty: Type,
    ) -> Result<ExprKind, StepError> {
        let answer = match ty.kind() {
            TypeKind::Function(signature) => Some(signature.result),
            _ => None,
        };
        let outer = std::mem::replace(&mut self.answer, answer);
        let body = match answer {
            Some(answer) => self.widened(module, body, substitution, answer),
            None => self.expr(module, body, substitution).map_err(Into::into),
        };
        self.answer = outer;
        Ok(ExprKind::Lambda(
            site,
            patterns.iter().map(convert_pattern).collect(),
            Box::new(body?),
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

    /// Whether every clause of `name` gives `signature` where it gave
    /// `original`, with the same bounds met: only variables no bound
    /// mentions change.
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
