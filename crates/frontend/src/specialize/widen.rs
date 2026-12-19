//! A value returned at a wider type than it is built at. Where it is a call
//! to a definition that can give the wider type itself, that definition is
//! specialized to give it, so nothing is rebuilt on the way out.

use super::{
    Binding, Body, Expr, ExprKind, FunctionKey, HashMap, Instance, LocateDefect, ModuleId,
    ModuleSite, PassError, Signature, Specializer, StepError, Type, TypeKind, TypeVariable,
    convert_pattern, match_parameters, t,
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
        // A value already at the type, or one that never arrives.
        if given == target || given == Type::empty() {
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
        match &value.kind {
            t::ExprKind::Call(head, arguments)
                if let t::ExprKind::Function(name) = head.kind
                    && given != target =>
            {
                let mut signature = self.site_type(&head.ty, substitution)?.into_signature()?;
                signature.result = target;
                if !self.gives(name, given, &signature) {
                    return Ok(self.expr(module, value, substitution)?);
                }
                let arguments = self.each(module, arguments, substitution)?;
                let key = FunctionKey {
                    name,
                    signature,
                    instance: Instance::Written,
                };
                self.request_from(key.clone(), ModuleSite { module, span })?;
                Ok(Expr {
                    module,
                    span,
                    ty: target,
                    kind: ExprKind::DirectCall(key, arguments),
                })
            }
            t::ExprKind::Method(method @ t::Target::Direct(_), arguments)
                if !arguments.is_empty() && given != target =>
            {
                let name = self.target_name(method, substitution)?;
                let arguments = self.each(module, arguments, substitution)?;
                let signature = Signature {
                    parameters: arguments.iter().map(|argument| argument.ty).collect(),
                    result: target,
                };
                let ty = if self.gives(name, given, &signature) {
                    target
                } else {
                    given
                };
                let kind = self.method_call(module, span, ty, name, arguments)?;
                Ok(Expr {
                    module,
                    span,
                    ty,
                    kind,
                })
            }
            _ => Ok(self.expr(module, value, substitution)?),
        }
    }

    fn each(
        &mut self,
        module: ModuleId,
        values: &[t::Expr],
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Vec<Expr>, PassError> {
        values
            .iter()
            .map(|value| self.expr(module, value, substitution))
            .collect()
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
    /// `given`, with the same bounds met: only variables no bound mentions
    /// change.
    fn gives(&self, name: crate::Symbol, given: Type, signature: &Signature) -> bool {
        if self.is_structural(name, &signature.parameters) {
            return false;
        }
        let Some(function) = self.definitions.get(&name) else {
            return false;
        };
        let t::Definition::Body(clauses) = &function.definition else {
            return false;
        };
        let original = Signature {
            parameters: signature.parameters.clone(),
            result: given,
        };
        clauses.iter().all(|clause| {
            let (mut before, mut after) = (HashMap::default(), HashMap::default());
            let parameters = &clause.signature.parameters;
            let result = &clause.signature.result;
            if match_parameters(parameters, result, &original, &mut before).is_err()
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
