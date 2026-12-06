use super::{
    Advised, Conversion, Defect, Expr, ExprKind, FunctionKey, HashMap, Instance, IntegerLiteral,
    LiteralExpr, LocateDefect, ModuleId, ModuleSite, Narrowed, Notation, NumeralType, PassError,
    Signature, Specializer, Symbol, Type, TypeKind, View, defect, located, match_signature,
    match_type, scheme_result, substitute_type, surface_type, t,
};

use crate::check::{DECIMAL_NOTE, NUMERAL_NOTE};

impl Specializer<'_> {
    /// A numeral at its type here: elaborated by checking where that type
    /// was known there, and here where it was generic.
    pub(super) fn numeral(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        numeral: &t::Numeral,
        ty: Type,
    ) -> Result<Expr, PassError> {
        if let Some(scale) = numeral.scale {
            let float = match ty.kind() {
                TypeKind::Named(name, arguments) if arguments.is_empty() => {
                    self.prelude.floats.iter().find(|float| float.ty == *name)
                }
                _ => None,
            }
            .ok_or_else(|| {
                self.not_numeric(ModuleSite { module, span }, ty)
                    .note(DECIMAL_NOTE)
            })?;
            let literal =
                crate::blessed::decimal(numeral.magnitude.clone(), scale, numeral.sign, float);
            return self.literal(module, span, &literal, ty);
        }
        self.natural_numeral(
            module,
            span,
            IntegerLiteral {
                magnitude: numeral.magnitude.clone(),
                sign: numeral.sign,
                notation: numeral.notation,
            },
            ty,
        )
    }

    /// A numeral with no point, `magnitude` negated or not and written as
    /// a character literal or not, at `ty`, which must be one a numeral can
    /// be.
    pub(super) fn natural_numeral(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        numeral: IntegerLiteral,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let kind = match ty.kind() {
            TypeKind::Named(name, arguments)
                if arguments.is_empty() && *name == self.prelude.nat =>
            {
                Some(NumeralType::Nat)
            }
            TypeKind::Named(name, arguments)
                if arguments.is_empty() && *name == self.prelude.int =>
            {
                Some(NumeralType::Int)
            }
            TypeKind::Named(name, arguments) if arguments.is_empty() => self
                .prelude
                .words
                .iter()
                .find(|word| word.ty == *name)
                .map(NumeralType::Word),
            _ => None,
        }
        .ok_or_else(|| {
            self.not_numeric(ModuleSite { module, span }, ty)
                .note(NUMERAL_NOTE)
        })?;
        if numeral.notation == Notation::Character {
            crate::blessed::character(&numeral.magnitude, kind, self.prelude)
                .map_err(|failure| failure.advise(located(module, span, &failure.to_string())))?;
        }
        let literal = crate::blessed::numeral(numeral, kind, self.prelude)
            .map_err(|failure| located(module, span, &failure.to_string()))?;
        self.literal(module, span, &literal, ty)
    }

    fn not_numeric(&self, ModuleSite { module, span }: ModuleSite, ty: Type) -> PassError {
        let message = match ty.kind() {
            TypeKind::Named(name, _) => {
                format!(
                    "this numeral cannot be a `{}`",
                    self.symbols.spelling(*name)
                )
            }
            _ => "this numeral cannot have the type it is used at".to_owned(),
        };
        located(module, span, &message)
    }

    /// `low <= high` at `ty`: the `le` view of what `ty`'s `cmp` answers.
    pub(super) fn at_most(
        &mut self,
        site: ModuleSite,
        low: Expr,
        high: Expr,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let ModuleSite { module, span } = site;
        let cmp = self
            .prelude
            .cmp
            .ok_or_else(|| defect("nothing declares `cmp`, which tests a range"))
            .or_defect_at(site)?;
        let order = Type::named(self.prelude.order, Vec::new());
        let bool_ty = Type::named(self.prelude.bool_, Vec::new());
        let target = self
            .implementation(ty, cmp)
            .map_err(|_| defect("a range's type has no `cmp`").at(site))?;
        let compare = self
            .method_key(target, ty, std::slice::from_ref(&ty), order)
            .or_defect_at(site)?;
        self.request_at(compare.clone(), site)?;
        let view = self
            .method_key(self.prelude.order_le, order, &[], bool_ty)
            .or_defect_at(site)?;
        self.request(view.clone());
        let compared = Expr {
            module,
            span,
            ty: order,
            kind: ExprKind::DirectCall(compare, vec![low, high]),
        };
        Ok(Expr {
            module,
            span,
            ty: bool_ty,
            kind: ExprKind::DirectCall(view, vec![compared]),
        })
    }

    pub(super) fn method_key(
        &self,
        name: Symbol,
        receiver: Type,
        arguments: &[Type],
        result: Type,
    ) -> Result<FunctionKey, Defect> {
        let mut parameters = Vec::with_capacity(arguments.len() + 1);
        parameters.push(receiver);
        parameters.extend_from_slice(arguments);
        let signature = Signature { parameters, result };
        if self.is_structural(name, &signature.parameters) {
            return Ok(FunctionKey {
                name,
                signature,
                instance: Instance::Written,
            });
        }
        let scheme = self
            .definitions
            .get(&name)
            .map(|function| &function.scheme)
            .ok_or_else(|| defect("a method has no inferred scheme"))?;
        let mut substitution = HashMap::default();
        match_signature(&scheme.ty, &signature, &mut substitution)?;
        Ok(FunctionKey {
            name,
            signature,
            instance: Instance::Written,
        })
    }

    pub(super) fn literal(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        literal: &LiteralExpr,
        expected: Type,
    ) -> Result<Expr, PassError> {
        let site = ModuleSite { module, span };
        let kind = match literal {
            LiteralExpr::Narrowed {
                from_nat,
                written,
                notation,
            } => {
                let value = self.narrowed(
                    module,
                    span,
                    Conversion {
                        from_nat: *from_nat,
                        written,
                        notation: *notation,
                    },
                    expected,
                )?;
                return self.literal(module, span, &value, expected);
            }
            LiteralExpr::Natural(magnitude) => ExprKind::Natural(magnitude.clone()),
            LiteralExpr::Bytes(bytes) => ExprKind::Bytes(bytes.clone()),
            LiteralExpr::Construct(constructor, fields) => {
                let field_types = self
                    .constructor_fields(*constructor, expected)
                    .or_defect_at(site)?;
                if fields.len() != field_types.len() {
                    return Err(defect(
                        "a literal constructor's arity differs from its declaration",
                    )
                    .at(site));
                }
                ExprKind::Construct(
                    *constructor,
                    fields
                        .iter()
                        .zip(field_types)
                        .map(|(field, ty)| self.literal(module, span, field, ty))
                        .collect::<Result<_, _>>()?,
                )
            }
            LiteralExpr::Call(function, arguments) => {
                let scheme = self
                    .definitions
                    .get(function)
                    .map(|function| &function.scheme)
                    .ok_or_else(|| defect("a literal helper has no inferred scheme"))
                    .or_defect_at(site)?;
                let signature = scheme_result(scheme, expected, self.symbols).or_defect_at(site)?;
                if arguments.len() != signature.parameters.len() {
                    return Err(
                        defect("a literal helper's arity differs from its declaration").at(site),
                    );
                }
                let key = FunctionKey {
                    name: *function,
                    signature,
                    instance: Instance::Written,
                };
                self.request(key.clone());
                let arguments = arguments
                    .iter()
                    .zip(&key.signature.parameters)
                    .map(|(argument, ty)| self.literal(module, span, argument, *ty))
                    .collect::<Result<_, _>>()?;
                ExprKind::DirectCall(key, arguments)
            }
        };
        Ok(Expr {
            module,
            span,
            ty: expected,
            kind,
        })
    }

    /// The literal building what `from_nat` answers `Ok` with for the
    /// number `written` at `expected`, rejected where it answers `Err`.
    pub(super) fn narrowed(
        &self,
        module: ModuleId,
        span: crate::ast::Span,
        Conversion {
            from_nat,
            written,
            notation,
        }: Conversion<'_>,
        expected: Type,
    ) -> Result<LiteralExpr, PassError> {
        let site = ModuleSite { module, span };
        let name = match expected.kind() {
            TypeKind::Named(name, _) => self.symbols.spelling(*name).to_string(),
            _ => "its type".to_owned(),
        };
        let scheme = self
            .definitions
            .get(&from_nat)
            .map(|function| &function.scheme)
            .ok_or_else(|| defect("`from_nat` has no inferred scheme"))
            .or_defect_at(site)?;
        let ok = match scheme.ty.view() {
            View::Function([_], result) => match result.view() {
                View::Named(result, [ok, _]) if result == self.prelude.result => Some(*ok),
                _ => None,
            },
            _ => None,
        }
        .ok_or_else(|| defect(format!("`{name}.from_nat` does not return a `Result`")).at(site))?;
        let mut substitution = HashMap::default();
        match_type(&ok, expected, &mut substitution).or_defect_at(site)?;
        let key = FunctionKey {
            name: from_nat,
            signature: substitute_type(&scheme.ty, &substitution, self.symbols)
                .and_then(Type::into_signature)
                .or_defect_at(site)?,
            instance: Instance::Written,
        };
        let member_name = format!("{name}.from_nat");
        match self
            .narrowings
            .evaluate(&key, &member_name, written, site)?
        {
            Narrowed::Value(value) => Ok(value),
            Narrowed::Rejected(rejected_value) => {
                let failure = crate::blessed::LiteralElaborationError::TooLarge {
                    written: written.clone(),
                    notation,
                    name,
                    result: rejected_value,
                };
                Err(failure.advise(located(module, span, &failure.to_string())))
            }
        }
    }

    pub(super) fn constructor_fields(
        &self,
        constructor: Symbol,
        result: Type,
    ) -> Result<Vec<Type>, Defect> {
        let (declared_owner, fields) = self
            .constructors
            .get(&constructor)
            .ok_or_else(|| defect("a constructor has no declaration"))?;
        let TypeKind::Named(owner, arguments) = result.kind() else {
            return Err(defect("a constructor's result is not a named type"));
        };
        if owner != declared_owner {
            return Err(defect("a constructor's result has another owner"));
        }
        let data = &self.data[owner];
        if data.parameters.len() != arguments.len() {
            return Err(defect("a type has the wrong number of arguments"));
        }
        let variables: HashMap<_, _> = data
            .parameters
            .iter()
            .copied()
            .zip(arguments.iter().copied())
            .collect();
        fields
            .iter()
            .map(|field| surface_type(field, &variables, self.symbols))
            .collect()
    }
}
