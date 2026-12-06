use super::{
    BoundSubstitutions, Expr, ExprKind, FunctionKey, HashMap, InferredBound, Instance, ModuleId,
    ModuleSite, PassError, Signature, Specializer, Symbol, Ty, Type, TypeKind, TypeVariable, View,
    error, match_type, meet, ordinary_variables, substitute_type, surface_type, t,
};

impl Specializer<'_> {
    /// A site's type at this specialization. A type variable nothing pinned
    /// -- the element of `[]` in `[].len()` -- is `Nat`, as in Ori: no value
    /// of it is ever built, so which type it is cannot be seen. A row's
    /// rest nothing pinned holds no tags instead.
    pub(super) fn site_type(
        &self,
        template: &Ty,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Type, PassError> {
        let mut free = Vec::new();
        ordinary_variables(template, &mut free);
        free.retain(|variable| !substitution.contains_key(variable));
        if free.is_empty() {
            return substitute_type(template, substitution, self.symbols);
        }
        let mut defaulted = substitution.clone();
        for variable in free {
            defaulted.insert(variable, Type::named(self.prelude.nat, Vec::new()));
        }
        substitute_type(template, &defaulted, self.symbols)
    }

    /// The type of `owner`'s field `name`, where it is a record having it
    /// or a declared type whose record does.
    pub(super) fn field_type(&self, owner: Type, name: Symbol) -> Result<Option<Type>, PassError> {
        let fields = match owner.kind() {
            TypeKind::Record(fields) => fields.clone(),
            TypeKind::Named(owner, arguments) => {
                let Some(wrapper) = self.data.get(owner).and_then(|data| data.wrapper.as_ref())
                else {
                    return Ok(None);
                };
                let data = &self.data[owner];
                let variables: HashMap<_, _> = data
                    .parameters
                    .iter()
                    .copied()
                    .zip(arguments.iter().copied())
                    .collect();
                let TypeKind::Record(fields) =
                    surface_type(&wrapper.field, &variables, self.symbols)?.kind()
                else {
                    return Ok(None);
                };
                fields.clone()
            }
            _ => return Ok(None),
        };
        let field = fields
            .into_iter()
            .find(|(field, _)| *field == name)
            .map(|(_, ty)| ty);
        Ok(field)
    }

    /// The method `target` calls, as specialized here.
    pub(super) fn target_name(
        &self,
        target: &t::Target,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Symbol, PassError> {
        match target {
            t::Target::Direct(name) => Ok(*name),
            t::Target::Bound { owner, member, .. } => {
                let owner = self.site_type(owner, substitution)?;
                self.implementation(owner, *member)
            }
        }
    }

    /// A call of method `name` on `arguments`, the receiver first, answering
    /// `ty`.
    pub(super) fn method_call(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        ty: Type,
        name: Symbol,
        arguments: Vec<Expr>,
    ) -> Result<ExprKind, PassError> {
        let key = if let Some((receiver, rest)) = arguments.split_first() {
            let types: Vec<_> = rest.iter().map(|arg| arg.ty).collect();
            self.method_key(name, receiver.ty, &types, ty)?
        } else {
            FunctionKey {
                name,
                signature: Signature {
                    parameters: Vec::new(),
                    result: ty,
                },
                instance: Instance::Written,
            }
        };
        self.request_at(key.clone(), ModuleSite { module, span })?;
        Ok(ExprKind::DirectCall(key, arguments))
    }

    /// Which method of `owner` is its `member`.
    pub(super) fn implementation(&self, owner: Type, member: Symbol) -> Result<Symbol, PassError> {
        if self.is_structural(member, std::slice::from_ref(&owner)) {
            return Ok(member);
        }
        let TypeKind::Named(name, _) = owner.kind() else {
            return Err(error(
                "a `where` bound is met only by a declared type's methods",
            ));
        };
        self.members
            .get(&(*name, member))
            .copied()
            .ok_or_else(|| error("this type lacks a member required by a `where` bound"))
    }

    /// Fix what a definition's bounds determine: once an owner is known, its
    /// member's implementation says the types of the member's other
    /// positions, which may be all that says what a variable is. The bound's
    /// shape and the implementation's signature are met from both sides, so
    /// a position either one knows fixes the other's. Runs until nothing
    /// more is determined; a bound still open then names a variable nothing
    /// determines, which is rejected rather than guessed.
    pub(super) fn discharge(
        &self,
        bounds: &[InferredBound],
        substitution: &mut HashMap<TypeVariable, Type>,
    ) -> Result<(), String> {
        let mut open: Vec<&InferredBound> = bounds.iter().collect();
        loop {
            let before = substitution.len();
            let mut waiting = Vec::new();
            for bound in open {
                let Ok(owner) = substitute_type(&bound.owner, substitution, self.symbols) else {
                    waiting.push(bound);
                    continue;
                };
                // A field read: what the owner's field is, the bound answers.
                let field = if bound.bare {
                    self.field_type(owner, bound.member)
                        .map_err(|failure| failure.message)?
                } else {
                    None
                };
                if let Some(field) = field {
                    let View::Function(_, result) = bound.ty.view() else {
                        return Err("a field bound reads a value".to_owned());
                    };
                    match_type(&result, field, substitution).map_err(|failure| failure.message)?;
                    continue;
                }
                let target = self
                    .implementation(owner, bound.member)
                    .map_err(|failure| failure.message)?;
                // A record's or a tuple's own member takes two of it: the
                // owner says all there is.
                if self.is_structural(target, std::slice::from_ref(&owner)) {
                    continue;
                }
                let scheme = self
                    .definitions
                    .get(&target)
                    .map(|function| &function.scheme)
                    .ok_or("a bound's implementation has no scheme")?;
                let View::Function(parameters, result) = scheme.ty.view() else {
                    continue;
                };
                let result = &result;
                // The implementation at this owner: fixed by its receiver,
                // or for a member of the type, by what it answers where
                // that is the type itself. A member answering the type
                // inside something else, as `from_nat` answers a `Result`
                // of it, is fixed by meeting the bound, which names the
                // owner where the member does.
                let mut fixed = HashMap::default();
                if bound.associated {
                    if match_type(result, owner, &mut fixed).is_err() {
                        fixed.clear();
                    }
                } else if parameters
                    .first()
                    .is_some_and(|receiver| match_type(receiver, owner, &mut fixed).is_err())
                {
                    continue;
                }
                while meet(
                    &bound.ty,
                    &scheme.ty,
                    BoundSubstitutions {
                        known: substitution,
                        fixed: &mut fixed,
                    },
                    self.symbols,
                ) {}
                if substitute_type(&bound.ty, substitution, self.symbols).is_err() {
                    waiting.push(bound);
                }
            }
            if waiting.is_empty() {
                return Ok(());
            }
            if substitution.len() == before {
                return Err(format!(
                    "nothing determines the types a `where` bound's member `{}` takes here",
                    self.symbols.text(waiting[0].member)
                ));
            }
            open = waiting;
        }
    }
}
