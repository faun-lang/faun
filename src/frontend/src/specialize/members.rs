use super::{
    Defect, Equations, Expr, ExprKind, FunctionKey, HashMap, InferredBound, Instance, LocateDefect,
    ModuleId, ModuleSite, PassError, SchemeInstance, Signature, Specializer, Symbol, Ty, Type,
    TypeKind, TypeVariable, View, defect, ordinary_variables, substitute_type, t,
};
use crate::check::Reach;

pub(super) enum Undischarged<'b> {
    Undetermined(&'b InferredBound),
    Defect(Defect),
}

impl From<Defect> for Undischarged<'_> {
    fn from(defect: Defect) -> Self {
        Self::Defect(defect)
    }
}

impl Specializer<'_> {
    /// Returns the type of a site in this specialization.
    ///
    /// If nothing determines a type variable, it becomes `Nat`. An example is
    /// the element type of `[]` in `[].len()`. No value of that type is ever
    /// built, so the choice can't be observed. If nothing determines the rest
    /// of a row, it has no more tags.
    pub(super) fn site_type(
        &self,
        template: &Ty,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Type, Defect> {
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

    /// Returns the type of the field `name`, if `owner` is a record that has it
    /// or wraps such a record.
    pub(super) fn field_type(&self, owner: Type, name: Symbol) -> Result<Option<Type>, Defect> {
        let record = match owner.kind() {
            TypeKind::Record(_) => Some(owner),
            _ => owner.wrapped(&self.data, self.symbols)?,
        };
        let Some(TypeKind::Record(fields)) = record.map(Type::kind) else {
            return Ok(None);
        };
        let field = fields.iter().find(|(field, _)| *field == name);
        Ok(field.map(|(_, ty)| *ty))
    }

    /// Returns the method that `target` calls in this specialization.
    pub(super) fn target_name(
        &self,
        target: &t::Target,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Symbol, Defect> {
        match target {
            t::Target::Direct(name) => Ok(*name),
            t::Target::Bound { owner, member, .. } => {
                let owner = self.site_type(owner, substitution)?;
                self.implementation(owner, *member)
            }
        }
    }

    /// Requests the method `name` and returns a call of it whose result is
    /// `ty`. The first of `arguments` is the receiver.
    pub(super) fn method_call(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        ty: Type,
        name: Symbol,
        arguments: Vec<Expr>,
    ) -> Result<ExprKind, PassError> {
        let site = ModuleSite::new(module, span);
        let key = if let Some((receiver, rest)) = arguments.split_first() {
            let types: Vec<_> = rest.iter().map(|arg| arg.ty).collect();
            self.method_key(name, receiver.ty, &types, ty)
                .or_defect_at(site)?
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
        self.request_at(key.clone(), site)?;
        Ok(ExprKind::DirectCall(key, arguments))
    }

    /// Returns the method that implements `member` for `owner`.
    pub(super) fn implementation(&self, owner: Type, member: Symbol) -> Result<Symbol, Defect> {
        if self.is_structural(member, std::slice::from_ref(&owner)) {
            return Ok(member);
        }
        let TypeKind::Named(name, _) = owner.kind() else {
            return Err(defect("a type without methods meets a bound"));
        };
        self.members
            .get(&(*name, member))
            .copied()
            .ok_or_else(|| defect("a type lacks a member its bound requires"))
    }

    /// Finds the types that a definition's bounds determine.
    ///
    /// Once an owner's type is known, the method that implements the member
    /// gives the types of its other parameters and its result. For some type
    /// variables, this is the only thing that does. If nothing determines a
    /// variable, it has a default only if a numeral requires it.
    pub(super) fn discharge<'b>(
        &self,
        bounds: &'b [InferredBound],
        substitution: &mut HashMap<TypeVariable, Type>,
    ) -> Result<(), Undischarged<'b>> {
        if bounds.is_empty() {
            return Ok(());
        }
        let mut equations = Self::equations(substitution);
        let mut open: Vec<&InferredBound> = bounds.iter().collect();
        while !open.is_empty() {
            let before = open.len();
            let mut waiting = Vec::new();
            for bound in open {
                let owner = equations.own(bound.owner);
                match self.concrete(equations.resolve(owner)) {
                    Some(concrete) => self.meet(bound, concrete, &mut equations)?,
                    None => waiting.push(bound),
                }
            }
            if waiting.len() == before {
                equations =
                    self.solve_numerals(bounds, waiting[0], Self::equations(substitution))?;
                break;
            }
            open = waiting;
        }
        for (variable, ty) in equations.solutions() {
            if let Some(ty) = self.concrete(ty) {
                substitution.entry(variable).or_insert(ty);
            }
        }
        let undetermined = bounds
            .iter()
            .find(|bound| substitute_type(&bound.ty, substitution, self.symbols).is_err());
        undetermined.map_or(Ok(()), |bound| Err(Undischarged::Undetermined(bound)))
    }

    fn equations(substitution: &HashMap<TypeVariable, Type>) -> Equations {
        let mut equations = Equations::default();
        for (variable, ty) in substitution {
            let variable = equations.own(variable.to_type());
            equations.equate(variable, ty.to_checked());
        }
        equations
    }

    pub(super) fn concrete(&self, ty: Ty) -> Option<Type> {
        substitute_type(&ty, &HashMap::default(), self.symbols).ok()
    }

    /// Equates the type that a bound requires with the type of the member of
    /// `owner` that implements it.
    fn meet(
        &self,
        bound: &InferredBound,
        owner: Type,
        equations: &mut Equations,
    ) -> Result<(), Defect> {
        let required = equations.own(bound.ty);
        let target = self.implementation(owner, bound.member)?;
        if self.is_structural(target, std::slice::from_ref(&owner)) {
            if let View::Function(_, result) = required.view() {
                let structural = self.structural_type(target, owner.to_checked(), result);
                equations.equate(required, structural);
            }
            return Ok(());
        }
        let scheme = self
            .definitions
            .get(&target)
            .map(|function| &function.scheme)
            .ok_or_else(|| defect("a bound's implementation has no scheme"))?;
        let implementation = equations.instantiate(&mut SchemeInstance::default(), scheme.ty);
        let own = equations.own(bound.owner);
        let required = InferredBound {
            owner: own,
            ty: required,
            ..bound.clone()
        };
        equate_implementation(&required, implementation, equations);
        Ok(())
    }
}

pub(super) fn equate_implementation(
    required: &InferredBound,
    implementation: Ty,
    equations: &mut Equations,
) -> bool {
    let View::Function(parameters, result) = implementation.view() else {
        return true;
    };
    // The receiver of a method has the owner's type. A member reached through
    // its type has no receiver, so only its result can determine the owner, if
    // the result has the owner's type.
    if required.reach == Reach::Type {
        equations.equate(result, required.owner);
    } else if let Some(receiver) = parameters.first() {
        equations.equate(*receiver, required.owner);
    }
    equations.equate(required.ty, implementation)
}
