//! Collect declared types, signatures, and methods before checking clauses.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::Ty;
use super::View;
use super::render::TypeNames;
use super::unify::{Scheme, Variance, free_variables};
use super::{
    Bound, Checker, Environment, Facts, FieldImpl, MethodImpl, MethodSource, Reach, UnsignedMethod,
    failure, first_order, has_hole, passable,
};
use crate::blessed::PreludeIds;
use crate::declarations as n;
use crate::diagnostic::{Advised, PassError};
use crate::hir as h;
use crate::pass_errors::PassErrors;
use crate::{ModuleId, Symbol, Symbols};

impl<'a> Checker<'a> {
    /// Fails if any declaration does, since every definition may depend on it.
    pub(super) fn new(
        environment: Environment,
        input: super::InferenceProgram<'a>,
        symbols: &'a Symbols,
        prelude: &'a PreludeIds,
        sites: &'a h::Sites,
    ) -> Result<Self, PassErrors> {
        let program = input.program;
        let mut checker = Self::after(environment, input, symbols, prelude, sites);
        let mut errors = PassErrors::default();
        for data in program.data.values() {
            errors.collect(checker.add_data(data.module, data));
        }
        for function in &program.functions {
            errors.collect(checker.declare(function));
        }
        errors.finish()?;
        checker.validate_literal_protocols(program)?;
        Ok(checker)
    }

    fn after(
        environment: Environment,
        super::InferenceProgram { program, earlier }: super::InferenceProgram<'a>,
        symbols: &'a Symbols,
        prelude: &'a PreludeIds,
        sites: &'a h::Sites,
    ) -> Self {
        let Environment {
            infer,
            values,
            open,
            constructors,
            methods,
            fields,
            bounds,
            variable_names,
            partial,
            defined,
        } = environment;
        Self {
            symbols,
            prelude,
            infer,
            values,
            open,
            constructors,
            methods,
            fields,
            data: &program.data,
            earlier,
            visible_methods: &program.visible_methods,
            visible_constructors: &program.visible_constructors,
            sites,
            pending_methods: Vec::new(),
            resolving_requirement: None,
            pending_numerals: Vec::new(),
            pending_tags: Vec::new(),
            pending_bare: Vec::new(),
            pending_closings: Vec::new(),
            joins: Vec::new(),
            pending_join_inputs: Vec::new(),
            return_joins: Vec::new(),
            signature: None,
            causes: HashMap::default(),
            defined,
            clause_marks: None,
            prefix_helps: HashMap::default(),
            bounds,
            variable_names,
            partial,
            current: Vec::new(),
            names: TypeNames::new(symbols),
            bound_sites: Vec::new(),
            expression_types: Vec::new(),
            function_inputs: Vec::new(),
            component_uses: Vec::new(),
            clause_types: Vec::new(),
            widenings: Vec::new(),
            checked: Facts::default(),
        }
    }

    /// Drop definitions that have no final type, with the pending work and the
    /// partial results of checking them.
    pub(super) fn discard(&mut self, program: &'a n::Program, definitions: &HashSet<Symbol>) {
        let mut environment = self.take_environment();
        environment.forget(definitions);
        let input = super::InferenceProgram {
            program,
            earlier: self.earlier,
        };
        *self = Self::after(environment, input, self.symbols, self.prelude, self.sites);
    }

    pub(super) fn take_environment(&mut self) -> Environment {
        Environment {
            infer: std::mem::take(&mut self.infer),
            values: std::mem::take(&mut self.values),
            open: std::mem::take(&mut self.open),
            constructors: std::mem::take(&mut self.constructors),
            methods: std::mem::take(&mut self.methods),
            fields: std::mem::take(&mut self.fields),
            bounds: std::mem::take(&mut self.bounds),
            variable_names: std::mem::take(&mut self.variable_names),
            partial: std::mem::take(&mut self.partial),
            defined: std::mem::take(&mut self.defined),
        }
    }

    fn declare(&mut self, function: &n::Function) -> Result<(), PassError> {
        if let Some(signature) = &function.signature {
            self.add_signature(function.module, signature, function.owner)?;
        }
        let introduced = function.signature.as_ref().map(|signature| signature.span);
        if let Some(span) =
            introduced.or_else(|| function.clauses.first().map(|clause| clause.span))
        {
            let module = function.module;
            self.defined
                .insert(function.name, super::ModuleSite { module, span });
        }
        Ok(())
    }

    fn add_data(&mut self, module: ModuleId, data: &n::Data) -> Result<(), PassError> {
        let written = data
            .constructors
            .iter()
            .map(|constructor| (constructor.name, constructor.fields.as_slice()))
            .chain(
                data.wrapper
                    .iter()
                    .map(|wrapper| (wrapper.constructor, std::slice::from_ref(&wrapper.field))),
            );
        for (constructor, fields) in written {
            if !fields.iter().all(first_order) {
                let message = format!(
                    "constructor `{}` contains a function",
                    self.symbols.spelling(constructor)
                );
                return Err(failure(module, data.span, message)
                    .note("data may not store functions; a function is passed into a call"));
            }
        }
        // A declared type must fix its fields and tags. Wrapped records are
        // checked separately.
        let open_row = data
            .constructors
            .iter()
            .flat_map(|constructor| &constructor.fields)
            .find(|field| has_open_row(field))
            .or_else(|| {
                data.wrapper
                    .as_ref()
                    .map(|wrapper| &wrapper.field)
                    .filter(|field| rest_inside(field))
            });
        if open_row.is_some() {
            return Err(failure(
                module,
                data.span,
                "a declared type cannot contain a row with `*`",
            )
            .help("write the row with `*` in the signatures that take it"));
        }
        let mut variables = HashMap::default();
        for parameter in &data.parameters {
            let fresh = self.infer.fresh();
            variables.insert(*parameter, fresh);
        }
        let arguments: Vec<_> = data
            .parameters
            .iter()
            .map(|parameter| variables[parameter])
            .collect();
        let result = Ty::named(data.name, arguments);
        for constructor in &data.constructors {
            let fields: Vec<_> = constructor
                .fields
                .iter()
                .map(|field| self.surface_type(field, &mut variables))
                .collect();
            let ty = if fields.is_empty() {
                result
            } else {
                Ty::function(fields, result)
            };
            self.constructors.insert(
                constructor.name,
                Scheme {
                    variables: free_variables(ty),
                    ty,
                },
            );
        }
        if let Some(wrapper) = &data.wrapper {
            let field = self.surface_type(&wrapper.field, &mut variables);
            if matches!(field.view(), View::Record(_, Some(_))) {
                return Err(
                    failure(module, data.span, "a declared type's record is closed")
                        .help("write a record with `*` where it is taken, in a signature"),
                );
            }
            if let View::Record(fields, _) = field.view() {
                for (name, field_ty) in fields {
                    let ty = Ty::function(vec![result], *field_ty);
                    self.fields.entry(*name).or_default().push(FieldImpl {
                        owner: data.name,
                        scheme: Scheme {
                            variables: free_variables(ty),
                            ty,
                        },
                    });
                }
            }
            let ty = Ty::function(vec![field], result);
            self.constructors.insert(
                wrapper.constructor,
                Scheme {
                    variables: free_variables(ty),
                    ty,
                },
            );
        }
        Ok(())
    }

    fn add_signature(
        &mut self,
        module: ModuleId,
        signature: &h::SignatureDecl,
        owner: Option<Symbol>,
    ) -> Result<(), PassError> {
        // Functions can only appear in parameter positions.
        if !first_order(&signature.result) || !signature.parameters.iter().all(passable) {
            let message = format!(
                "`{}` uses a function type outside its parameters",
                self.symbols.text(signature.spelling)
            );
            return Err(failure(module, signature.span, message)
                .note("only call arguments can pass function values"));
        }
        if signature
            .parameters
            .iter()
            .chain([&signature.result])
            .any(has_hole)
        {
            if !signature.constraints.is_empty() {
                let note = format!(
                    "`{}` contains `_`, so its clauses determine the inferred type",
                    self.symbols.text(signature.spelling)
                );
                let message = "a signature that writes `_` takes no `where` bounds";
                return Err(failure(module, signature.span, message).note(note));
            }
            self.partial.insert(signature.name, signature.clone());
            return Ok(());
        }
        let mut variables = HashMap::default();
        let ty = self.signed_type(signature, &mut variables);
        let ty = self.open_result_rows(ty, Variance::Covariant);
        let bounds = self.written_bounds(module, signature, &mut variables)?;
        let mut quantified = free_variables(ty);
        for bound in &bounds {
            for variable in free_variables(bound.ty) {
                if !quantified.contains(&variable) {
                    quantified.push(variable);
                }
            }
        }
        let scheme = Scheme {
            variables: quantified,
            ty,
        };
        self.set_value(signature.name, scheme.clone());
        self.bounds.insert(signature.name, bounds);
        self.variable_names.insert(
            signature.name,
            variables
                .iter()
                .filter_map(|(name, ty)| match ty.view() {
                    View::Var(variable) => Some((*name, variable)),
                    _ => None,
                })
                .collect(),
        );
        if let Some(owner) = owner {
            self.methods
                .entry(signature.spelling)
                .or_default()
                .push(MethodImpl {
                    owner,
                    target: signature.name,
                    scheme,
                    source: MethodSource::Definition,
                });
        }
        Ok(())
    }

    pub(super) fn signed_type(
        &mut self,
        signature: &h::SignatureDecl,
        variables: &mut HashMap<Symbol, Ty>,
    ) -> Ty {
        let parameters = signature
            .parameters
            .iter()
            .map(|ty| self.surface_type(ty, variables))
            .collect();
        let result = self.surface_type(&signature.result, variables);
        Ty::function(parameters, result)
    }

    pub(super) fn unsigned_methods(
        &self,
        program: &n::Program,
        unsigned: &HashSet<Symbol>,
    ) -> HashMap<Symbol, Vec<UnsignedMethod>> {
        let mut methods: HashMap<Symbol, Vec<UnsignedMethod>> = HashMap::default();
        for function in &program.functions {
            let Some(owner) = function.owner else {
                continue;
            };
            if !unsigned.contains(&function.name) {
                continue;
            }
            let canonical = self.symbols.text(function.name);
            let Some(spelling) = canonical
                .rsplit_once('.')
                .and_then(|(_, spelled)| self.symbols.find(spelled))
            else {
                continue;
            };
            methods.entry(spelling).or_default().push(UnsignedMethod {
                name: function.name,
                owner,
            });
        }
        methods
    }

    /// Register the provisional method type during inference and its final
    /// scheme afterward.
    pub(super) fn register_unsigned(
        &mut self,
        methods: &HashMap<Symbol, Vec<UnsignedMethod>>,
        name: Symbol,
        scheme: Scheme,
    ) {
        let Some((&spelling, method)) = methods.iter().find_map(|(spelling, methods)| {
            methods
                .iter()
                .find(|method| method.name == name)
                .map(|method| (spelling, method))
        }) else {
            return;
        };
        let implementations = self.methods.entry(spelling).or_default();
        implementations.retain(|implementation| implementation.target != name);
        implementations.push(MethodImpl {
            owner: method.owner,
            target: name,
            scheme,
            source: MethodSource::Definition,
        });
    }

    /// Quantify variables mentioned only in bounds. An implementation
    /// determines them during specialization.
    fn written_bounds(
        &mut self,
        module: ModuleId,
        signature: &h::SignatureDecl,
        variables: &mut HashMap<Symbol, Ty>,
    ) -> Result<Vec<Bound>, PassError> {
        let mut bounds: Vec<Option<Bound>> = vec![None; signature.constraints.len()];
        loop {
            let mut progress = false;
            for (constraint, bound) in signature.constraints.iter().zip(&mut bounds) {
                let (variable, member, ty, through) = match constraint {
                    h::Constraint::Member {
                        variable,
                        member,
                        ty,
                        through,
                    } => (*variable, *member, ty, *through),
                    h::Constraint::Alias { .. } => {
                        unreachable!("resolution expands every constraint alias")
                    }
                };
                if bound.is_some() {
                    continue;
                }
                let Some(owner) = variables.get(&variable).copied() else {
                    continue;
                };
                let ty = self.surface_type(ty, variables);
                // A member whose first parameter has the owner type is
                // available through a value receiver.
                let reach = if matches!(ty.view(), View::Function(parameters, _)
                    if parameters.first().is_some_and(|first| *first == owner))
                {
                    Reach::Called
                } else {
                    Reach::Type
                };
                *bound = Some(Bound {
                    owner,
                    member,
                    ty,
                    reach,
                    through,
                    numeral: None,
                    origin: None,
                });
                progress = true;
            }
            if !progress {
                break;
            }
        }
        if let Some(h::Constraint::Member { variable, .. }) = signature
            .constraints
            .iter()
            .zip(&bounds)
            .find_map(|(constraint, bound)| bound.is_none().then_some(constraint))
        {
            return Err(failure(
                module,
                signature.span,
                format!(
                    "`where` bounds `{}`, which neither the signature nor another bound determines",
                    self.symbols.text(*variable)
                ),
            ));
        }
        Ok(bounds.into_iter().flatten().collect())
    }

    /// Open nonempty result rows so callers can combine them with their own
    /// tags. A signature's rigid tail still restricts its body to the written
    /// tags. Parameter rows describe what the function handles and stay closed.
    fn open_result_rows(&mut self, ty: Ty, variance: Variance) -> Ty {
        let all = |this: &mut Self, types: &[Ty], variance| -> Vec<Ty> {
            types
                .iter()
                .map(|ty| this.open_result_rows(*ty, variance))
                .collect()
        };
        match ty.view() {
            View::Var(_) | View::Rigid(_) => ty,
            View::Named(name, arguments) => Ty::named(name, all(self, arguments, variance)),
            View::Function(parameters, result) => {
                let parameters = all(self, parameters, variance.reversed());
                Ty::function(parameters, self.open_result_rows(result, variance))
            }
            View::Variants(tags, tail) => {
                let tags: Vec<_> = tags
                    .iter()
                    .map(|(name, fields)| (*name, all(self, fields, variance)))
                    .collect();
                let tail = match tail {
                    None if variance == Variance::Covariant && !tags.is_empty() => {
                        Some(self.infer.fresh())
                    }
                    other => other,
                };
                Ty::variants(tags, tail)
            }
            View::Record(fields, tail) => Ty::record(
                fields
                    .iter()
                    .map(|(name, ty)| (*name, self.open_result_rows(*ty, variance)))
                    .collect(),
                tail,
            ),
            View::Tuple(members) => Ty::tuple(all(self, members, variance)),
        }
    }

    fn surface_type(&mut self, ty: &h::Type, variables: &mut HashMap<Symbol, Ty>) -> Ty {
        match ty {
            h::Type::Named(name, arguments) => Ty::named(
                *name,
                arguments
                    .iter()
                    .map(|ty| self.surface_type(ty, variables))
                    .collect(),
            ),
            h::Type::Variable(name) => {
                *variables.entry(*name).or_insert_with(|| self.infer.fresh())
            }
            // Infer and generalize the hole after checking the clauses.
            h::Type::Hole => self.infer.fresh(),
            h::Type::Function(parameters, result) => Ty::function(
                parameters
                    .iter()
                    .map(|ty| self.surface_type(ty, variables))
                    .collect(),
                self.surface_type(result, variables),
            ),
            // Quantify an explicit open tail independently.
            h::Type::Variants(constructors, open) => Ty::variants(
                constructors
                    .iter()
                    .map(|constructor| {
                        (
                            constructor.name,
                            constructor
                                .fields
                                .iter()
                                .map(|ty| self.surface_type(ty, variables))
                                .collect(),
                        )
                    })
                    .collect(),
                open.then(|| self.infer.fresh()),
            ),
            h::Type::Record(fields, open) => Ty::record(
                fields
                    .iter()
                    .map(|(name, ty)| (*name, self.surface_type(ty, variables)))
                    .collect(),
                open.then(|| self.infer.fresh()),
            ),
            h::Type::Tuple(members) => Ty::tuple(
                members
                    .iter()
                    .map(|ty| self.surface_type(ty, variables))
                    .collect(),
            ),
        }
    }

    fn validate_literal_protocols(&self, program: &n::Program) -> Result<(), PassError> {
        let Some(module) = program.functions.first().map(|function| function.module) else {
            return Ok(());
        };
        let nat = Ty::named(self.prelude.nat, Vec::new());
        let int = Ty::named(self.prelude.int, Vec::new());
        // An integer numeral takes the success type of `from_nat`; a negative
        // numeral also requires `neg`.
        let narrows = |ty: Ty| match ty.view() {
            View::Function([parameter_ty], return_ty) => {
                *parameter_ty == nat
                    && matches!(return_ty.view(), View::Named(result, [ok, _])
                        if result == self.prelude.result && *ok == int)
            }
            _ => false,
        };
        let negates = |ty: Ty| ty == Ty::function(vec![int], int);
        let defined = |function: Symbol| self.values.get(&function).map(|scheme| scheme.ty);
        let missing = if !defined(self.prelude.int_from_nat).is_some_and(narrows) {
            "Int.from_nat : Nat -> Result(Int, e)"
        } else if !defined(self.prelude.int_neg).is_some_and(negates) {
            "Int.neg : Int -> Int"
        } else {
            return Ok(());
        };
        Err(failure(
            module,
            crate::ast::Span::default(),
            format!("the prelude must define `{missing}` for integer literals"),
        ))
    }
}

fn has_open_row(ty: &h::Type) -> bool {
    matches!(ty, h::Type::Variants(_, true) | h::Type::Record(_, true)) || rest_inside(ty)
}

fn rest_inside(ty: &h::Type) -> bool {
    ty.children().into_iter().any(has_open_row)
}
