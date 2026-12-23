use super::circular::Postponed;
use super::component_bounds::divide;
use super::failures::Failures;
use super::{
    Advised, Bound, BoundMember, BoundSite, Checker, ClauseSignature, ClauseType, CoverageRow,
    FUNCTION_USE_NOTE, Facts, Finish, HashMap, HashSet, InferredBound, InferredScheme, Marks,
    PassError, RequiredBound, RequiredMembers, Scheme, Symbol, Ty, TypeVariable, UnsignedMethod,
    Untyped, View, component_name_set, components, free_variables, n, parameter_counts,
};
use crate::ast::Arrow;
use crate::pass_errors::PassErrors;

type Methods = HashMap<Symbol, Vec<UnsignedMethod>>;
type Monotypes = HashMap<Symbol, Ty>;

pub(super) struct Definitions<'a> {
    by_name: HashMap<Symbol, &'a n::Function>,
    unsigned: HashSet<Symbol>,
    methods: Methods,
}

impl<'a> Checker<'a> {
    pub(super) fn infer(mut self) -> Result<(super::Environment, Facts), PassErrors> {
        let definitions = self.definitions();
        self.check_definitions(&definitions)?;
        let facts = self.resolve_types(&definitions.methods);
        Ok((self.env, facts))
    }

    pub(super) fn check_definitions(
        &mut self,
        definitions: &Definitions<'a>,
    ) -> Result<(), PassErrors> {
        let mut failures = Failures::new(&definitions.by_name, &definitions.methods, self.symbols);
        let postponed = self.infer_unsigned(definitions, &mut failures);
        self.check_requirements(definitions, postponed, &mut failures);
        self.check_signatures(&definitions.unsigned, &mut failures);
        if let Err(error) = self.settle_held() {
            failures.add(error, &[], &[]);
        }
        failures.finish()
    }

    pub(super) fn definitions(&self) -> Definitions<'a> {
        let definitions: HashMap<_, _> = self
            .program
            .functions
            .iter()
            .filter(|function| !function.clauses.is_empty())
            .map(|function| (function.name, function))
            .collect();
        let unsigned: HashSet<_> = definitions
            .keys()
            .filter(|name| !self.env.values.contains_key(name))
            .copied()
            .collect();
        let methods = self.unsigned_methods(self.program, &unsigned);
        Definitions {
            by_name: definitions,
            unsigned,
            methods,
        }
    }

    fn infer_unsigned(
        &mut self,
        definitions: &Definitions<'a>,
        failures: &mut Failures<'_>,
    ) -> Vec<Postponed> {
        let Definitions {
            by_name,
            unsigned,
            methods,
        } = definitions;
        let required = if methods.is_empty() {
            RequiredMembers::default()
        } else {
            RequiredMembers::new(&self.env.bounds, &self.env.methods)
        };

        let mut postponed = Vec::new();
        self.untyped = Untyped::new(methods);
        for component in components(by_name, unsigned, methods, &required, self.symbols) {
            let functions: Vec<_> = component.iter().map(|name| by_name[name]).collect();
            if self.survey.is_none() && functions.iter().any(|it| failures.uses_broken(it)) {
                failures.add_broken(&component);
                continue;
            }
            let start = self.work.pending_methods.len();
            let inferred = self.infer_component(&functions, methods);
            let requirements = self.untyped.take_requirements();
            if inferred.is_ok() && !failures.requires_broken(&self.work.pending_methods[start..]) {
                failures.add_typed(&component);
                postponed.extend(requirements.into_iter().map(|requirement| Postponed {
                    component: component.clone(),
                    requirement,
                }));
                continue;
            }
            if let Err(error) = inferred {
                failures.add(error, &functions, &self.work.pending_methods[start..]);
            }
            failures.add_broken(&component);
            self.discard_component(component);
        }
        self.untyped = Untyped::default();
        postponed
    }

    fn check_requirements(
        &mut self,
        definitions: &Definitions<'a>,
        postponed: Vec<Postponed>,
        failures: &mut Failures<'_>,
    ) {
        for Postponed {
            component,
            requirement,
        } in postponed
        {
            if failures.requires_broken(std::slice::from_ref(&requirement)) {
                continue;
            }
            let start = self.work.pending_methods.len();
            if let Err(error) = self.check_postponed(requirement) {
                let functions: Vec<_> = component
                    .iter()
                    .map(|name| definitions.by_name[name])
                    .collect();
                failures.add(error, &functions, &self.work.pending_methods[start..]);
                failures.add_broken(&component);
                self.discard_component(component);
            }
        }
    }

    fn check_signatures(&mut self, unsigned: &HashSet<Symbol>, failures: &mut Failures<'_>) {
        for function in &self.program.functions {
            if function.clauses.is_empty() || unsigned.contains(&function.name) {
                continue;
            }
            let site = self.env.defined[&function.name];
            let is_explained = failures.has_signature(site) || failures.uses_broken(function);
            if self.survey.is_none() && is_explained {
                continue;
            }
            let start = self.work.pending_methods.len();
            if let Err(error) = self.check_signed(function) {
                failures.add(error, &[function], &self.work.pending_methods[start..]);
                failures.add_signature(site);
                // A signed definition keeps its type even when its body fails.
                self.reset_work();
            }
        }
    }

    fn discard_component(&mut self, component: Vec<Symbol>) {
        self.env.forget(&component.into_iter().collect());
        self.reset_work();
    }

    fn reset_work(&mut self) {
        self.observe_types();
        self.work = super::InferenceWork::default();
        self.names.variables.clear();
    }

    /// Recursive calls share provisional types until all clauses have been checked.
    fn infer_component(
        &mut self,
        functions: &[&'a n::Function],
        methods: &Methods,
    ) -> Result<(), PassError> {
        self.begin_component();
        let marks = self.marks();
        let monotypes = self.provisional_types(functions, methods)?;
        self.check_bodies(functions, &monotypes)?;
        let types: Vec<Ty> = monotypes.values().copied().collect();
        let names = component_name_set(&monotypes);
        self.finish_pending(marks, Finish::Unsigned(&types, &names))?;
        self.work.causes.clear();
        self.close_parameters(functions, &monotypes)?;
        self.check_results(functions, &monotypes)?;
        let bounds = self.component_bounds(functions, marks)?;
        // What waits on a top-level value is decided by its uses, not by each
        // call.
        let mut fixed = self.fixed(&names);
        fixed.extend(self.held_variables(self.work.pending_methods.len()));
        self.generalize_component(functions, methods, &monotypes, bounds, &fixed);
        Ok(())
    }

    fn provisional_types(
        &mut self,
        functions: &[&n::Function],
        methods: &Methods,
    ) -> Result<Monotypes, PassError> {
        let mut monotypes = HashMap::default();
        for &function in functions {
            let name = &function.name;
            let clauses = &function.clauses;
            let arity = clauses.first().map_or(0, |clause| clause.patterns.len());
            parameter_counts::check(function, self.symbols)?;
            let ty = if let Some(signature) = self.env.partial.get(name).cloned() {
                let ty = self.signed_type(&signature, &mut HashMap::default());
                // Each `*` is the caller's, as in a signature without `_`.
                let (ty, rests) = self.env.infer.rigid_rests(ty);
                self.work.partial_rests.extend(rests);
                ty
            } else {
                let parameters = (0..arity).map(|_| self.env.infer.fresh()).collect();
                let arrow = Arrow::of_name(self.symbols.text(*name));
                if arity == 0 && arrow == Arrow::Pure {
                    self.work.held.insert(*name);
                }
                Ty::function(parameters, arrow, self.env.infer.fresh())
            };
            let scheme = Scheme {
                variables: Vec::new(),
                ty,
            };
            self.set_value(*name, scheme.clone());
            monotypes.insert(*name, ty);
            self.register_unsigned(methods, *name, scheme);
        }
        Ok(monotypes)
    }

    fn check_bodies(
        &mut self,
        functions: &[&'a n::Function],
        monotypes: &Monotypes,
    ) -> Result<(), PassError> {
        for &function in functions {
            let name = &function.name;
            let View::Function(_, result) = self.env.infer.resolve(monotypes[name]).view() else {
                unreachable!("a definition's type is a function")
            };
            self.work.signature = function.signature.as_ref();
            self.work.block = function.owner;
            let join_kind = self.return_kind();
            let join = self.join(function.module, function.clauses[0].span, join_kind, result);
            for clause in &function.clauses {
                self.check_clause(function.module, clause, &monotypes[name], Some(join))?;
            }
            self.close_join(join)?;
            self.work.signature = None;
            self.work.block = None;
        }
        Ok(())
    }

    fn close_parameters(
        &mut self,
        functions: &[&n::Function],
        monotypes: &Monotypes,
    ) -> Result<(), PassError> {
        for &function in functions {
            let name = &function.name;
            let View::Function(parameters, _) = self.env.infer.resolve(monotypes[name]).view()
            else {
                continue;
            };
            let clauses = &function.clauses;
            for (column, parameter) in parameters.iter().enumerate() {
                let rows = clauses
                    .iter()
                    .map(|clause| {
                        CoverageRow::for_guard(
                            clause.patterns[column].clone(),
                            clause.guard.as_ref(),
                        )
                    })
                    .collect();
                let (module, clause) = (function.module, &clauses[0]);
                self.close_rows(parameter, rows)
                    .map_err(|message| PassError::at(module, clause.span, message))?;
            }
        }
        Ok(())
    }

    fn check_results(
        &self,
        functions: &[&n::Function],
        monotypes: &Monotypes,
    ) -> Result<(), PassError> {
        for &function in functions {
            let name = &function.name;
            if let View::Function(_, result) = self.env.infer.resolve(monotypes[name]).view()
                && matches!(result.view(), View::Function(..))
            {
                let (module, clause) = (function.module, &function.clauses[0]);
                let name = self.symbols.spelling(*name);
                let message = format!("`{name}` cannot return a function");
                return Err(
                    PassError::at(module, clause.body.result.span, message).note(FUNCTION_USE_NOTE)
                );
            }
        }
        Ok(())
    }

    fn component_bounds(
        &mut self,
        functions: &[&n::Function],
        marks: Marks,
    ) -> Result<HashMap<Symbol, Vec<Bound>>, PassError> {
        // Resolve bound types so instantiation freshens all their
        // variables.
        let mut bounds = self.inferred_bounds(marks)?;
        for RequiredBound { bound, .. } in &mut bounds {
            bound.owner = self.env.infer.resolve(bound.owner);
            bound.ty = self.env.infer.resolve(bound.ty);
        }
        let uses = std::mem::take(&mut self.work.component_uses);
        let bounds = divide(functions, &uses, &bounds);
        for &function in functions {
            let name = &function.name;
            for clause in &function.clauses {
                if let Some(site) = self
                    .work
                    .clause_types
                    .iter_mut()
                    .rev()
                    .find(|typed| typed.site == clause.site)
                {
                    site.bounds.clone_from(&bounds[name]);
                }
            }
        }
        Ok(bounds)
    }

    fn generalize_component(
        &mut self,
        functions: &[&n::Function],
        methods: &Methods,
        monotypes: &Monotypes,
        mut bounds: HashMap<Symbol, Vec<Bound>>,
        fixed: &HashSet<u32>,
    ) {
        let rests: HashMap<u32, Ty> = std::mem::take(&mut self.work.partial_rests)
            .into_iter()
            .map(|rest| (rest, self.env.infer.fresh()))
            .collect();
        for function in functions {
            let name = function.name;
            let ty = self.env.infer.resolve(monotypes[&name]);
            let ty = super::unify::replaced(ty, &|leaf| match leaf.view() {
                View::Rigid(rest) => rests.get(&rest).copied(),
                _ => None,
            });
            if self.work.held.contains(&name)
                && let View::Function(_, result) = ty.view()
            {
                // Resolved now, so later uses do not show through.
                self.work
                    .values
                    .insert(name, self.env.infer.resolve(result));
            }
            let mut scheme = self.generalize(&ty, fixed);
            let bounds = bounds.remove(&name).unwrap_or_default();
            // Quantify variables that occur only in bounds too.
            let mentioned = bounds
                .iter()
                .flat_map(|bound| free_variables(self.env.infer.resolve(bound.ty)));
            for variable in mentioned {
                if !fixed.contains(&variable) && !scheme.variables.contains(&variable) {
                    scheme.variables.push(variable);
                }
            }
            self.env.bounds.insert(name, bounds);
            self.register_unsigned(methods, name, scheme.clone());
            self.set_value(name, scheme);
        }
    }

    fn check_signed(&mut self, function: &'a n::Function) -> Result<(), PassError> {
        self.begin_component();
        let name = &function.name;
        let scheme = self.env.values[name].clone();
        let module = function.module;
        parameter_counts::check(function, self.symbols)?;
        let super::unify::Instantiation {
            ty: opened,
            replacements: rigid,
        } = self.env.infer.skolemize(&scheme);
        // The body answers the closed rows it writes, and specialization
        // gives each value it returns in the rows its caller chose.
        let ty = closed_result(opened);
        let opened = (ty != opened).then_some(opened);
        // Check each clause with the signature's rigid variables and written
        // bounds.
        self.work.current = self
            .env
            .bounds
            .get(name)
            .map(|bounds| {
                bounds
                    .iter()
                    .map(|bound| bound.substituted(&rigid))
                    .collect()
            })
            .unwrap_or_default();
        self.names.variables = self
            .env
            .variable_names
            .get(name)
            .map(|names| {
                names
                    .iter()
                    .filter_map(|(spelled, variable)| rigid.get(variable).map(|ty| (*spelled, *ty)))
                    .collect()
            })
            .unwrap_or_default();
        self.observe_signature();
        self.work.signature = function.signature.as_ref();
        self.work.block = function.owner;
        for clause in &function.clauses {
            let marks = self.marks();
            self.work.opened = opened;
            self.check_clause(module, clause, &ty, None)?;
            self.finish_pending(marks, Finish::Signed)?;
            self.work.causes.clear();
        }
        self.work.signature = None;
        self.work.block = None;
        self.work.current.clear();
        self.names.variables.clear();
        Ok(())
    }

    fn resolve_types(&mut self, methods: &HashMap<Symbol, Vec<UnsignedMethod>>) -> Facts {
        self.work.checked.values = self
            .program
            .functions
            .iter()
            .filter_map(|function| {
                let scheme = self.env.values.get(&function.name)?;
                Some((function.name, self.public_scheme(function.name, scheme)))
            })
            .collect();
        self.work.checked.expressions = self
            .work
            .expression_types
            .iter()
            .map(|typed| (typed.site, self.env.infer.resolve(typed.ty)))
            .collect();
        self.work.checked.clauses = self
            .work
            .clause_types
            .iter()
            .map(|ClauseType { site, ty, bounds }| {
                let View::Function(parameters, result) = self.env.infer.resolve(ty).view() else {
                    unreachable!("a checked clause has a function type")
                };
                (
                    *site,
                    ClauseSignature {
                        signature: crate::typed::Signature {
                            parameters: parameters.to_vec(),
                            result,
                        },
                        bounds: bounds
                            .iter()
                            .map(|bound| self.public_bound(bound))
                            .collect(),
                    },
                )
            })
            .collect();
        self.work.checked.bound_sites = self
            .work
            .bound_sites
            .iter()
            .map(|BoundSite { site, binding }| {
                (
                    *site,
                    BoundMember {
                        owner: self.env.infer.resolve(binding.owner),
                        member: binding.member,
                    },
                )
            })
            .collect();
        self.work.checked.unsigned_members = methods
            .iter()
            .flat_map(|(spelling, methods)| {
                methods
                    .iter()
                    .map(|method| ((method.owner, *spelling), method.name))
            })
            .collect();
        std::mem::take(&mut self.work.checked)
    }

    pub(super) fn public_bound(&self, bound: &Bound) -> InferredBound {
        InferredBound {
            owner: self.env.infer.resolve(bound.owner),
            member: bound.member,
            ty: self.env.infer.resolve(bound.ty),
            reach: bound.reach,
            numeral: bound.numeral,
        }
    }

    pub(super) fn public_scheme(&self, name: Symbol, scheme: &Scheme) -> InferredScheme {
        InferredScheme {
            bounds: self
                .env
                .bounds
                .get(&name)
                .map(|bounds| {
                    bounds
                        .iter()
                        .map(|bound| self.public_bound(bound))
                        .collect()
                })
                .unwrap_or_default(),
            variables: scheme
                .variables
                .iter()
                .copied()
                .map(|index| TypeVariable {
                    index,
                    rigid: false,
                })
                .collect(),
            ty: self.env.infer.resolve(scheme.ty),
        }
    }
}

/// `ty` with each row its result gives a caller closed, as written.
fn closed_result(ty: Ty) -> Ty {
    fn close(ty: Ty) -> Ty {
        if !ty.has_variables() {
            return ty;
        }
        let all = |types: &[Ty]| -> Vec<Ty> { types.iter().map(|ty| close(*ty)).collect() };
        match ty.view() {
            View::Var(_) | View::Rigid(_) | View::Function(..) => ty,
            View::Named(name, arguments) => Ty::named(name, all(arguments)),
            View::Variants(tags, tail) => Ty::variants(
                tags.iter()
                    .map(|(name, fields)| (*name, all(fields)))
                    .collect(),
                tail.filter(|tail| !matches!(tail.view(), View::Rigid(_))),
            ),
            View::Record(fields, tail) => Ty::record(
                fields
                    .iter()
                    .map(|(name, ty)| (*name, close(*ty)))
                    .collect(),
                tail,
            ),
            View::Tuple(members) => Ty::tuple(all(members)),
        }
    }
    match ty.view() {
        View::Function(parameters, result) => {
            Ty::function(parameters.to_vec(), ty.arrow(), close(result))
        }
        _ => close(ty),
    }
}
