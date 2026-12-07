use super::circular::Postponed;
use super::component_bounds::divide;
use super::failures::Failures;
use super::{
    Advised, Bound, BoundMember, BoundSite, Checker, ClauseSignature, ClauseType, CoverageRow,
    FUNCTION_USE_NOTE, Facts, Finish, HashMap, HashSet, InferredBound, InferredScheme, PassError,
    Reach, RequiredBound, RequiredMembers, Scheme, Symbol, Ty, TypeVariable, UnsignedMethod,
    Untyped, View, component_name_set, components, failure, free_variables, n, parameter_counts,
};
use crate::ast::Arrow;
use crate::pass_errors::PassErrors;

impl<'a> Checker<'a> {
    pub(super) fn check(&mut self, program: &'a n::Program) -> Result<Facts, PassErrors> {
        let definitions: HashMap<_, _> = program
            .functions
            .iter()
            .filter(|function| !function.clauses.is_empty())
            .map(|function| (function.name, function))
            .collect();
        let unsigned: HashSet<_> = definitions
            .keys()
            .filter(|name| !self.values.contains_key(name))
            .copied()
            .collect();
        let methods = self.unsigned_methods(program, &unsigned);
        let required = if methods.is_empty() {
            RequiredMembers::default()
        } else {
            RequiredMembers::new(&self.bounds, &self.methods)
        };

        let mut failures = Failures::new(&definitions, &methods, self.symbols);
        let mut postponed = Vec::new();
        self.untyped = Untyped::new(&methods);
        for component in components(&definitions, &unsigned, &methods, &required, self.symbols) {
            let functions: Vec<_> = component.iter().map(|name| definitions[name]).collect();
            if functions.iter().any(|it| failures.uses_broken(it)) {
                failures.add_broken(&component);
                continue;
            }
            let start = self.pending_methods.len();
            let inferred = self.infer_component(&component, &definitions, &methods);
            let requirements = self.untyped.take_requirements();
            if inferred.is_ok() && !failures.requires_broken(&self.pending_methods[start..]) {
                failures.add_typed(&component);
                postponed.extend(requirements.into_iter().map(|requirement| Postponed {
                    component: component.clone(),
                    requirement,
                }));
                continue;
            }
            if let Err(error) = inferred {
                failures.add(error, &functions, &self.pending_methods[start..]);
            }
            failures.add_broken(&component);
            self.discard(program, &component.into_iter().collect());
        }
        self.untyped = Untyped::default();
        for Postponed {
            component,
            requirement,
        } in postponed
        {
            if failures.requires_broken(std::slice::from_ref(&requirement)) {
                continue;
            }
            let start = self.pending_methods.len();
            if let Err(error) = self.check_postponed(requirement) {
                let functions: Vec<_> = component.iter().map(|name| definitions[name]).collect();
                failures.add(error, &functions, &self.pending_methods[start..]);
                failures.add_broken(&component);
                self.discard(program, &component.into_iter().collect());
            }
        }
        for function in &program.functions {
            if function.clauses.is_empty() || unsigned.contains(&function.name) {
                continue;
            }
            let site = self.defined[&function.name];
            if failures.has_signature(site) || failures.uses_broken(function) {
                continue;
            }
            let start = self.pending_methods.len();
            if let Err(error) = self.check_signed(function) {
                failures.add(error, &[function], &self.pending_methods[start..]);
                failures.add_signature(site);
                self.discard(program, &HashSet::default());
            }
        }
        failures.finish()?;
        Ok(self.facts(program, &methods))
    }

    fn infer_component(
        &mut self,
        component: &[Symbol],
        definitions: &HashMap<Symbol, &'a n::Function>,
        methods: &HashMap<Symbol, Vec<UnsignedMethod>>,
    ) -> Result<(), PassError> {
        let marks = self.marks();
        let mut monotypes = HashMap::default();
        for name in component {
            let function = definitions[name];
            let clauses = &function.clauses;
            let arity = clauses.first().map_or(0, |clause| clause.patterns.len());
            parameter_counts::check(function, self.symbols)?;
            let ty = if let Some(signature) = self.partial.get(name).cloned() {
                self.signed_type(&signature, &mut HashMap::default())
            } else {
                let parameters = (0..arity).map(|_| self.infer.fresh()).collect();
                let arrow = Arrow::of_name(self.symbols.text(*name));
                Ty::function(parameters, arrow, self.infer.fresh())
            };
            self.set_value(
                *name,
                Scheme {
                    variables: Vec::new(),
                    ty,
                },
            );
            monotypes.insert(*name, ty);
            self.register_unsigned(
                methods,
                *name,
                Scheme {
                    variables: Vec::new(),
                    ty,
                },
            );
        }
        for name in component {
            let function = definitions[name];
            let View::Function(_, result) = self.infer.resolve(monotypes[name]).view() else {
                unreachable!("a definition's type is a function")
            };
            self.signature = function.signature.as_ref();
            let join_kind = self.return_kind();
            let join = self.join(function.module, function.clauses[0].span, join_kind, result);
            for clause in &function.clauses {
                self.check_clause(function.module, clause, &monotypes[name], Some(join))?;
            }
            self.close_join(join)?;
            self.signature = None;
        }
        let types: Vec<Ty> = monotypes.values().copied().collect();
        let names = component_name_set(&monotypes);
        self.finish_pending(marks, Finish::Unsigned(&types, &names))?;
        self.causes.clear();
        for name in component {
            let View::Function(parameters, _) = self.infer.resolve(monotypes[name]).view() else {
                continue;
            };
            let function = definitions[name];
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
                    .map_err(|message| failure(module, clause.span, message))?;
            }
        }
        for name in component {
            if let View::Function(_, result) = self.infer.resolve(monotypes[name]).view()
                && matches!(result.view(), View::Function(..))
            {
                let (module, clause) = (definitions[name].module, &definitions[name].clauses[0]);
                let name = self.symbols.spelling(*name);
                let message = format!("`{name}` cannot return a function");
                return Err(
                    failure(module, clause.body.result.span, message).note(FUNCTION_USE_NOTE)
                );
            }
        }
        // Resolve bound types so instantiation freshens all their
        // variables.
        let mut bounds = self.inferred_bounds(marks)?;
        for RequiredBound { bound, .. } in &mut bounds {
            bound.owner = self.infer.resolve(bound.owner);
            bound.ty = self.infer.resolve(bound.ty);
        }
        let functions: Vec<_> = component.iter().map(|name| definitions[name]).collect();
        let uses = std::mem::take(&mut self.component_uses);
        let mut bounds = divide(&functions, &uses, &bounds);
        for name in component {
            for clause in &definitions[name].clauses {
                if let Some(site) = self
                    .clause_types
                    .iter_mut()
                    .rev()
                    .find(|typed| typed.site == clause.site)
                {
                    site.bounds.clone_from(&bounds[name]);
                }
            }
        }
        let fixed = self.fixed(&names);
        for &name in component {
            let ty = self.infer.resolve(monotypes[&name]);
            let mut scheme = self.generalize(&ty, &fixed);
            let bounds = bounds.remove(&name).unwrap_or_default();
            // Quantify variables that occur only in bounds too.
            let mentioned = bounds
                .iter()
                .flat_map(|bound| free_variables(self.infer.resolve(bound.ty)));
            for variable in mentioned {
                if !fixed.contains(&variable) && !scheme.variables.contains(&variable) {
                    scheme.variables.push(variable);
                }
            }
            self.bounds.insert(name, bounds);
            self.register_unsigned(methods, name, scheme.clone());
            self.set_value(name, scheme);
        }
        Ok(())
    }

    fn check_signed(&mut self, function: &'a n::Function) -> Result<(), PassError> {
        let name = &function.name;
        let scheme = self.values[name].clone();
        let module = function.module;
        parameter_counts::check(function, self.symbols)?;
        for clause in &function.clauses {
            let marks = self.marks();
            let super::unify::Instantiation {
                ty,
                replacements: rigid,
            } = self.infer.skolemize(&scheme);
            // Check the body with the signature's rigid variables and
            // written bounds.
            self.current = self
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
                .variable_names
                .get(name)
                .map(|names| {
                    names
                        .iter()
                        .filter_map(|(spelled, variable)| {
                            rigid.get(variable).map(|ty| (*spelled, *ty))
                        })
                        .collect()
                })
                .unwrap_or_default();
            self.signature = function.signature.as_ref();
            let checked = self.check_clause(module, clause, &ty, None);
            self.signature = None;
            checked?;
            self.finish_pending(marks, Finish::Signed)?;
            self.current.clear();
            self.names.variables.clear();
            self.causes.clear();
        }
        Ok(())
    }

    fn facts(
        &mut self,
        program: &n::Program,
        methods: &HashMap<Symbol, Vec<UnsignedMethod>>,
    ) -> Facts {
        self.checked.values = program
            .functions
            .iter()
            .filter_map(|function| {
                let scheme = self.values.get(&function.name)?;
                Some((function.name, self.public_scheme(function.name, scheme)))
            })
            .collect();
        self.checked.expressions = self
            .expression_types
            .iter()
            .map(|typed| (typed.site, self.infer.resolve(typed.ty)))
            .collect();
        self.checked.widenings = self
            .widenings
            .iter()
            .map(|typed| (typed.site, self.infer.resolve(typed.ty)))
            .collect();
        self.checked.clauses = self
            .clause_types
            .iter()
            .map(|ClauseType { site, ty, bounds }| {
                let View::Function(parameters, result) = self.infer.resolve(ty).view() else {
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
        self.checked.bound_sites = self
            .bound_sites
            .iter()
            .map(|BoundSite { site, binding }| {
                (
                    *site,
                    BoundMember {
                        owner: self.infer.resolve(binding.owner),
                        member: binding.member,
                    },
                )
            })
            .collect();
        self.checked.unsigned_members = methods
            .iter()
            .flat_map(|(spelling, methods)| {
                methods
                    .iter()
                    .map(|method| ((method.owner, *spelling), method.name))
            })
            .collect();
        std::mem::take(&mut self.checked)
    }

    pub(super) fn public_bound(&self, bound: &Bound) -> InferredBound {
        InferredBound {
            owner: self.infer.resolve(bound.owner),
            member: bound.member,
            ty: self.infer.resolve(bound.ty),
            associated: bound.reach == Reach::Type,
            bare: bound.reach == Reach::Bare,
            numeral: bound.numeral,
        }
    }

    pub(super) fn public_scheme(&self, name: Symbol, scheme: &Scheme) -> InferredScheme {
        InferredScheme {
            bounds: self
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
            ty: self.infer.resolve(scheme.ty),
        }
    }
}
