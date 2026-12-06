use super::{
    Advised, Bound, BoundMember, BoundSite, Checker, ClauseSignature, ClauseType, CoverageRow,
    Facts, Finish, HashMap, HashSet, InferredBound, InferredScheme, JoinKind, PassError, Reach,
    Scheme, Symbol, Ty, TypeVariable, View, component_name_set, components, counted, failure,
    free_variables, n,
};

impl Checker<'_> {
    pub(super) fn check(&mut self, program: &n::Program) -> Result<Facts, PassError> {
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

        for component in components(&definitions, &unsigned, &methods, self.symbols) {
            let marks = self.marks();
            let mut monotypes = HashMap::default();
            for name in &component {
                let function = definitions[name];
                let clauses = &function.clauses;
                let arity = clauses.first().map_or(0, |clause| clause.patterns.len());
                if clauses.iter().any(|clause| clause.patterns.len() != arity) {
                    let (module, clause) = (function.module, &clauses[0]);
                    return Err(failure(
                        module,
                        clause.span,
                        "clauses of one function have different arities",
                    ));
                }
                let ty = if let Some(signature) = self.partial.get(name).cloned() {
                    if signature.parameters.len() != arity {
                        return Err(failure(
                            function.module,
                            clauses[0].span,
                            format!(
                                "clause takes {} but its signature takes {}",
                                counted(arity, "pattern"),
                                counted(signature.parameters.len(), "parameter")
                            ),
                        ));
                    }
                    self.signed_type(&signature, &mut HashMap::default())
                } else {
                    let parameters = (0..arity).map(|_| self.infer.fresh()).collect();
                    Ty::function(parameters, self.infer.fresh())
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
                    &methods,
                    *name,
                    Scheme {
                        variables: Vec::new(),
                        ty,
                    },
                );
            }
            // A definition's clauses answer one join, its result.
            for name in &component {
                let function = definitions[name];
                let View::Function(_, result) = self.infer.resolve(monotypes[name]).view() else {
                    unreachable!("a definition's type is a function")
                };
                let join_kind = JoinKind::Returns(None);
                let join = self.join(function.module, function.clauses[0].span, join_kind, result);
                for clause in &function.clauses {
                    self.check_clause(function.module, clause, &monotypes[name], Some(join))?;
                }
                self.close_join(join)?;
            }
            let types: Vec<Ty> = monotypes.values().copied().collect();
            let names = component_name_set(&monotypes);
            self.finish_pending(marks, Finish::Unsigned(&types, &names))?;
            for name in &component {
                let View::Function(parameters, _) = self.infer.resolve(monotypes[name]).view()
                else {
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
            for name in &component {
                if let View::Function(_, result) = self.infer.resolve(monotypes[name]).view()
                    && matches!(result.view(), View::Function(..))
                {
                    let (module, clause) =
                        (definitions[name].module, &definitions[name].clauses[0]);
                    let message = format!("`{}` returns a function", self.symbols.spelling(*name));
                    return Err(failure(module, clause.span, message).note(
                        "a function value can be passed as an argument but cannot be returned",
                    ));
                }
            }
            // Resolved, so that instantiating a scheme renames every
            // variable a bound mentions, not only the ones not yet linked.
            let bounds: Vec<Bound> = self
                .inferred_bounds(marks)?
                .into_iter()
                .map(|bound| Bound {
                    owner: self.infer.resolve(bound.owner),
                    ty: self.infer.resolve(bound.ty),
                    ..bound
                })
                .collect();
            // This component's clauses were checked last, so they are
            // found at the end, however many came before.
            for name in &component {
                for clause in &definitions[name].clauses {
                    if let Some(site) = self
                        .clause_types
                        .iter_mut()
                        .rev()
                        .find(|typed| typed.site == clause.site)
                    {
                        site.bounds.clone_from(&bounds);
                    }
                }
            }
            let fixed = self.fixed(&names);
            for name in component {
                let ty = self.infer.resolve(monotypes[&name]);
                let mut scheme = self.generalize(&ty, &fixed);
                // A variable only a bound mentions is quantified too.
                let mentioned = bounds
                    .iter()
                    .flat_map(|bound| free_variables(self.infer.resolve(bound.ty)));
                for variable in mentioned {
                    if !fixed.contains(&variable) && !scheme.variables.contains(&variable) {
                        scheme.variables.push(variable);
                    }
                }
                self.bounds.insert(name, bounds.clone());
                self.register_unsigned(&methods, name, scheme.clone());
                self.set_value(name, scheme);
            }
        }

        for (name, function) in &definitions {
            let Some(scheme) = self.values.get(name).cloned() else {
                continue;
            };
            if unsigned.contains(name) {
                continue;
            }
            let module = function.module;
            for clause in &function.clauses {
                let marks = self.marks();
                let super::unify::Instantiation {
                    ty,
                    replacements: rigid,
                } = self.infer.skolemize(&scheme);
                // The body meets its bounds as written, at its own rigid
                // variables, and names them by the signature's names.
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
                self.current_names = self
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
                self.written_result = function
                    .signature
                    .as_ref()
                    .and_then(|signature| signature.result_span);
                let checked = self.check_clause(module, clause, &ty, None);
                self.written_result = None;
                checked?;
                self.finish_pending(marks, Finish::Signed)?;
                self.current.clear();
                self.current_names.clear();
            }
        }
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
        Ok(std::mem::take(&mut self.checked))
    }

    pub(super) fn public_bound(&self, bound: &Bound) -> InferredBound {
        InferredBound {
            owner: self.infer.resolve(bound.owner),
            member: bound.member,
            ty: self.infer.resolve(bound.ty),
            associated: bound.reach == Reach::Type,
            bare: bound.reach == Reach::Bare,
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
