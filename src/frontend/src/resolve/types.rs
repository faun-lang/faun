use super::suggestions::unknown_type;
use super::{
    ModuleId, ModuleScope, ModuleSyntax, NameError, NameKind, OwnerKind, ParameterOwner, PassError,
    PassErrors, Repeated, ResolutionIds, Scope, Symbol, Symbols, TypeBinding, declared_parameters,
    error, h, method_name, reject_repeated_field, resolve_clause, s, similar, twice,
};
use crate::ast::Arrow;
use crate::modules::TypeKind;

pub(super) fn resolve_data(
    module: ModuleId,
    data: &s::DataDecl,
    syntax: ModuleSyntax<'_>,
    names: ModuleScope<'_>,
    mut ids: ResolutionIds<'_>,
) -> Result<h::DataDecl, PassErrors> {
    let ModuleSyntax { source, tree } = syntax;
    let local = ids
        .symbols
        .find(data.name.text(source))
        .expect("declaration collection interns type names");
    let binding = names.scope.names.types.get(&local).ok_or_else(|| {
        error(
            module,
            data.name.0,
            NameError::Unknown {
                kind: NameKind::Type,
                name: data.name.text(source).to_owned(),
                similar: None,
            },
        )
    })?;
    let written: Vec<s::TypeId> = match data.representation {
        s::DataRepresentation::Sum(constructors) => tree[constructors]
            .iter()
            .flat_map(|constructor| tree[constructor.fields].iter().copied())
            .collect(),
        s::DataRepresentation::Wrapper(field) => vec![field],
    };
    let owner = ParameterOwner {
        kind: OwnerKind::Type,
        name: data.name,
    };
    let parameters = declared_parameters(
        module,
        owner,
        &tree[data.params],
        &written,
        syntax,
        ids.symbols,
    )?;
    let mut errors = PassErrors::default();
    let representation =
        resolve_representation(module, data, binding, syntax, names.scope, ids.symbols);
    let representation = errors.collect(representation);
    let mut methods = Vec::with_capacity(data.methods.len());
    for method in &tree[data.methods] {
        let method = resolve_method(module, method, binding, syntax, names, ids.reborrow());
        methods.extend(errors.collect(method).unwrap_or_default());
    }
    let Some(Representation {
        constructors,
        wrapper,
    }) = representation.filter(|_| errors.is_empty())
    else {
        return Err(errors);
    };
    let exported = &names.modules[module.index()].public;
    let wrapper = wrapper.map(|Wrapped { constructor, field }| {
        let public = exported
            .constructors
            .values()
            .flatten()
            .any(|&found| found == constructor);
        h::WrapperDecl {
            constructor,
            field,
            fields: if public {
                h::Fields::Public
            } else {
                h::Fields::Private
            },
        }
    });
    Ok(h::DataDecl {
        span: data.span,
        name: binding.canonical,
        parameters,
        constructors,
        wrapper,
        methods,
    })
}

struct Representation {
    constructors: Vec<h::ConstructorDecl>,
    wrapper: Option<Wrapped>,
}

struct Wrapped {
    constructor: Symbol,
    field: h::Type,
}

fn resolve_representation(
    module: ModuleId,
    data: &s::DataDecl,
    binding: &TypeBinding,
    syntax: ModuleSyntax<'_>,
    scope: &Scope,
    symbols: &mut Symbols,
) -> Result<Representation, PassError> {
    let ModuleSyntax { source, tree } = syntax;
    match data.representation {
        s::DataRepresentation::Sum(constructors) => {
            let constructors = tree[constructors]
                .iter()
                .map(|constructor| {
                    let spelling = symbols.intern(constructor.name.text(source));
                    let name = binding.constructors[&spelling];
                    let fields = tree[constructor.fields]
                        .iter()
                        .map(|&field| written_type(module, field, syntax, scope, symbols))
                        .collect::<Result<_, _>>()?;
                    Ok(h::ConstructorDecl { name, fields })
                })
                .collect::<Result<Vec<h::ConstructorDecl>, PassError>>()?;
            // `T : X` is short for `T : [T(X)]`, so both declare a wrapper. The
            // fields of a record in a wrapper can be read directly.
            let own = binding
                .constructors
                .get(&symbols.intern(data.name.text(source)));
            if let [only] = constructors.as_slice()
                && Some(&only.name) == own
                && let [field] = only.fields.as_slice()
            {
                return Ok(Representation {
                    constructors: Vec::new(),
                    wrapper: Some(Wrapped {
                        constructor: only.name,
                        field: field.clone(),
                    }),
                });
            }
            Ok(Representation {
                constructors,
                wrapper: None,
            })
        }
        s::DataRepresentation::Wrapper(field) => {
            let name = symbols.intern(data.name.text(source));
            let wrapper = Wrapped {
                constructor: binding.constructors[&name],
                field: written_type(module, field, syntax, scope, symbols)?,
            };
            Ok(Representation {
                constructors: Vec::new(),
                wrapper: Some(wrapper),
            })
        }
    }
}

fn resolve_method(
    module: ModuleId,
    method: &s::MethodItem,
    binding: &TypeBinding,
    syntax: ModuleSyntax<'_>,
    names: ModuleScope<'_>,
    ids: ResolutionIds<'_>,
) -> Result<Vec<h::MethodItem>, PassErrors> {
    let source = syntax.source;
    match method {
        s::MethodItem::Signature(signature) => {
            let name = method_name(module, signature.name, source, binding, ids.symbols)?;
            let signature =
                resolve_signature(module, signature, name, syntax, names.scope, ids.symbols)?;
            Ok(vec![h::MethodItem::Signature(signature)])
        }
        s::MethodItem::Clause(clause) => {
            let name = method_name(module, clause.name, source, binding, ids.symbols)?;
            let clauses = resolve_clause(module, clause, name, syntax, names, Some(binding), ids)?;
            Ok(clauses.into_iter().map(h::MethodItem::Clause).collect())
        }
        // Resolve examples after the type together with module examples.
        s::MethodItem::Expect(_) => Ok(Vec::new()),
        s::MethodItem::Error(_) => unreachable!("a module that did not parse is not loaded"),
    }
}

pub(super) fn resolve_signature(
    module: ModuleId,
    signature: &s::SignatureDecl,
    name: Symbol,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Scope,
    symbols: &mut Symbols,
) -> Result<h::SignatureDecl, PassError> {
    let parameters = &tree[signature.ty.parameters];
    let is_alias = |name: &str| {
        symbols
            .find(name)
            .and_then(|spelling| scope.names.types.get(&spelling))
            .is_some_and(TypeBinding::is_alias)
    };
    let constraints =
        tree[signature.constraints]
            .iter()
            .filter_map(|constraint| match constraint {
                s::Constraint::Member { ty, .. } => Some(ty),
                s::Constraint::Alias { .. } => None,
            });
    let rest = parameters
        .iter()
        .find_map(|&ty| handed_out_rest(tree, source, &is_alias, ty, Flow::In))
        .or_else(|| handed_out_rest(tree, source, &is_alias, signature.ty.result, Flow::Out))
        .or_else(|| {
            // The caller supplies the member that a bound requires, as it
            // supplies a callback.
            constraints.into_iter().find_map(|required| {
                tree[required.parameters]
                    .iter()
                    .find_map(|&ty| handed_out_rest(tree, source, &is_alias, ty, Flow::Out))
                    .or_else(|| handed_out_rest(tree, source, &is_alias, required.result, Flow::In))
            })
        });
    if let Some(span) = rest {
        return Err(error(
            module,
            span,
            NameError::HandedOutRest { alias: None },
        ));
    }
    let resolved: Vec<h::Type> = parameters
        .iter()
        .map(|&ty| resolve_type(module, ty, ModuleSyntax { source, tree }, scope, symbols))
        .collect::<Result<_, _>>()?;
    let mut marks = h::Marks::default();
    let mut bounds = Vec::new();
    for constraint in &tree[signature.constraints] {
        let syntax = ModuleSyntax { source, tree };
        if !mark(
            module, constraint, &resolved, &mut marks, syntax, scope, symbols,
        )? {
            bounds.push(constraint);
        }
    }
    Ok(h::SignatureDecl {
        span: signature.span,
        name,
        spelling: symbols.intern(signature.name.text(source)),
        parameters: resolved,
        marks,
        arrow: signature.ty.arrow(),
        result: resolve_type(
            module,
            signature.ty.result,
            ModuleSyntax { source, tree },
            scope,
            symbols,
        )?,
        source: h::SignatureSource::Written {
            parameters: parameters.iter().map(|&ty| tree[ty].span()).collect(),
            arrow: signature.ty.arrow.map(|written| written.span),
            result: tree[signature.ty.result].span(),
            constraints: bounds.iter().map(|bound| bound.span()).collect(),
        },
        constraints: bounds
            .iter()
            .map(|constraint| {
                resolve_constraint(
                    module,
                    constraint,
                    ModuleSyntax { source, tree },
                    scope,
                    symbols,
                )
            })
            .collect::<Result<_, PassError>>()?,
    })
}

/// Reads what a target says of a routine: `Consumes(T)`, `Waits`, `Waits(Request)` or
/// `Blocks`. Returns false for a bound, which includes an alias in scope of such a name.
fn mark(
    module: ModuleId,
    constraint: &s::Constraint,
    parameters: &[h::Type],
    marks: &mut h::Marks,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Scope,
    symbols: &mut Symbols,
) -> Result<bool, PassError> {
    let s::Constraint::Alias {
        name, arguments, ..
    } = constraint
    else {
        return Ok(false);
    };
    let spelling = symbols.intern(name.text(source));
    if scope.names.types.contains_key(&spelling) {
        return Ok(false);
    }
    match (name.text(source), &tree[*arguments]) {
        ("Blocks", []) => marks.blocks = true,
        ("Waits", []) => marks.waits = h::Waits::Yes,
        ("Waits", [request]) => {
            let s::Type::Named { name, .. } = &tree[*request] else {
                return Ok(false);
            };
            marks.waits = h::Waits::As(symbols.intern(name.text(source)));
        }
        ("Consumes", [consumed]) => {
            let syntax = ModuleSyntax { source, tree };
            let consumed = resolve_type(module, *consumed, syntax, scope, symbols)?;
            for (at, parameter) in parameters.iter().enumerate().take(32) {
                if *parameter == consumed {
                    marks.consumes |= 1 << at;
                }
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

pub(super) fn resolve_constraint(
    module: ModuleId,
    constraint: &s::Constraint,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Scope,
    symbols: &mut Symbols,
) -> Result<h::Constraint, PassError> {
    if let s::Constraint::Member { member, ty, .. } = constraint
        && let Some(written) = ty.arrow
        && written.arrow != Arrow::of_name(member.text(source))
    {
        return Err(
            faun_diagnostics::effects::wrong_arrow(member.text(source)).at(module, written.span)
        );
    }
    Ok(match constraint {
        s::Constraint::Member {
            variable,
            member,
            ty: required,
            ..
        } => h::Constraint::Member {
            variable: symbols.intern(variable.text(source)),
            member: symbols.intern(member.text(source)),
            ty: h::Type::Function(
                tree[required.parameters]
                    .iter()
                    .map(|&ty| {
                        written_type(module, ty, ModuleSyntax { source, tree }, scope, symbols)
                    })
                    .collect::<Result<_, _>>()?,
                required.arrow(),
                Box::new(written_type(
                    module,
                    required.result,
                    ModuleSyntax { source, tree },
                    scope,
                    symbols,
                )?),
            ),
            through: None,
        },
        s::Constraint::Alias {
            name, arguments, ..
        } => {
            let spelling = symbols.intern(name.text(source));
            let binding = scope.use_type(*name, spelling).ok_or_else(|| {
                error(
                    module,
                    name.0,
                    NameError::Unknown {
                        kind: NameKind::ConstraintAlias,
                        name: name.text(source).to_owned(),
                        similar: similar(name.text(source), scope.names.types.keys(), symbols),
                    },
                )
            })?;
            let written = || name.text(source).to_owned();
            if binding.kind != TypeKind::Constraints {
                let problem = NameError::NotConstraintAlias { name: written() };
                return Err(error(module, name.0, problem));
            }
            if binding.parameters.len() != arguments.len() {
                let problem = NameError::ConstraintAliasArguments {
                    alias: written(),
                    expected: binding.parameters.len(),
                    given: arguments.len(),
                };
                return Err(error(module, constraint.span(), problem));
            }
            h::Constraint::Alias {
                name: binding.canonical,
                arguments: tree[*arguments]
                    .iter()
                    .map(|&ty| {
                        written_type(module, ty, ModuleSyntax { source, tree }, scope, symbols)
                    })
                    .collect::<Result<_, _>>()?,
            }
        }
    })
}

/// Resolves a type that can't contain `_`. Only the signature of a function can
/// leave a type for its clauses to infer.
pub(super) fn written_type(
    module: ModuleId,
    ty: s::TypeId,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Scope,
    symbols: &mut Symbols,
) -> Result<h::Type, PassError> {
    if let Some(span) = hole(tree, ty) {
        return Err(error(module, span, NameError::MisplacedHole));
    }
    resolve_type(module, ty, ModuleSyntax { source, tree }, scope, symbols)
}

/// The direction in which a value passes between a definition and its caller.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Flow {
    /// The caller gives the value to the definition.
    In,
    /// The definition gives the value out.
    Out,
}

impl Flow {
    /// The parameters of a function pass in the opposite direction to the
    /// function itself.
    pub(super) const fn reversed(self) -> Self {
        match self {
            Self::In => Self::Out,
            Self::Out => Self::In,
        }
    }
}

/// Finds a row with `*` in a type that the definition gives out, in its result
/// or in an argument to a callback.
///
/// The arguments of an alias are skipped, because the alias may pass them in
/// the other direction. They are checked after expansion.
fn handed_out_rest(
    tree: &s::Tree,
    source: &str,
    is_alias: &impl Fn(&str) -> bool,
    ty: s::TypeId,
    flow: Flow,
) -> Option<crate::ast::Span> {
    let each = |types: s::Run<s::TypeId>, flow| {
        tree[types]
            .iter()
            .find_map(|&ty| handed_out_rest(tree, source, is_alias, ty, flow))
    };
    match tree[ty] {
        s::Type::Hole { .. } => None,
        s::Type::Named { name, .. } if is_alias(name.text(source)) => None,
        s::Type::Named { arguments, .. } => each(arguments, flow),
        s::Type::Tuple { members, .. } => each(members, flow),
        s::Type::Function {
            parameters, result, ..
        } => each(parameters, flow.reversed())
            .or_else(|| handed_out_rest(tree, source, is_alias, result, flow)),
        s::Type::Variants {
            span, open: true, ..
        }
        | s::Type::Record {
            span, open: true, ..
        } if flow == Flow::Out => Some(span),
        s::Type::Variants { constructors, .. } => tree[constructors]
            .iter()
            .find_map(|constructor| each(constructor.fields, flow)),
        s::Type::Record { fields, .. } => tree[fields]
            .iter()
            .find_map(|field| handed_out_rest(tree, source, is_alias, field.ty, flow)),
    }
}

fn hole(tree: &s::Tree, ty: s::TypeId) -> Option<crate::ast::Span> {
    let each = |types: s::Run<s::TypeId>| tree[types].iter().find_map(|&ty| hole(tree, ty));
    match tree[ty] {
        s::Type::Hole { span } => Some(span),
        s::Type::Named { arguments, .. } => each(arguments),
        s::Type::Tuple { members, .. } => each(members),
        s::Type::Function {
            parameters, result, ..
        } => each(parameters).or_else(|| hole(tree, result)),
        s::Type::Variants { constructors, .. } => tree[constructors]
            .iter()
            .find_map(|constructor| each(constructor.fields)),
        s::Type::Record { fields, .. } => {
            tree[fields].iter().find_map(|field| hole(tree, field.ty))
        }
    }
}

fn resolve_type(
    module: ModuleId,
    ty: s::TypeId,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Scope,
    symbols: &mut Symbols,
) -> Result<h::Type, PassError> {
    match tree[ty] {
        s::Type::Named {
            span,
            name,
            arguments,
        } => {
            let spelling = symbols.intern(name.text(source));
            let arguments: Vec<h::Type> = tree[arguments]
                .iter()
                .map(|&argument| {
                    resolve_type(
                        module,
                        argument,
                        ModuleSyntax { source, tree },
                        scope,
                        symbols,
                    )
                })
                .collect::<Result<_, _>>()?;
            if name
                .text(source)
                .starts_with(|character: char| character.is_ascii_lowercase())
            {
                if arguments.is_empty() {
                    Ok(h::Type::Variable(spelling))
                } else {
                    Err(error(
                        module,
                        span,
                        NameError::VariableWithArguments {
                            variable: name.text(source).to_owned(),
                        },
                    ))
                }
            } else {
                let binding = scope.use_type(name, spelling).ok_or_else(|| {
                    unknown_type(module, name, arguments.len(), source, scope, symbols)
                })?;
                let parameters = || {
                    let parameters = binding.parameters.iter();
                    parameters
                        .map(|&parameter| symbols.text(parameter).to_owned())
                        .collect()
                };
                if binding.kind == TypeKind::Constraints {
                    let problem = NameError::ConstraintAliasAsType {
                        alias: name.text(source).to_owned(),
                        parameters: parameters(),
                    };
                    return Err(error(module, span, problem));
                }
                if arguments.len() != binding.parameters.len() {
                    return Err(error(
                        module,
                        span,
                        NameError::TypeArguments {
                            owner: binding.kind.into(),
                            name: name.text(source).to_owned(),
                            parameters: parameters(),
                            given: arguments.len(),
                        },
                    ));
                }
                Ok(h::Type::Named(binding.canonical, arguments))
            }
        }
        s::Type::Function {
            parameters,
            arrow,
            result,
            ..
        } => Ok(h::Type::Function(
            tree[parameters]
                .iter()
                .map(|&parameter| {
                    resolve_type(
                        module,
                        parameter,
                        ModuleSyntax { source, tree },
                        scope,
                        symbols,
                    )
                })
                .collect::<Result<_, _>>()?,
            arrow,
            Box::new(resolve_type(
                module,
                result,
                ModuleSyntax { source, tree },
                scope,
                symbols,
            )?),
        )),
        s::Type::Variants {
            constructors, open, ..
        } => {
            let tags = tree[constructors]
                .iter()
                .map(|constructor| constructor.name);
            if let Some(Repeated { first, again }) = twice(tags, source) {
                let problem = NameError::RepeatedTag {
                    tag: again.text(source).to_owned(),
                    first: first.0,
                };
                return Err(error(module, again.0, problem));
            }
            Ok(h::Type::Variants(
                tree[constructors]
                    .iter()
                    .map(|constructor| {
                        let name = symbols.intern(constructor.name.text(source));
                        let label = scope.label(constructor.name, name, symbols);
                        let values = tree[constructor.fields].iter().map(|&field| {
                            resolve_type(
                                module,
                                field,
                                ModuleSyntax { source, tree },
                                scope,
                                symbols,
                            )
                        });
                        let identity = label.map(|label| Ok(label.ty()));
                        let fields = values.chain(identity).collect::<Result<_, _>>()?;
                        Ok(h::ConstructorDecl { name, fields })
                    })
                    .collect::<Result<_, PassError>>()?,
                open,
            ))
        }
        s::Type::Tuple { members, .. } => Ok(h::Type::Tuple(
            tree[members]
                .iter()
                .map(|&member| {
                    resolve_type(
                        module,
                        member,
                        ModuleSyntax { source, tree },
                        scope,
                        symbols,
                    )
                })
                .collect::<Result<_, _>>()?,
        )),
        s::Type::Record { fields, open, .. } => {
            let mut resolved = tree[fields]
                .iter()
                .map(|field| {
                    Ok((
                        symbols.intern(field.name.text(source)),
                        resolve_type(
                            module,
                            field.ty,
                            ModuleSyntax { source, tree },
                            scope,
                            symbols,
                        )?,
                    ))
                })
                .collect::<Result<Vec<_>, PassError>>()?;
            let names = tree[fields].iter().map(|field| field.name);
            reject_repeated_field(module, names, source)?;
            for (field, at) in tree[fields].iter().zip(0..) {
                let label = scope.label(field.name, resolved[at].0, symbols);
                resolved.extend(label.map(|label| (label.beside, label.ty())));
            }
            resolved.sort_by_key(|(name, _)| *name);
            Ok(h::Type::Record(resolved, open))
        }
        s::Type::Hole { .. } => Ok(h::Type::Hole),
    }
}
