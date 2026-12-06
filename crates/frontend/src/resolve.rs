//! Resolve module-local source names into canonical globals and compact locals.

// Keeping each exhaustive match together exposes omitted syntax variants.
#![allow(clippy::too_many_lines)]

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Serialize};

use super::ast as s;
use super::diagnostic::{Advised, Diagnostic, PassError, counted};
use super::hir as h;
use super::literal;
use super::modules::{Interface, LoadedModule, ModuleId, TypeBinding};
use super::{Sources, Symbol, Symbols};

/// Incremental resolution reuses globals and aliases from earlier modules.
#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Resolution {
    #[serde(serialize_with = "crate::sorted::set")]
    values: Values,
    #[serde(serialize_with = "crate::sorted::map")]
    aliases: Aliases,
    #[serde(serialize_with = "crate::sorted::map")]
    constraint_aliases: ConstraintAliases,
    #[serde(serialize_with = "crate::sorted::map")]
    expanded: Aliases,
}

pub(crate) struct ResolutionInput<'a> {
    pub(crate) modules: &'a [LoadedModule],
    pub(crate) from: usize,
    pub(crate) prelude: ModuleId,
    pub(crate) dbg: Option<Symbol>,
    pub(crate) sources: &'a Sources,
    pub(crate) symbols: &'a mut Symbols,
    pub(crate) sites: &'a mut h::Sites,
}

#[derive(Clone, Copy)]
struct ModuleSyntax<'a> {
    source: &'a str,
    tree: &'a s::Tree,
}

#[derive(Clone, Copy)]
struct ModuleScope<'a> {
    scope: &'a Interface,
    values: &'a Values,
    /// Every loaded module, by ID.
    modules: &'a [LoadedModule],
}

struct ResolutionIds<'a> {
    symbols: &'a mut Symbols,
    sites: &'a mut h::Sites,
}

struct NewAliases<'a> {
    aliases: &'a mut Aliases,
    constraint_aliases: &'a mut ConstraintAliases,
}

struct AliasNames<'a> {
    fresh: &'a [Symbol],
    fresh_constraints: &'a [Symbol],
}

struct ExpandedAliases<'a> {
    aliases: &'a Aliases,
    constraint_aliases: &'a ConstraintAliases,
}

impl Resolution {
    /// Resolve new modules in the scope of those already resolved.
    ///
    /// # Errors
    /// Reports unknown or duplicate names at their source spans.
    ///
    /// # Panics
    /// Panics if a loaded module's source is absent from the source collection.
    pub(crate) fn resolve(
        &mut self,
        ResolutionInput {
            modules,
            from,
            prelude,
            dbg,
            sources,
            symbols,
            sites,
        }: ResolutionInput<'_>,
    ) -> Result<Vec<h::Module>, Diagnostic> {
        let to_diagnostic = |error: PassError| {
            error.into_diagnostic(|module| {
                sources
                    .get(modules[module.index()].source)
                    .expect("loaded module has source")
            })
        };
        let mut prelude = modules[prelude.index()].public.clone();
        // The prelude exposes the host's `dbg` in every module.
        if let Some(dbg) = dbg {
            prelude.values.insert(symbols.intern("dbg"), dbg);
        }
        let part = &modules[from..];
        let mut resolved = Vec::with_capacity(part.len());
        let mut aliases = HashMap::default();
        let mut constraint_aliases = HashMap::default();
        let mut scopes = Vec::with_capacity(part.len());
        for module in part {
            let mut scope = prelude.clone();
            scope.merge(&module.scope).map_err(|clash| {
                let name = symbols.text(clash.name);
                Diagnostic::new(format!("module scope binds {} `{name}` twice", clash.kind))
            })?;
            scopes.push(scope);
        }
        values(part, &scopes, sources, symbols, &mut self.values);
        for (module, scope) in part.iter().zip(&scopes) {
            let source = sources
                .get(module.source)
                .expect("loaded module has source")
                .text();
            let module = resolve_module(
                module,
                source,
                ModuleScope {
                    scope,
                    values: &self.values,
                    modules,
                },
                ResolutionIds { symbols, sites },
                NewAliases {
                    aliases: &mut aliases,
                    constraint_aliases: &mut constraint_aliases,
                },
            );
            resolved.push(module.map_err(to_diagnostic)?);
        }
        let new_aliases: Vec<Symbol> = aliases.keys().copied().collect();
        let new_constraints: Vec<Symbol> = constraint_aliases.keys().copied().collect();
        self.aliases.extend(aliases);
        self.constraint_aliases.extend(constraint_aliases);
        self.expand_aliases(
            &mut resolved,
            AliasNames {
                fresh: &new_aliases,
                fresh_constraints: &new_constraints,
            },
            symbols,
        )
        .map_err(to_diagnostic)?;
        Ok(resolved)
    }
}

type Values = HashSet<Symbol>;

fn values(
    modules: &[LoadedModule],
    scopes: &[Interface],
    sources: &Sources,
    symbols: &Symbols,
    values: &mut Values,
) {
    for (module, scope) in modules.iter().zip(scopes) {
        let source = sources
            .get(module.source)
            .expect("loaded module has source")
            .text();
        let spelled = |name: s::Name| symbols.find(name.text(source));
        for item in &module.syntax.items {
            match item {
                s::Item::Clause(clause) if clause.patterns.is_empty() => {
                    let global = spelled(clause.name).and_then(|name| scope.values.get(&name));
                    values.extend(global);
                }
                s::Item::Data(data) => {
                    let Some(binding) = spelled(data.name).and_then(|name| scope.types.get(&name))
                    else {
                        continue;
                    };
                    for method in &module.syntax.tree[data.methods] {
                        if let s::MethodItem::Clause(clause) = method
                            && clause.patterns.is_empty()
                        {
                            let method =
                                spelled(clause.name).and_then(|name| binding.methods.get(&name));
                            values.extend(method);
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
struct Alias {
    parameters: Vec<Symbol>,
    ty: h::Type,
    module: ModuleId,
    span: s::Span,
}

type Aliases = HashMap<Symbol, Alias>;

#[derive(Debug, Serialize, Deserialize)]
struct ConstraintAlias {
    parameters: Vec<Symbol>,
    constraints: Vec<h::Constraint>,
    module: ModuleId,
    span: s::Span,
}

type ConstraintAliases = HashMap<Symbol, ConstraintAlias>;

/// Examples in a type's method block resolve after the type.
#[derive(Clone, Copy)]
enum Step<'a> {
    Item(&'a s::Item),
    Example(&'a s::Expect),
}

fn in_order<'a>(items: &'a [s::Item], tree: &'a s::Tree) -> impl Iterator<Item = Step<'a>> {
    items.iter().flat_map(move |item| {
        let methods = match item {
            s::Item::Data(data) => &tree[data.methods],
            _ => &[],
        };
        let examples = methods.iter().filter_map(|method| match method {
            s::MethodItem::Expect(expect) => Some(Step::Example(expect)),
            _ => None,
        });
        std::iter::once(Step::Item(item)).chain(examples)
    })
}

fn resolve_module(
    module: &LoadedModule,
    source: &str,
    ModuleScope {
        scope,
        values,
        modules,
    }: ModuleScope<'_>,
    ResolutionIds { symbols, sites }: ResolutionIds<'_>,
    NewAliases {
        aliases,
        constraint_aliases,
    }: NewAliases<'_>,
) -> Result<h::Module, PassError> {
    let mut items = Vec::new();
    let mut expectations = Vec::new();
    let mut examples = Vec::new();
    let tree = &module.syntax.tree;
    for step in in_order(&module.syntax.items, tree) {
        match step {
            Step::Item(s::Item::Data(data)) => items.push(h::Item::Data(resolve_data(
                module.id,
                data,
                ModuleSyntax { source, tree },
                ModuleScope {
                    scope,
                    values,
                    modules,
                },
                symbols,
                sites,
            )?)),
            Step::Item(s::Item::Signature(signature)) => {
                let name = global_value(module.id, signature.name, source, scope, symbols)?;
                items.push(h::Item::Signature(resolve_signature(
                    module.id,
                    signature,
                    name,
                    ModuleSyntax { source, tree },
                    scope,
                    symbols,
                )?));
            }
            Step::Item(s::Item::Clause(clause)) => {
                let name = global_value(module.id, clause.name, source, scope, symbols)?;
                let clauses = resolve_clauses(
                    module.id,
                    clause,
                    name,
                    ModuleSyntax { source, tree },
                    ModuleScope {
                        scope,
                        values,
                        modules,
                    },
                    None,
                    ResolutionIds { symbols, sites },
                )?;
                items.extend(clauses.into_iter().map(h::Item::Clause));
            }
            Step::Item(s::Item::Expect(s::Expect { clause, example_of }))
            | Step::Example(s::Expect { clause, example_of }) => {
                let name = symbols.intern(&format!(
                    "{}$$expect {}",
                    symbols.text(module.namespace),
                    expectations.len() + 1
                ));
                let spelling = symbols.intern("expect");
                let boolean = symbols.intern("Bool");
                let Some(boolean) = scope.types.get(&boolean) else {
                    return Err(error(
                        module.id,
                        clause.span,
                        "`expect` needs `Bool`, but the type is not in scope",
                    ));
                };
                items.push(h::Item::Signature(h::SignatureDecl {
                    span: clause.span,
                    name,
                    spelling,
                    parameters: Vec::new(),
                    result: h::Type::Named(boolean.canonical, Vec::new()),
                    result_span: None,
                    constraints: Vec::new(),
                }));
                items.push(h::Item::Clause(resolve_clause(
                    module.id,
                    clause,
                    name,
                    ModuleSyntax { source, tree },
                    ModuleScope {
                        scope,
                        values,
                        modules,
                    },
                    ClauseScope {
                        methods: None,
                        standing: None,
                    },
                    ResolutionIds { symbols, sites },
                )?));
                expectations.push(name);
                if let Some(example) = example_of {
                    examples.push((name, symbols.intern(&example.text(source))));
                }
            }
            Step::Item(s::Item::Alias(alias)) => {
                let local = symbols.intern(alias.name.text(source));
                let canonical = scope.types[&local].canonical;
                let ty = written_type(
                    module.id,
                    alias.ty,
                    ModuleSyntax { source, tree },
                    scope,
                    symbols,
                )?;
                let parameters = alias_parameters(
                    module.id,
                    alias,
                    &ty,
                    ModuleSyntax { source, tree },
                    symbols,
                )?;
                aliases.insert(
                    canonical,
                    Alias {
                        parameters,
                        ty,
                        module: module.id,
                        span: alias.span,
                    },
                );
            }
            Step::Item(s::Item::Constraints(alias)) => {
                let local = symbols.intern(alias.name.text(source));
                let canonical = scope.types[&local].canonical;
                let mut parameters = Vec::with_capacity(alias.parameters.len());
                for parameter in &tree[alias.parameters] {
                    let parameter = symbols.intern(parameter.text(source));
                    if parameters.contains(&parameter) {
                        return Err(error(
                            module.id,
                            alias.span,
                            format!(
                                "constraint alias `{}` names its parameter `{}` twice",
                                alias.name.text(source),
                                symbols.text(parameter)
                            ),
                        ));
                    }
                    parameters.push(parameter);
                }
                let constraints = tree[alias.constraints]
                    .iter()
                    .map(|constraint| {
                        resolve_constraint(
                            module.id,
                            constraint,
                            ModuleSyntax { source, tree },
                            scope,
                            symbols,
                        )
                    })
                    .collect::<Result<_, _>>()?;
                constraint_aliases.insert(
                    canonical,
                    ConstraintAlias {
                        parameters,
                        constraints,
                        module: module.id,
                        span: alias.span,
                    },
                );
            }
            Step::Item(s::Item::Header(_) | s::Item::Import(_) | s::Item::Exports(_)) => {}
            Step::Item(s::Item::Error(_)) => {
                unreachable!("a module that did not parse is not loaded")
            }
        }
    }
    let mut visible_methods: Vec<_> = scope
        .types
        .values()
        .flat_map(|binding| binding.methods.values().copied())
        .collect();
    visible_methods.sort_unstable();
    visible_methods.dedup();
    Ok(h::Module {
        source: module.id,
        visible_methods,
        items,
        expectations,
        examples,
    })
}

/// Every parameter of a transparent alias must occur in its definition. An
/// unused parameter would identify distinct instantiations.
fn alias_parameters(
    module: ModuleId,
    alias: &s::AliasDecl,
    ty: &h::Type,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    symbols: &mut Symbols,
) -> Result<Vec<Symbol>, PassError> {
    let name = alias.name.text(source);
    let mut parameters = Vec::with_capacity(alias.params.len());
    for parameter in &tree[alias.params] {
        let parameter = symbols.intern(parameter.text(source));
        if parameters.contains(&parameter) {
            let message = format!(
                "alias `{name}` names its parameter `{}` twice",
                symbols.text(parameter)
            );
            return Err(error(module, alias.span, message));
        }
        parameters.push(parameter);
    }
    let mut named = Vec::new();
    variables(ty, &mut named);
    if let Some(stray) = named.iter().find(|variable| !parameters.contains(variable)) {
        let stray = symbols.text(*stray);
        let message = format!("`{stray}` is not among the parameters of alias `{name}`");
        return Err(error(module, alias.span, message).help(format!(
            "write it among them, `{name}({stray})`, or name a type"
        )));
    }
    if let Some(unused) = parameters
        .iter()
        .find(|parameter| !named.contains(parameter))
    {
        let unused = symbols.text(*unused);
        let message = format!("alias `{name}` never uses its parameter `{unused}`");
        return Err(error(module, alias.span, message).help(
            "this alias omits a type parameter, so it cannot distinguish its instantiations: declare a type with `:`",
        ));
    }
    Ok(parameters)
}

fn variables(ty: &h::Type, found: &mut Vec<Symbol>) {
    if let h::Type::Variable(variable) = ty
        && !found.contains(variable)
    {
        found.push(*variable);
    }
    for each in ty.children() {
        variables(each, found);
    }
}

fn substituted(ty: &h::Type, replacements: &HashMap<Symbol, h::Type>) -> h::Type {
    match ty {
        h::Type::Variable(variable) => replacements
            .get(variable)
            .cloned()
            .unwrap_or_else(|| ty.clone()),
        _ => ty.map(|ty| substituted(ty, replacements)),
    }
}

impl Resolution {
    /// Transparent aliases denote the same type as their definitions.
    fn expand_aliases(
        &mut self,
        modules: &mut [h::Module],
        AliasNames {
            fresh,
            fresh_constraints,
        }: AliasNames<'_>,
        symbols: &mut Symbols,
    ) -> Result<(), PassError> {
        let (aliases, constraint_aliases) = (&self.aliases, &self.constraint_aliases);
        // Validate every constraint alias, including unused ones. Source order
        // makes the first validation error reproducible.
        let mut written: Vec<_> = fresh_constraints
            .iter()
            .map(|name| (name, &constraint_aliases[name]))
            .collect();
        written.sort_by_key(|(_, alias)| (alias.module, alias.span));
        for (&name, alias) in written {
            let applied = h::Constraint::Alias {
                name,
                arguments: alias
                    .parameters
                    .iter()
                    .map(|&parameter| h::Type::Variable(parameter))
                    .collect(),
            };
            expand_constraints(&[applied], constraint_aliases, symbols)
                .map_err(|message| error(alias.module, alias.span, message))?;
        }
        // Expand unused aliases too, so a recursive alias fails at its
        // declaration.
        let mut written: Vec<_> = fresh.iter().map(|name| (name, &aliases[name])).collect();
        written.sort_by_key(|(_, alias)| (alias.module, alias.span));
        for (&name, alias) in written {
            let own = alias
                .parameters
                .iter()
                .map(|&parameter| h::Type::Variable(parameter))
                .collect();
            let ty = expand(
                &h::Type::Named(name, own),
                aliases,
                symbols,
                &mut Vec::new(),
            )
            .map_err(|message| error(alias.module, alias.span, message))?;
            self.expanded.insert(
                name,
                Alias {
                    parameters: alias.parameters.clone(),
                    ty,
                    module: alias.module,
                    span: alias.span,
                },
            );
        }
        let (expanded, constraint_aliases) = (&self.expanded, &self.constraint_aliases);
        for module in modules {
            let id = module.source;
            for item in &mut module.items {
                match item {
                    h::Item::Data(data) => {
                        let span = data.span;
                        let fields = data
                            .constructors
                            .iter_mut()
                            .flat_map(|constructor| &mut constructor.fields)
                            .chain(data.wrapper.iter_mut().map(|wrapper| &mut wrapper.field));
                        for field in fields {
                            *field = expand(field, expanded, symbols, &mut Vec::new())
                                .and_then(|field| Ok(typed(field, constraint_aliases, symbols)?))
                                .map_err(|message| error(id, span, message))?;
                        }
                        for method in &mut data.methods {
                            if let h::MethodItem::Signature(signature) = method {
                                expand_signature(
                                    signature,
                                    ExpandedAliases {
                                        aliases: expanded,
                                        constraint_aliases,
                                    },
                                    symbols,
                                )
                                .map_err(|message| error(id, signature.span, message))?;
                            }
                        }
                    }
                    h::Item::Signature(signature) => {
                        expand_signature(
                            signature,
                            ExpandedAliases {
                                aliases: expanded,
                                constraint_aliases,
                            },
                            symbols,
                        )
                        .map_err(|message| error(id, signature.span, message))?;
                    }
                    h::Item::Clause(_) => {}
                }
            }
        }
        Ok(())
    }
}

fn expand_signature(
    signature: &mut h::SignatureDecl,
    ExpandedAliases {
        aliases,
        constraint_aliases,
    }: ExpandedAliases<'_>,
    symbols: &mut Symbols,
) -> Result<(), PassError> {
    signature.constraints =
        expand_constraints(&signature.constraints, constraint_aliases, symbols)?;
    let written = signature
        .parameters
        .iter_mut()
        .chain(std::iter::once(&mut signature.result))
        .chain(
            signature
                .constraints
                .iter_mut()
                .flat_map(|constraint| match constraint {
                    h::Constraint::Member { ty, .. } => std::slice::from_mut(ty),
                    h::Constraint::Alias { arguments, .. } => arguments.as_mut_slice(),
                }),
        );
    for ty in written {
        *ty = typed(
            expand(ty, aliases, symbols, &mut Vec::new())?,
            constraint_aliases,
            symbols,
        )?;
    }
    if signature.parameters.is_empty()
        && let h::Type::Function(parameters, result) = &signature.result
    {
        let (parameters, result) = (parameters.clone(), (**result).clone());
        signature.parameters = parameters;
        signature.result = result;
    }
    Ok(())
}

fn typed(
    ty: h::Type,
    constraint_aliases: &ConstraintAliases,
    symbols: &Symbols,
) -> Result<h::Type, String> {
    fn named(ty: &h::Type, constraint_aliases: &ConstraintAliases) -> Option<Symbol> {
        match ty {
            h::Type::Named(name, _) if constraint_aliases.contains_key(name) => Some(*name),
            _ => ty
                .children()
                .into_iter()
                .find_map(|ty| named(ty, constraint_aliases)),
        }
    }
    named(&ty, constraint_aliases).map_or(Ok(ty), |alias| {
        Err(format!(
            "`{}` is a constraint alias, which is applied in a `where` clause and is no type",
            symbols.spelling(alias).to_owned()
        ))
    })
}

/// Repeated applications of an alias with the same arguments share the same
/// fresh variables. Conflicting requirements for one member are rejected.
fn expand_constraints(
    written: &[h::Constraint],
    aliases: &ConstraintAliases,
    symbols: &mut Symbols,
) -> Result<Vec<h::Constraint>, String> {
    let mut expansion = Expansion {
        aliases,
        applications: Vec::new(),
        applied: HashSet::default(),
        expanding: Vec::new(),
        through: None,
        members: Vec::new(),
    };
    for constraint in written {
        expansion.add(constraint.clone(), symbols)?;
    }
    Ok(expansion.members)
}

#[derive(PartialEq, Eq)]
struct AliasApplication {
    name: Symbol,
    arguments: String,
}

#[derive(Clone, Copy)]
struct AppliedAlias {
    name: Symbol,
    variable: Symbol,
}

struct Expansion<'a> {
    aliases: &'a ConstraintAliases,
    applications: Vec<AliasApplication>,
    applied: HashSet<usize>,
    expanding: Vec<Symbol>,
    through: Option<AppliedAlias>,
    members: Vec<h::Constraint>,
}

impl Expansion<'_> {
    fn add(&mut self, constraint: h::Constraint, symbols: &mut Symbols) -> Result<(), String> {
        let (variable, member, ty) = match constraint {
            h::Constraint::Member {
                variable,
                member,
                ty,
                ..
            } => (variable, member, ty),
            h::Constraint::Alias { name, arguments } => {
                return self.apply(name, &arguments, symbols);
            }
        };
        let earlier = self.members.iter().find_map(|required| match required {
            h::Constraint::Member {
                variable: other,
                member: named,
                ty,
                ..
            } if *other == variable && *named == member => Some(ty),
            _ => None,
        });
        match earlier {
            Some(earlier) if *earlier == ty => Ok(()),
            Some(_) => Err(format!(
                "`{}.{}` is required twice, at two different types",
                symbols.text(variable),
                symbols.text(member)
            )),
            None => {
                let through = self
                    .through
                    .filter(|alias| alias.variable == variable)
                    .map(|alias| alias.name);
                self.members.push(h::Constraint::Member {
                    variable,
                    member,
                    ty,
                    through,
                });
                Ok(())
            }
        }
    }

    fn apply(
        &mut self,
        name: Symbol,
        arguments: &[h::Type],
        symbols: &mut Symbols,
    ) -> Result<(), String> {
        let aliases = self.aliases;
        let spelled = symbols.spelling(name).to_owned();
        let alias = aliases
            .get(&name)
            .ok_or_else(|| format!("`{spelled}` is not a constraint alias"))?;
        if alias.parameters.len() != arguments.len() {
            return Err(format!(
                "constraint alias `{spelled}` takes {}, and is given {}",
                counted(alias.parameters.len(), "argument"),
                arguments.len()
            ));
        }
        if self.expanding.contains(&name) {
            return Err(format!("constraint alias `{spelled}` applies itself"));
        }
        let application = AliasApplication {
            name,
            arguments: format!("{arguments:?}"),
        };
        let index = self
            .applications
            .iter()
            .position(|known| *known == application)
            .unwrap_or_else(|| {
                self.applications.push(application);
                self.applications.len() - 1
            });
        if self.applied.contains(&index) {
            return Ok(());
        }
        if self.applications.len() > ALIAS_PARTS {
            let outermost = self.expanding.first().copied().unwrap_or(name);
            return Err(format!(
                "constraint alias `{}` applies more than {ALIAS_PARTS} aliases",
                symbols.spelling(outermost).to_owned()
            ));
        }
        let mut substitution: HashMap<Symbol, h::Type> = alias
            .parameters
            .iter()
            .copied()
            .zip(arguments.iter().cloned())
            .collect();
        let mut own = Vec::new();
        for constraint in &alias.constraints {
            match constraint {
                h::Constraint::Member { variable, ty, .. } => {
                    own.push(*variable);
                    type_variables(ty, &mut own);
                }
                h::Constraint::Alias { arguments, .. } => {
                    for argument in arguments {
                        type_variables(argument, &mut own);
                    }
                }
            }
        }
        for variable in own {
            // A quote prevents a generated variable name from colliding with a
            // source name.
            substitution.entry(variable).or_insert_with(|| {
                let renamed = format!("{}'{index}", symbols.text(variable));
                h::Type::Variable(symbols.intern(&renamed))
            });
        }
        let outermost = self.expanding.is_empty();
        if outermost && let [h::Type::Variable(applied)] = arguments {
            self.through = Some(AppliedAlias {
                name,
                variable: *applied,
            });
        }
        self.expanding.push(name);
        for constraint in &alias.constraints {
            let constraint = match constraint {
                h::Constraint::Member {
                    variable,
                    member,
                    ty,
                    ..
                } => {
                    let h::Type::Variable(variable) = substitution[variable] else {
                        return Err(format!(
                            "constraint alias `{spelled}` bounds `{}`, which is given a type rather than a type variable",
                            symbols.text(*variable)
                        ));
                    };
                    h::Constraint::Member {
                        variable,
                        member: *member,
                        ty: substituted(ty, &substitution),
                        through: None,
                    }
                }
                h::Constraint::Alias { name, arguments } => h::Constraint::Alias {
                    name: *name,
                    arguments: arguments
                        .iter()
                        .map(|argument| substituted(argument, &substitution))
                        .collect(),
                },
            };
            self.add(constraint, symbols)?;
        }
        self.expanding.pop();
        self.applied.insert(index);
        if outermost {
            self.through = None;
        }
        Ok(())
    }
}

fn type_variables(ty: &h::Type, out: &mut Vec<Symbol>) {
    if let h::Type::Variable(variable) = ty {
        out.push(*variable);
    }
    for child in ty.children() {
        type_variables(child, out);
    }
}

/// The limit keeps aliases that duplicate their arguments from growing
/// exponentially.
const ALIAS_PARTS: usize = 10_000;

fn parts(ty: &h::Type) -> usize {
    1 + ty.children().into_iter().map(parts).sum::<usize>()
}

fn occurrences(ty: &h::Type, variable: Symbol) -> usize {
    match ty {
        h::Type::Variable(name) => usize::from(*name == variable),
        _ => ty
            .children()
            .into_iter()
            .map(|part| occurrences(part, variable))
            .sum(),
    }
}

fn expand(
    ty: &h::Type,
    aliases: &Aliases,
    symbols: &Symbols,
    expanding: &mut Vec<Symbol>,
) -> Result<h::Type, PassError> {
    let spelled = |name: Symbol| symbols.spelling(name).to_owned();
    Ok(match ty {
        h::Type::Named(name, arguments) if aliases.contains_key(name) => {
            let alias = &aliases[name];
            if arguments.len() != alias.parameters.len() {
                let message = match alias.parameters.len() {
                    0 => format!("`{}` is an alias and takes no arguments", spelled(*name)),
                    expected => format!(
                        "alias `{}` expects {wanted} type{}, but this use supplies {}",
                        spelled(*name),
                        if expected == 1 { "" } else { "s" },
                        arguments.len(),
                        wanted = expected
                    ),
                };
                return Err(PassError::from(message));
            }
            if expanding.contains(name) {
                let message = format!("alias `{}` names itself", spelled(*name));
                return Err(PassError::from(message).help("declare a recursive type with `:`"));
            }
            let arguments = arguments
                .iter()
                .map(|argument| expand(argument, aliases, symbols, expanding))
                .collect::<Result<Vec<_>, _>>()?;
            expanding.push(*name);
            let definition = expand(&alias.ty, aliases, symbols, expanding)?;
            expanding.pop();
            // Check the expanded size before constructing an alias that could
            // duplicate its arguments.
            let made = alias.parameters.iter().zip(&arguments).fold(
                parts(&definition),
                |made, (&parameter, argument)| {
                    made.saturating_add(
                        occurrences(&definition, parameter).saturating_mul(parts(argument)),
                    )
                },
            );
            if made > ALIAS_PARTS {
                return Err(PassError::from(format!(
                    "alias `{}` names a type of more than {ALIAS_PARTS} parts",
                    spelled(*name)
                )));
            }
            let replacements = alias.parameters.iter().copied().zip(arguments).collect();
            substituted(&definition, &replacements)
        }
        _ => ty.try_map(&mut |ty| expand(ty, aliases, symbols, expanding))?,
    })
}

mod types;
use types::{resolve_constraint, resolve_data, resolve_signature, written_type};

/// Copy a clause using a sum's name for each constructor. Separate checking
/// gives each payload its constructor's type without forming a union.
fn resolve_clauses(
    module: ModuleId,
    clause: &s::Clause,
    name: Symbol,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    ModuleScope {
        scope,
        values,
        modules,
    }: ModuleScope<'_>,
    methods: Option<&TypeBinding>,
    ResolutionIds { symbols, sites }: ResolutionIds<'_>,
) -> Result<Vec<h::Clause>, PassError> {
    let mut named = Vec::new();
    for &pattern in &tree[clause.patterns] {
        standing_in(
            ModuleSyntax { source, tree },
            pattern,
            scope,
            symbols,
            &mut named,
        );
    }
    let Some(&SumPattern {
        spelling,
        fields: bound,
        span,
    }) = named.first()
    else {
        let resolved = resolve_clause(
            module,
            clause,
            name,
            ModuleSyntax { source, tree },
            ModuleScope {
                scope,
                values,
                modules,
            },
            ClauseScope {
                methods,
                standing: None,
            },
            ResolutionIds { symbols, sites },
        )?;
        return Ok(vec![resolved]);
    };
    let shown = symbols.text(spelling).to_owned();
    if let Some(&SumPattern { span: again, .. }) = named.get(1) {
        return Err(error(
            module,
            again,
            format!(
                "this clause names `{shown}`'s payload twice, so `{shown}(…)` in its body \
                 would have no one constructor to put back"
            ),
        )
        .help("match the constructors instead"));
    }
    let variants = &scope.types[&spelling].variants;
    if let Some(&(constructor, carried)) = variants.iter().find(|(_, carried)| *carried != bound) {
        let constructor = symbols.spelling(constructor).to_owned();
        return Err(error(
            module,
            span,
            format!(
                "`{constructor}` has {carried} field{}, but `{shown}` binds {bound}",
                if carried == 1 { "" } else { "s" }
            ),
        )
        .help(format!(
            "`{shown}(…)` covers every constructor only where each carries as many fields as \
             it names; match the constructors instead"
        )));
    }
    variants
        .iter()
        .map(|&(constructor, _)| {
            resolve_clause(
                module,
                clause,
                name,
                ModuleSyntax { source, tree },
                ModuleScope {
                    scope,
                    values,
                    modules,
                },
                ClauseScope {
                    methods,
                    standing: Some(ConstructorSubstitution {
                        sum: spelling,
                        constructor,
                    }),
                },
                ResolutionIds {
                    symbols: &mut *symbols,
                    sites: &mut *sites,
                },
            )
        })
        .collect()
}

/// A visible constructor takes precedence over a sum with the same spelling.
fn standing_sum(scope: &Interface, spelling: Symbol) -> Option<&TypeBinding> {
    if scope.constructors.contains_key(&spelling) {
        return None;
    }
    scope
        .types
        .get(&spelling)
        .filter(|binding| !binding.variants.is_empty())
}

struct SumPattern {
    spelling: Symbol,
    fields: usize,
    span: s::Span,
}

fn standing_in(
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    pattern: s::PatternId,
    scope: &Interface,
    symbols: &Symbols,
    found: &mut Vec<SumPattern>,
) {
    if let s::Pattern::Constructor {
        span,
        qualifier: None,
        name,
        fields,
    } = tree[pattern]
        && !fields.is_empty()
        && let Some(spelling) = symbols.find(name.text(source))
        && standing_sum(scope, spelling).is_some()
    {
        found.push(SumPattern {
            spelling,
            fields: fields.len(),
            span,
        });
    }
    tree.for_each_subpattern(pattern, |part| {
        standing_in(ModuleSyntax { source, tree }, part, scope, symbols, found);
    });
}

fn names_bound(
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    pattern: s::PatternId,
) -> std::collections::BTreeSet<&str> {
    let mut names = std::collections::BTreeSet::new();
    let mut waiting = vec![pattern];
    while let Some(pattern) = waiting.pop() {
        if let s::Pattern::Bind(name) | s::Pattern::As { name, .. } = tree[pattern] {
            names.insert(name.text(source));
        }
        tree.for_each_subpattern(pattern, |part| waiting.push(part));
    }
    names
}

fn named_whole(tree: &s::Tree, pattern: s::PatternId) -> Option<s::Span> {
    if let s::Pattern::As { span, .. } = tree[pattern] {
        return Some(span);
    }
    tree.try_for_each_subpattern(pattern, |part| named_whole(tree, part).map_or(Ok(()), Err))
        .err()
}

#[derive(Clone, Copy)]
struct ConstructorSubstitution {
    sum: Symbol,
    constructor: Symbol,
}

struct ClauseScope<'a> {
    methods: Option<&'a TypeBinding>,
    standing: Option<ConstructorSubstitution>,
}

fn resolve_clause(
    module: ModuleId,
    clause: &s::Clause,
    name: Symbol,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    ModuleScope {
        scope,
        values,
        modules,
    }: ModuleScope<'_>,
    ClauseScope { methods, standing }: ClauseScope<'_>,
    ResolutionIds { symbols, sites }: ResolutionIds<'_>,
) -> Result<h::Clause, PassError> {
    let mut resolver = ClauseResolver {
        module,
        source,
        tree,
        scope,
        values,
        modules,
        methods,
        standing,
        symbols,
        sites,
        locals: HashMap::default(),
        next_local: 0,
        alternative: None,
        shadowing: None,
        compared: Some(Vec::new()),
        alternatives: PatternAlternatives::Outside,
        pattern_context: PatternContext::Ordinary,
        hidden: HashSet::default(),
        tested: Vec::new(),
        hidden_in_arguments: Vec::new(),
        conditional: 0,
        binding_context: BindingContext::Outside,
        nested: 0,
        rebound: Vec::new(),
        read: HashSet::default(),
    };
    let patterns = tree[clause.patterns]
        .iter()
        .map(|&pattern| resolver.pattern(pattern))
        .collect::<Result<_, _>>()?;
    let compared = resolver.compared.take().unwrap_or_default();
    // Bindings from a clause guard are visible in its body.
    let written = clause
        .guard
        .map(|guard| resolver.condition(guard))
        .transpose()?;
    let guard = prepend_equalities(compared, written, resolver.sites);
    let body = resolver.clause_body(clause.body)?;
    resolver.all_read()?;
    let effects = tree[clause.patterns]
        .iter()
        .enumerate()
        .filter_map(|(at, &pattern)| match tree[pattern] {
            s::Pattern::Bind(bound) if bound.text(source).ends_with('!') => {
                let name = resolver.symbols.intern(bound.text(source));
                resolver
                    .locals
                    .get(&name)
                    .map(|&local| h::EffectParameter { at, local, name })
            }
            _ => None,
        })
        .collect();
    Ok(h::Clause {
        site: resolver.sites.fresh(),
        span: clause.name.0.through(body.result.span),
        name,
        patterns,
        pattern_spans: tree[clause.patterns]
            .iter()
            .map(|&pattern| tree[pattern].span())
            .collect(),
        guard,
        body,
        locals: resolver.next_local,
        effects,
    })
}

/// Repeated names and explicit equality tests in a head use the matched type's
/// `equals`.
fn prepend_equalities(
    compared: Vec<Compared>,
    written: Option<h::Expr>,
    sites: &mut h::Sites,
) -> Option<h::Expr> {
    let comparisons = equalities(compared, sites);
    match (comparisons, written) {
        (Some(comparisons), Some(written)) => Some(sites.expr(
            comparisons.span.through(written.span),
            h::ExprKind::Binary(s::BinaryOp::And, Box::new(comparisons), Box::new(written)),
        )),
        (guard, None) | (None, guard) => guard,
    }
}

fn equalities(
    compared: impl IntoIterator<Item = Compared>,
    sites: &mut h::Sites,
) -> Option<h::Expr> {
    let mut joined = None;
    for Compared { value, local, span } in compared {
        let again = sites.expr(span, h::ExprKind::Local(local));
        let equal = sites.expr(
            span,
            h::ExprKind::Binary(s::BinaryOp::Equal, Box::new(value), Box::new(again)),
        );
        joined = Some(match joined {
            None => equal,
            Some(previous) => sites.expr(
                span,
                h::ExprKind::Binary(s::BinaryOp::And, Box::new(previous), Box::new(equal)),
            ),
        });
    }
    joined
}

struct Compared {
    value: h::Expr,
    local: h::LocalId,
    span: s::Span,
}

struct Rebinding {
    local: h::LocalId,
    span: s::Span,
    name: Symbol,
    scope: RebindingScope,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PatternAlternatives {
    Outside,
    Inside,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PatternContext {
    Ordinary,
    Match,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindingContext {
    Outside,
    Binding,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RebindingScope {
    Clause,
    Nested,
}

struct Alternatives {
    left: h::Expr,
    right: h::Expr,
}

struct ClauseResolver<'a> {
    module: ModuleId,
    source: &'a str,
    tree: &'a s::Tree,
    scope: &'a Interface,
    values: &'a Values,
    modules: &'a [LoadedModule],
    methods: Option<&'a TypeBinding>,
    standing: Option<ConstructorSubstitution>,
    symbols: &'a mut Symbols,
    sites: &'a mut h::Sites,
    locals: HashMap<Symbol, h::LocalId>,
    next_local: u32,
    /// Later pattern alternatives reuse the first alternative's local IDs.
    alternative: Option<HashMap<Symbol, h::LocalId>>,
    /// A pattern may shadow a local from its outer scope but cannot bind it
    /// twice in the same binding.
    shadowing: Option<HashSet<Symbol>>,
    /// Repeated names in a match test compare equal, while lambda parameters
    /// may shadow outer locals.
    pattern_context: PatternContext,
    hidden: HashSet<Symbol>,
    tested: Vec<Symbol>,
    /// A test in one argument cannot introduce a local into another argument.
    hidden_in_arguments: Vec<Symbol>,
    compared: Option<Vec<Compared>>,
    alternatives: PatternAlternatives,
    /// Assignments are rejected inside conditions and the short-circuit
    /// operands of `&` and `|`.
    conditional: u32,
    binding_context: BindingContext,
    nested: u32,
    rebound: Vec<Rebinding>,
    read: HashSet<h::LocalId>,
}

mod bindings;
mod expressions;
mod patterns;

fn capitalised(word: &str) -> bool {
    word.starts_with(|character: char| character.is_ascii_uppercase())
}

fn global_value(
    module: ModuleId,
    name: s::Name,
    source: &str,
    scope: &Interface,
    symbols: &mut Symbols,
) -> Result<Symbol, PassError> {
    let spelling = symbols.intern(name.text(source));
    scope.values.get(&spelling).copied().ok_or_else(|| {
        error(
            module,
            name.0,
            format!("unknown value `{}`", name.text(source)),
        )
    })
}

fn method_name(
    module: ModuleId,
    name: s::Name,
    source: &str,
    binding: &TypeBinding,
    symbols: &mut Symbols,
) -> Result<Symbol, PassError> {
    let spelling = symbols.intern(name.text(source));
    binding.methods.get(&spelling).copied().ok_or_else(|| {
        error(
            module,
            name.0,
            format!("unknown method `{}`", name.text(source)),
        )
    })
}

fn twice(names: impl Iterator<Item = s::Name>, source: &str) -> Option<s::Name> {
    let mut seen = HashSet::default();
    names
        .into_iter()
        .find(|name| !seen.insert(name.text(source)))
}

fn repeated(module: ModuleId, span: s::Span, field: &str) -> PassError {
    error(module, span, format!("this record names `{field}` twice")).label("named again here")
}

fn error(module: ModuleId, span: s::Span, message: impl Into<PassError>) -> PassError {
    message.into().placed(module, span)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::modules;

    use crate::scratch::Scratch as Fixture;

    #[test]
    fn resolves_prelude_names() {
        let fixture = Fixture::new("resolve");
        let entry = fixture.write(
            "main.fn",
            "number : Int\nnumber = Int.of_nat(42)\ntext : Str\ntext = \"é\"\n",
        );
        let loaded =
            modules::load_program(&entry, crate::standard_path(), &crate::test_host()).unwrap();
        let program = crate::resolve(loaded).unwrap().program;
        let entry = &program.modules.last().unwrap().items;
        let h::Item::Clause(number) = &entry[1] else {
            panic!("number clause")
        };
        let h::ExprKind::Call(head, arguments) = &number.body.result.kind else {
            panic!("static call")
        };
        assert!(matches!(head.kind, h::ExprKind::Global(_)));
        assert!(matches!(arguments[0].kind, h::ExprKind::Number(_)));
        let h::Item::Clause(text) = &entry[3] else {
            panic!("text clause")
        };
        let h::ExprKind::String(parts) = &text.body.result.kind else {
            panic!("string literal")
        };
        assert_eq!(parts, &[h::StringPart::Text(vec![0xc3, 0xa9])]);
    }

    #[test]
    fn locates_unresolved_name() {
        let fixture = Fixture::new("resolve");
        let entry = fixture.write("main.fn", "f = missing\n");
        let loaded =
            modules::load_program(&entry, crate::standard_path(), &crate::test_host()).unwrap();
        let failure = crate::resolve(loaded).unwrap_err();
        let at = failure.location().expect("a place in the source");
        assert_eq!((at.line, at.column, at.width), (1, 5, 7));
    }
}
