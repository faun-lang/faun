//! Resolve module-local source names into canonical globals and compact locals.

// Resolution is a pair of cohesive exhaustive walks. Keeping each match whole
// makes omissions visible when surface syntax gains a variant.
#![allow(clippy::too_many_lines)]

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Serialize};

use super::ast as s;
use super::diagnostic::{Advised, Diagnostic, PassError, counted};
use super::hir as h;
use super::literal;
use super::modules::{Interface, LoadedModule, ModuleId, TypeBinding};
use super::{Sources, Symbol, Symbols};

/// What resolving some modules leaves for resolving the modules loaded
/// after them: which globals are values, and every alias, as written and
/// as expanded.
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
    /// Resolve the modules of `modules` from `from` on, which may name
    /// what those before them declare, and extend what resolution holds
    /// with what they declare.
    ///
    /// # Errors
    ///
    /// Reports an unknown or duplicate local, global, constructor, type, or method,
    /// at the span it is written.
    ///
    /// # Panics
    ///
    /// Panics only if a [`LoadedProgram`](super::modules::LoadedProgram) was manually built with a module whose
    /// source identity is absent from its source collection.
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
        // `dbg` is seen everywhere, as what the standard package exports
        // is, and is what the host writes it as: see [`crate::debug`].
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

/// The definitions written `name = value`, which take no parameters: a
/// use of one is its value, and calling it is refused.
type Values = HashSet<Symbol>;

/// Add every value `modules` define, top-level or a type's, to `values`.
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

/// An alias, `Name = type` or `Name(a) = type`: its parameters, and the
/// type it names, resolved in the module that wrote it.
#[derive(Debug, Serialize, Deserialize)]
struct Alias {
    parameters: Vec<Symbol>,
    ty: h::Type,
    module: ModuleId,
    span: s::Span,
}

type Aliases = HashMap<Symbol, Alias>;

/// A constraint alias, `Name(a) = where ...`: its parameters, and what it
/// requires of them, applications of other aliases included.
#[derive(Debug, Serialize, Deserialize)]
struct ConstraintAlias {
    parameters: Vec<Symbol>,
    constraints: Vec<h::Constraint>,
    module: ModuleId,
    span: s::Span,
}

type ConstraintAliases = HashMap<Symbol, ConstraintAlias>;

/// An item to resolve, or an example written in a type's method block,
/// which is resolved after the type, as though written after it.
#[derive(Clone, Copy)]
enum Step<'a> {
    Item(&'a s::Item),
    Example(&'a s::Expect),
}

/// `items` in the order they are resolved: each type's examples after it.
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
    ModuleScope { scope, values }: ModuleScope<'_>,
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
                ModuleScope { scope, values },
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
                    ModuleScope { scope, values },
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
                        "an `expect` answers a `Bool`, and none is in scope",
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
                    ModuleScope { scope, values },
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

/// An alias's parameters, each once, where its type names each and no
/// other variable. A transparent alias cannot keep types apart, so one
/// whose parameter goes unused would make `Id(Str)` and `Id(Bool)` one type.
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
            "an alias is the type it names, so it cannot tell types apart by a parameter it \
             leaves out: declare a type with `:` to keep them apart",
        ));
    }
    Ok(parameters)
}

/// Every type variable `ty` names, into `found`.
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

/// `ty` with each variable `replacements` names replaced.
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
    /// Replace every alias in `modules`' written types by what it names,
    /// once each of `fresh`, the aliases and constraint aliases they
    /// declare, is expanded and known to stand. An alias is transparent:
    /// `Point = {x: Nat, y: Nat}` is the record type, so a bare record
    /// already has it, and nothing downstream sees the alias.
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
        // Every constraint alias is expanded once over its own parameters, so
        // one applying itself, or applied wrongly, is refused where it is
        // declared whether or not anything applies it.
        // In the order written, so that of several refused, the first is told.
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
        // Each alias is expanded over its own parameters, so one naming
        // itself is refused where it is declared.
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
    // `f : Step`, where `Step` is a function type, declares the function
    // `Step` is, as it would written out: its parameters are the function's.
    if signature.parameters.is_empty()
        && let h::Type::Function(parameters, result) = &signature.result
    {
        let (parameters, result) = (parameters.clone(), (**result).clone());
        signature.parameters = parameters;
        signature.result = result;
    }
    Ok(())
}

/// `ty`, where it names no constraint alias as a type.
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

/// A `where` clause with each constraint alias it applies replaced by the
/// members that alias requires. A variable an alias's body names besides
/// its parameters is the alias's own: renamed apart from the clause's, and
/// the same in every constraint of one application, so an application
/// written twice requires the same thing twice. A member required twice
/// alike is required once; required twice differently, it is refused.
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

struct Expansion<'a> {
    aliases: &'a ConstraintAliases,
    /// Each application met, by alias and arguments: where it stands here
    /// names the variables of its own.
    applications: Vec<(Symbol, String)>,
    /// The applications expanded whole: one met again adds nothing it did
    /// not, its variables named as they were.
    applied: HashSet<usize>,
    /// The aliases being expanded, innermost last.
    expanding: Vec<Symbol>,
    /// The outermost application being expanded, where it is of an alias of
    /// one parameter at a variable: the alias, and the variable.
    through: Option<(Symbol, Symbol)>,
    /// The members required so far, each once.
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
                    .filter(|&(_, applied)| applied == variable)
                    .map(|(alias, _)| alias);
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
        let application = (name, format!("{arguments:?}"));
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
            // A quote is in no identifier, so the renamed variable is no
            // name a clause could write.
            substitution.entry(variable).or_insert_with(|| {
                let renamed = format!("{}'{index}", symbols.text(variable));
                h::Type::Variable(symbols.intern(&renamed))
            });
        }
        let outermost = self.expanding.is_empty();
        if outermost && let [h::Type::Variable(applied)] = arguments {
            self.through = Some((name, *applied));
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

/// Every type variable `ty` names, in the order written.
fn type_variables(ty: &h::Type, out: &mut Vec<Symbol>) {
    if let h::Type::Variable(variable) = ty {
        out.push(*variable);
    }
    for child in ty.children() {
        type_variables(child, out);
    }
}

/// The most an alias may name, in parts of types, and the most aliases one
/// constraint alias may apply: far past what any is written to, and short
/// of what one naming another twice over at each step would take to build.
const ALIAS_PARTS: usize = 10_000;

/// How many types `ty` is made of, itself among them.
fn parts(ty: &h::Type) -> usize {
    1 + ty.children().into_iter().map(parts).sum::<usize>()
}

/// How many times `ty` names the type variable `variable`.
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

/// `ty` with every alias replaced by its definition, refusing an alias
/// given arguments or one reached again while it is being expanded.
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
                        "alias `{}` takes {wanted} type{}, and is given {}",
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
            // Said before it is built: a type made of aliases each naming the
            // last twice is a type twice as large for each.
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

fn resolve_data(
    module: ModuleId,
    data: &s::DataDecl,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    ModuleScope { scope, values }: ModuleScope<'_>,
    symbols: &mut Symbols,
    sites: &mut h::Sites,
) -> Result<h::DataDecl, PassError> {
    let local = symbols
        .find(data.name.text(source))
        .expect("declaration collection interns type names");
    let binding = scope.types.get(&local).ok_or_else(|| {
        error(
            module,
            data.name.0,
            format!("unknown type `{}`", data.name.text(source)),
        )
    })?;
    let parameters = tree[data.params]
        .iter()
        .map(|parameter| symbols.intern(parameter.text(source)))
        .collect();
    let (constructors, wrapper) = match data.representation {
        s::DataRepresentation::Sum(constructors) => (
            tree[constructors]
                .iter()
                .map(|constructor| {
                    let spelling = symbols.intern(constructor.name.text(source));
                    let name = binding.constructors[&spelling];
                    let fields = tree[constructor.fields]
                        .iter()
                        .map(|&field| {
                            written_type(
                                module,
                                field,
                                ModuleSyntax { source, tree },
                                scope,
                                symbols,
                            )
                        })
                        .collect::<Result<_, _>>()?;
                    Ok(h::ConstructorDecl { name, fields })
                })
                .collect::<Result<_, PassError>>()?,
            None,
        ),
        s::DataRepresentation::Wrapper(representation) => (
            Vec::new(),
            Some(h::WrapperDecl {
                constructor: binding.constructors[&local],
                field: written_type(
                    module,
                    representation,
                    ModuleSyntax { source, tree },
                    scope,
                    symbols,
                )?,
            }),
        ),
    };
    let mut methods = Vec::with_capacity(data.methods.len());
    for method in &tree[data.methods] {
        match method {
            s::MethodItem::Signature(signature) => {
                let name = method_name(module, signature.name, source, binding, symbols)?;
                methods.push(h::MethodItem::Signature(resolve_signature(
                    module,
                    signature,
                    name,
                    ModuleSyntax { source, tree },
                    scope,
                    symbols,
                )?));
            }
            s::MethodItem::Clause(clause) => {
                let name = method_name(module, clause.name, source, binding, symbols)?;
                let clauses = resolve_clauses(
                    module,
                    clause,
                    name,
                    ModuleSyntax { source, tree },
                    ModuleScope { scope, values },
                    Some(binding),
                    ResolutionIds { symbols, sites },
                )?;
                methods.extend(clauses.into_iter().map(h::MethodItem::Clause));
            }
            // An example is resolved after the type, as the module's.
            s::MethodItem::Expect(_) => {}
            s::MethodItem::Error(_) => unreachable!("a module that did not parse is not loaded"),
        }
    }
    Ok(h::DataDecl {
        span: data.span,
        name: binding.canonical,
        parameters,
        constructors,
        wrapper,
        methods,
    })
}

fn resolve_signature(
    module: ModuleId,
    signature: &s::SignatureDecl,
    name: Symbol,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Interface,
    symbols: &mut Symbols,
) -> Result<h::SignatureDecl, PassError> {
    Ok(h::SignatureDecl {
        span: signature.span,
        name,
        spelling: symbols.intern(signature.name.text(source)),
        parameters: tree[signature.parameters]
            .iter()
            .map(|&ty| resolve_type(module, ty, ModuleSyntax { source, tree }, scope, symbols))
            .collect::<Result<_, _>>()?,
        result: resolve_type(
            module,
            signature.result,
            ModuleSyntax { source, tree },
            scope,
            symbols,
        )?,
        result_span: Some(tree[signature.result].span()),
        constraints: tree[signature.constraints]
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

fn resolve_constraint(
    module: ModuleId,
    constraint: &s::Constraint,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Interface,
    symbols: &mut Symbols,
) -> Result<h::Constraint, PassError> {
    Ok(match constraint {
        s::Constraint::Member {
            variable,
            member,
            parameters,
            result,
            ..
        } => h::Constraint::Member {
            variable: symbols.intern(variable.text(source)),
            member: symbols.intern(member.text(source)),
            ty: h::Type::Function(
                tree[*parameters]
                    .iter()
                    .map(|&ty| {
                        written_type(module, ty, ModuleSyntax { source, tree }, scope, symbols)
                    })
                    .collect::<Result<_, _>>()?,
                Box::new(written_type(
                    module,
                    *result,
                    ModuleSyntax { source, tree },
                    scope,
                    symbols,
                )?),
            ),
            through: None,
        },
        s::Constraint::Alias {
            span,
            name,
            arguments,
        } => {
            let spelling = symbols.intern(name.text(source));
            let binding = scope.types.get(&spelling).ok_or_else(|| {
                error(
                    module,
                    *span,
                    format!("unknown constraint alias `{}`", name.text(source)),
                )
            })?;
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

/// A type written anywhere but a function's own signature, which says
/// what it is in full: `_` leaves a signature's rest to its clauses, and
/// nothing else has clauses to leave it to.
fn written_type(
    module: ModuleId,
    ty: s::TypeId,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    scope: &Interface,
    symbols: &mut Symbols,
) -> Result<h::Type, PassError> {
    if let Some(span) = hole(tree, ty) {
        return Err(
            error(module, span, "`_` cannot stand for a type here").note(
                "`_` is allowed only in a function's signature, where the clauses decide the type",
            ),
        );
    }
    resolve_type(module, ty, ModuleSyntax { source, tree }, scope, symbols)
}

/// Where `ty` writes `_`, if it does.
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
    scope: &Interface,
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
                    Err(error(module, span, "a type variable cannot take arguments"))
                }
            } else {
                scope
                    .types
                    .get(&spelling)
                    .map(|binding| h::Type::Named(binding.canonical, arguments))
                    .ok_or_else(|| {
                        error(
                            module,
                            span,
                            format!("unknown type `{}`", name.text(source)),
                        )
                    })
            }
        }
        s::Type::Function {
            parameters, result, ..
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
        } => Ok(h::Type::Variants(
            tree[constructors]
                .iter()
                .map(|constructor| {
                    Ok(h::ConstructorDecl {
                        name: symbols.intern(constructor.name.text(source)),
                        fields: tree[constructor.fields]
                            .iter()
                            .map(|&field| {
                                resolve_type(
                                    module,
                                    field,
                                    ModuleSyntax { source, tree },
                                    scope,
                                    symbols,
                                )
                            })
                            .collect::<Result<_, _>>()?,
                    })
                })
                .collect::<Result<_, PassError>>()?,
            open,
        )),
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
            if let Some(written) = twice(tree[fields].iter().map(|field| field.name), source) {
                return Err(repeated(module, written.0, written.text(source)));
            }
            resolved.sort_by_key(|(name, _)| *name);
            Ok(h::Type::Record(resolved, open))
        }
        s::Type::Hole { .. } => Ok(h::Type::Hole),
    }
}

/// A clause, or, where its head names a sum by its own name, `Bot(bot)`,
/// one copy of it for each of that sum's constructors, in the order they are
/// declared. That name stands for the constructor each copy matches, in its
/// head and wherever its body or guard applies it, so `Bot(next)` puts back
/// the constructor that was taken apart. Each copy is resolved, and so
/// typed, apart: its payload has the one type its constructor carries, and
/// no type for the union of them is ever needed.
fn resolve_clauses(
    module: ModuleId,
    clause: &s::Clause,
    name: Symbol,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    ModuleScope { scope, values }: ModuleScope<'_>,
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
            ModuleScope { scope, values },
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
    // Each copy binds as many fields as the clause names, so every
    // constructor has to carry that many: one carrying fewer has nothing to
    // bind somewhere, and one carrying more has a field the clause never
    // named.
    if let Some(&(constructor, carried)) = variants.iter().find(|(_, carried)| *carried != bound) {
        let constructor = symbols.spelling(constructor).to_owned();
        return Err(error(
            module,
            span,
            format!(
                "`{constructor}` carries {carried} field{}, so `{shown}` binding {bound} cannot \
                 stand for it",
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
                ModuleScope { scope, values },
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

/// The sum `spelling` names, where that word may stand for its
/// constructors: a type with visible constructors, which no constructor in
/// scope is also spelled as. A word naming a constructor means that
/// constructor, as a wrapper's own name does.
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

/// Every place in `pattern` a sum's name stands for its constructors, at
/// any depth, with how many fields it binds there.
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

/// The names `pattern` binds, as written.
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

/// Where `pattern` names a whole value it also takes apart, if anywhere.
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

/// One clause, where `standing` is the sum's name its head takes apart and
/// the constructor that name stands for in this copy of it.
fn resolve_clause(
    module: ModuleId,
    clause: &s::Clause,
    name: Symbol,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    ModuleScope { scope, values }: ModuleScope<'_>,
    ClauseScope { methods, standing }: ClauseScope<'_>,
    ResolutionIds { symbols, sites }: ResolutionIds<'_>,
) -> Result<h::Clause, PassError> {
    let mut resolver = ClauseResolver {
        module,
        source,
        tree,
        scope,
        values,
        methods,
        standing,
        symbols,
        sites,
        locals: HashMap::default(),
        next_local: 0,
        alternative: None,
        shadowing: None,
        compared: Some(Vec::new()),
        choosing: false,
        matching: false,
        hidden: HashSet::default(),
        tested: Vec::new(),
        hidden_in_arguments: Vec::new(),
        conditional: 0,
        binding: false,
        nested: 0,
        rebound: Vec::new(),
        read: HashSet::default(),
    };
    let patterns = tree[clause.patterns]
        .iter()
        .map(|&pattern| resolver.pattern(pattern))
        .collect::<Result<_, _>>()?;
    let compared = resolver.compared.take().unwrap_or_default();
    // What the guard's tests bind is seen by the body.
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
        // Up to its answer, as a block's answer is where it ends.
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

/// A clause's guard with the equalities its head asks first: a name bound
/// twice there matches only values equal by their type's `equals`, as
/// `doubled([a, a])` reads, and `==name` only a value equal to the name.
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

/// Each local asked equal to its value, joined by `&`, if any is.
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

/// A value a pattern asks equal to what it matched: the name's value, the
/// local the matched value is bound as, and where.
struct Compared {
    value: h::Expr,
    local: h::LocalId,
    span: s::Span,
}

struct Rebinding {
    local: h::LocalId,
    span: s::Span,
    name: Symbol,
    nested: bool,
}

struct ClauseResolver<'a> {
    module: ModuleId,
    source: &'a str,
    /// The expressions and patterns of the module the clause is in.
    tree: &'a s::Tree,
    scope: &'a Interface,
    values: &'a Values,
    methods: Option<&'a TypeBinding>,
    /// In one copy of a clause whose head takes a sum apart by its own name,
    /// that name, and the constructor it stands for in this copy.
    standing: Option<ConstructorSubstitution>,
    symbols: &'a mut Symbols,
    /// Identities for every HIR occurrence in the program.
    sites: &'a mut h::Sites,
    locals: HashMap<Symbol, h::LocalId>,
    next_local: u32,
    /// Inside an alternative of an `|` after its first, the locals the first
    /// bound, which a name bound again here is, rather than a new one.
    alternative: Option<HashMap<Symbol, h::LocalId>>,
    /// While a binding's pattern is resolved, the names it has bound so
    /// far: a binding may shadow a name already in scope, though not one it
    /// binds itself.
    shadowing: Option<HashSet<Symbol>>,
    /// Whether a pattern binding where it matched is being resolved, a
    /// test's, an arm's or a `for`'s element: its names in scope are bound
    /// again as by `=`, though a lambda's shadow the body's around it, and
    /// in a test one written twice asks its parts equal.
    matching: bool,
    /// Names out of sight here, bound by a test not known to have held:
    /// what a use of one is told.
    hidden: HashSet<Symbol>,
    /// Each name a test hid, in the order it was hidden.
    tested: Vec<Symbol>,
    /// The names a test in an earlier part of a call being read hid, its
    /// receiver or an argument before: what a use of one is told besides.
    hidden_in_arguments: Vec<Symbol>,
    /// While a clause's head or a test's pattern is resolved, each
    /// `==name` in it, and in a head each name bound again, outside any
    /// `|`. Elsewhere, a pattern compares nothing.
    compared: Option<Vec<Compared>>,
    /// Whether an alternative of an `|` pattern is being resolved.
    choosing: bool,
    /// How deep in what may not be worked out, a condition or the right of
    /// `&` or `|`, resolution is: where an assignment is refused.
    conditional: u32,
    /// Whether a binding's pattern, `pattern = value`, is being resolved.
    binding: bool,
    /// How many branches, arms, blocks and lambdas around here resolution
    /// is inside.
    nested: u32,
    /// Each local a binding bound a name in scope again as, where, the
    /// name, and whether in a branch: each must be read, or it binds for
    /// nothing.
    rebound: Vec<Rebinding>,
    /// Every local some name was read as.
    read: HashSet<h::LocalId>,
}

impl ClauseResolver<'_> {
    /// Mark what was bound since `before`, by a test, as out of sight from
    /// here on.
    fn hide(&mut self, before: &HashMap<Symbol, h::LocalId>) {
        for (name, local) in &self.locals {
            if before.get(name) != Some(local) {
                self.hidden.insert(*name);
                self.tested.push(*name);
            }
        }
    }

    /// A condition whose tests bind into the current scope: those of a
    /// test, along a chain of `&` those of each part, and of an `|` the
    /// names both sides bind. Anything else binds for nothing outside it.
    fn condition(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        self.conditional += 1;
        let resolved = self.resolve_condition(expression);
        self.conditional -= 1;
        resolved
    }

    /// [`Self::condition`], within it.
    fn resolve_condition(&mut self, id: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        let expression = &tree[id];
        let kind = match expression.kind {
            // In parentheses, a condition binds as it would without them.
            s::ExprKind::Paren(inner) => {
                let mut resolved = self.resolve_condition(inner)?;
                resolved.span = expression.span;
                return Ok(resolved);
            }
            // A test, each `==name` in its pattern asked after it matches.
            s::ExprKind::Is(tested, pattern) => {
                self.part_compared(pattern, tree[tested].span.text(self.source))?;
                let value = self.expr(tested)?;
                let outer = std::mem::replace(&mut self.matching, true);
                let comparing = self.compared.replace(Vec::new());
                self.shadowing = Some(HashSet::default());
                let pattern = self.pattern(pattern);
                self.shadowing = None;
                self.matching = outer;
                let compared = std::mem::replace(&mut self.compared, comparing);
                let tested = h::ExprKind::Is(Box::new(value), pattern?);
                let tested = self.sites.expr(expression.span, tested);
                let compared = compared.unwrap_or_default();
                let Some(comparisons) = equalities(compared, self.sites) else {
                    return Ok(tested);
                };
                h::ExprKind::Binary(s::BinaryOp::And, Box::new(tested), Box::new(comparisons))
            }
            s::ExprKind::Binary {
                op: s::BinaryOp::And,
                left,
                right,
            } => h::ExprKind::Binary(
                s::BinaryOp::And,
                Box::new(self.condition(left)?),
                Box::new(self.condition(right)?),
            ),
            s::ExprKind::Binary {
                op: s::BinaryOp::Or,
                left,
                right,
            } => {
                let (left, right) = self.either(left, right)?;
                h::ExprKind::Binary(s::BinaryOp::Or, Box::new(left), Box::new(right))
            }
            _ => return self.expr(id),
        };
        Ok(self.sites.expr(expression.span, kind))
    }

    /// One arm: what its pattern binds, as a test's does, seen by its guard
    /// and its body, and nowhere after the arm.
    fn arm(&mut self, arm: s::Arm) -> Result<h::Arm, PassError> {
        self.part_compared(arm.pattern, "value")?;
        let before = self.locals.clone();
        let outer = std::mem::replace(&mut self.matching, true);
        let comparing = self.compared.replace(Vec::new());
        self.shadowing = Some(HashSet::default());
        let pattern = self.pattern(arm.pattern);
        self.shadowing = None;
        self.matching = outer;
        let compared = std::mem::replace(&mut self.compared, comparing).unwrap_or_default();
        let resolved = pattern.and_then(|pattern| {
            let written = arm.guard.map(|guard| self.condition(guard)).transpose()?;
            let guard = prepend_equalities(compared, written, self.sites);
            self.nested += 1;
            let body = self.expr(arm.body);
            self.nested -= 1;
            let body = body?;
            Ok(h::Arm {
                pattern,
                guard,
                body,
            })
        });
        self.hide(&before);
        self.locals = before;
        resolved
    }

    /// Refuse `==name` as a test's or an arm's whole pattern: it compares a
    /// part, and the whole value is compared with `==` between values.
    fn part_compared(&self, pattern: s::PatternId, value: &str) -> Result<(), PassError> {
        let s::Pattern::Equal { span, name } = self.tree[self.tree.bare_pattern(pattern)] else {
            return Ok(());
        };
        let shown = name.text(self.source);
        Err(error(
            self.module,
            span,
            format!("`=={shown}` compares a part of a pattern, not the whole value"),
        )
        .help(format!(
            "to compare the whole value, write `==` between values: `{value} == {shown}`"
        )))
    }

    /// `name = …` where `name` is in scope: a new local the name is on the
    /// lines below, to the end of its block, at whatever type it is given.
    fn assign(&mut self, name: s::Name, spelling: Symbol) -> Result<h::Pattern, PassError> {
        let shown = name.text(self.source);
        if self.conditional > 0 {
            return Err(error(
                self.module,
                name.0,
                format!("`{shown}` is assigned where it may not be worked out"),
            )
            .label("in a condition, or the right of `&` or `|`")
            .help("assign it on a line of its own, before or after"));
        }
        self.rebind(name, spelling)
    }

    /// `name` in a pattern where it is in scope, a binding's or a test's: a
    /// new local the name is from here on, where the pattern matched, to the
    /// end of its block.
    fn rebind(&mut self, name: s::Name, spelling: Symbol) -> Result<h::Pattern, PassError> {
        let shown = name.text(self.source);
        if let Some(bound) = self.shadowing.as_mut()
            && !bound.insert(spelling)
        {
            return Err(error(
                self.module,
                name.0,
                format!("local `{shown}` is bound more than once"),
            ));
        }
        let local = self.fresh_local();
        self.locals.insert(spelling, local);
        if self.binding {
            self.rebound.push(Rebinding {
                local,
                span: name.0,
                name: spelling,
                nested: self.nested > 0,
            });
        }
        Ok(h::Pattern::Bind(local))
    }

    /// Refuse a binding that bound a name again and that nothing read: the
    /// name is seen only to the end of its block, so a branch's binding of
    /// one is gone after the branch.
    fn all_read(&self) -> Result<(), PassError> {
        let Some(&Rebinding {
            span, name, nested, ..
        }) = self
            .rebound
            .iter()
            .find(|binding| !self.read.contains(&binding.local))
        else {
            return Ok(());
        };
        let shown = self.symbols.text(name);
        let help = if nested {
            format!(
                "a name bound again is seen to the end of its block, so this binding is gone after \
                 the branch, arm or lambda it stands in; to keep what a branch decides, bind the \
                 branch: `{shown} = if … then … else {shown}`"
            )
        } else {
            "read what it binds, or leave the binding out".to_owned()
        };
        Err(error(
            self.module,
            span,
            format!("`{shown}` is bound again here and nothing reads it"),
        )
        .label("bound for nothing")
        .help(help))
    }

    const fn fresh_local(&mut self) -> h::LocalId {
        let local = h::LocalId(self.next_local);
        self.next_local = self
            .next_local
            .checked_add(1)
            .expect("fewer than 2^32 locals");
        local
    }

    /// A call's parts in order, a method's receiver first. What a test in
    /// one binds is seen by none of the others, and a use there of a name
    /// it hid is told that a call's arguments are no `&`.
    fn parts(
        &mut self,
        parts: impl IntoIterator<Item = s::ExprId>,
    ) -> Result<Vec<h::Expr>, PassError> {
        let outer = self.hidden_in_arguments.len();
        let mut resolved = Vec::new();
        let mut read = Ok(());
        for part in parts {
            let mark = self.tested.len();
            match self.expr(part) {
                Ok(part) => resolved.push(part),
                Err(error) => {
                    read = Err(error);
                    break;
                }
            }
            self.hidden_in_arguments
                .extend_from_slice(&self.tested[mark..]);
        }
        self.hidden_in_arguments.truncate(outer);
        read.map(|()| resolved)
    }

    /// The two sides of an `|`, the right binding as the same locals the
    /// names the left bound. A name both bind is seen past the `|`, where
    /// one side or the other held; one only a side binds is hidden.
    fn either(
        &mut self,
        left: s::ExprId,
        right: s::ExprId,
    ) -> Result<(h::Expr, h::Expr), PassError> {
        let before = self.locals.clone();
        let left = self.condition(left)?;
        let after_left = std::mem::replace(&mut self.locals, before.clone());
        let first = after_left
            .iter()
            .filter(|(name, local)| before.get(*name) != Some(*local))
            .map(|(&name, &local)| (name, local))
            .collect();
        let outer = self.alternative.replace(first);
        let right = self.condition(right);
        let first = std::mem::replace(&mut self.alternative, outer).unwrap_or_default();
        let right = right?;
        let after_right = std::mem::replace(&mut self.locals, before.clone());
        for (name, local) in after_left.iter().chain(&after_right) {
            if before.get(name) == Some(local) {
                continue;
            }
            if first.get(name) == Some(local) && after_right.get(name) == Some(local) {
                self.locals.insert(*name, *local);
            } else {
                self.hidden.insert(*name);
                self.tested.push(*name);
            }
        }
        Ok((left, right))
    }

    /// A clause's body: a block's lines, or one expression, its answer.
    fn clause_body(&mut self, body: s::ExprId) -> Result<h::Body, PassError> {
        let tree = self.tree;
        match tree[body].kind {
            s::ExprKind::Block(lines) => self.lines(&tree[lines], None),
            _ => Ok(h::Body {
                bindings: Vec::new(),
                result: self.expr(body)?,
            }),
        }
    }

    /// A block's lines: those before its first leaving line bindings in
    /// order, then that line holding the lines after it, or else the last
    /// line, its answer where it is a value. Each binding's value reads the
    /// names as they were, and what follows reads the ones it binds, a name
    /// it rebinds shadowing the one before to the block's end. A value on
    /// a line of its own binds `_`, or `{}` where it goes on with nothing;
    /// lines ending in no value answer `{}`, written at the last line, or
    /// at `nothing`'s span where there are no lines at all.
    fn lines(
        &mut self,
        lines: &[s::Statement],
        nothing: Option<s::Span>,
    ) -> Result<h::Body, PassError> {
        let tree = self.tree;
        let early_return_index = lines.iter().position(|line| line.is_early_return());
        let (bound, tail) = match (early_return_index, lines.split_last()) {
            (Some(early_return_index), _) => (&lines[..early_return_index], None),
            (None, Some((&s::Statement::Value(tail), before))) => (before, Some(tail)),
            (None, _) => (lines, None),
        };
        let mut bindings = Vec::with_capacity(bound.len());
        for &line in bound {
            let (pattern, value) = match line {
                s::Statement::Binding { pattern, value } => (Some(pattern), value),
                s::Statement::Value(value) => (None, value),
                s::Statement::Else { .. } | s::Statement::If { .. } => {
                    unreachable!("the lines before the first leaving one")
                }
            };
            let resolved = self.expr(value)?;
            self.shadowing = Some(HashSet::default());
            self.binding = true;
            let pattern = match pattern {
                Some(pattern) => self.total_pattern(pattern),
                None if tree.is_unit_valued(value) => self.pattern_written(&s::Pattern::Record {
                    span: tree[value].span,
                    fields: s::Run::empty(),
                    open: false,
                }),
                None => self.pattern_written(&s::Pattern::Wild(tree[value].span)),
            };
            self.binding = false;
            self.shadowing = None;
            bindings.push(h::Binding {
                pattern: pattern?,
                value: resolved,
            });
        }
        let result = match (early_return_index, tail) {
            (Some(early_return_index), _) => self.resolve_early_return(
                lines[early_return_index],
                &lines[early_return_index + 1..],
            )?,
            (None, Some(tail)) => self.expr(tail)?,
            (None, None) => {
                // The whole of the line it answers after, a binding's
                // pattern too, where a mismatch is told.
                let span = match lines.last() {
                    Some(&s::Statement::Binding { pattern, value }) => {
                        tree[pattern].span().through(tree[value].span)
                    }
                    _ => nothing.unwrap_or_default(),
                };
                h::Expr {
                    site: self.sites.fresh(),
                    span,
                    kind: h::ExprKind::Record(Vec::new()),
                }
            }
        };
        Ok(h::Body { bindings, result })
    }

    /// A leaving line, holding `rest`, the lines after it: an `if`. An
    /// `else` line's lines go on where its condition holds, seeing what it
    /// bound, and its leave where it fails; an `if` line's leave, seeing
    /// what its condition bound, where it holds, and its lines where it
    /// fails. It is written from the line to the answer of the lines after
    /// it, or the line alone where none come after.
    fn resolve_early_return(
        &mut self,
        line: s::Statement,
        rest: &[s::Statement],
    ) -> Result<h::Expr, PassError> {
        let (s::Statement::Else {
            span,
            condition,
            early_return,
        }
        | s::Statement::If {
            span,
            condition,
            early_return,
        }) = line
        else {
            unreachable!("a leaving line")
        };
        let before = self.locals.clone();
        let condition = self.condition(condition);
        let (kind, whole) = if let s::Statement::Else { .. } = line {
            let yes = condition.and_then(|condition| {
                let body = self.lines(rest, Some(span))?;
                let whole = span.through(body.result.span);
                let block = self.sites.expr(whole, h::ExprKind::Block(Box::new(body)));
                Ok((condition, block, whole))
            });
            self.hide(&before);
            self.locals.clone_from(&before);
            let (condition, yes, whole) = yes?;
            let otherwise = self.expr(early_return)?;
            let kind = h::ExprKind::If(Box::new(condition), Box::new(yes), Box::new(otherwise));
            (kind, whole)
        } else {
            let returned =
                condition.and_then(|condition| Ok((condition, self.expr(early_return)?)));
            self.hide(&before);
            self.locals.clone_from(&before);
            let (condition, returned) = returned?;
            let body = self.lines(rest, Some(span))?;
            let whole = span.through(body.result.span);
            let rest = self.sites.expr(whole, h::ExprKind::Block(Box::new(body)));
            let kind = h::ExprKind::If(Box::new(condition), Box::new(returned), Box::new(rest));
            (kind, whole)
        };
        self.locals.clone_from(&before);
        Ok(h::Expr {
            site: self.sites.fresh(),
            span: whole,
            kind,
        })
    }

    /// A lambda of the parameters `parameters` resolves, which are its own
    /// names, shadowing any around it of the same spelling, and `body`.
    fn lambda(
        &mut self,
        parameters: impl FnOnce(&mut Self) -> Result<Vec<h::Pattern>, PassError>,
        body: s::ExprId,
    ) -> Result<h::ExprKind, PassError> {
        let saved = std::mem::take(&mut self.locals);
        let patterns = parameters(self);
        let bound = std::mem::replace(&mut self.locals, saved.clone());
        self.locals.extend(bound);
        self.nested += 1;
        let body = patterns.and_then(|patterns| Ok((patterns, self.expr(body)?)));
        self.nested -= 1;
        self.locals = saved;
        let (patterns, body) = body?;
        Ok(h::ExprKind::Lambda(patterns, Box::new(body)))
    }

    /// Either alternative, each binding the same names, which are the same
    /// locals in every one of them.
    fn alternatives(
        &mut self,
        span: s::Span,
        alternatives: &[s::PatternId],
    ) -> Result<h::Pattern, PassError> {
        let before = self.locals.clone();
        let newly = |locals: &HashMap<Symbol, h::LocalId>| -> HashMap<Symbol, h::LocalId> {
            locals
                .iter()
                .filter(|(name, local)| before.get(*name) != Some(*local))
                .map(|(&name, &local)| (name, local))
                .collect()
        };
        // A name bound twice, or `==name`, asks an equality of the whole
        // clause, which an alternative not holding it could not answer.
        let choosing = std::mem::replace(&mut self.choosing, true);
        let first = self.pattern(alternatives[0])?;
        let bound = newly(&self.locals);
        let outer = self.alternative.replace(bound.clone());
        let mut resolved = vec![first];
        for &alternative in &alternatives[1..] {
            let after_first = std::mem::replace(&mut self.locals, before.clone());
            let pattern = self.pattern(alternative)?;
            let these = newly(&self.locals);
            if let Some(name) = bound
                .keys()
                .chain(these.keys())
                .find(|name| bound.get(name) != these.get(name))
            {
                let name = self.symbols.text(*name);
                let message =
                    format!("`{name}` is bound by some alternatives of this `|` and not others");
                if let Some(error) = self.unbracketed(alternatives, name, &message) {
                    return Err(error);
                }
                return Err(error(self.module, span, message));
            }
            self.locals = after_first;
            resolved.push(pattern);
        }
        self.alternative = outer;
        self.choosing = choosing;
        Ok(h::Pattern::Or(resolved))
    }

    /// Where one of `alternatives` binds `name` to a pattern, `name is P`,
    /// and the others bind just what `P` does, they were meant inside it:
    /// `turn is 'L' | 'R'` is `(turn is 'L') | 'R'`, as `is` binds tighter
    /// than `|`. The refusal points there, and shows the brackets.
    fn unbracketed(
        &self,
        alternatives: &[s::PatternId],
        name: &str,
        message: &str,
    ) -> Option<PassError> {
        let tree = self.tree;
        let (at, span, inner) =
            alternatives
                .iter()
                .enumerate()
                .find_map(|(at, &alternative)| match tree[alternative] {
                    s::Pattern::As {
                        span,
                        name: bound,
                        pattern,
                    } if bound.text(self.source) == name => Some((at, span, pattern)),
                    _ => None,
                })?;
        let written = ModuleSyntax {
            source: self.source,
            tree,
        };
        let inside = names_bound(written, inner);
        let others = alternatives
            .iter()
            .enumerate()
            .filter(|&(other, _)| other != at);
        if others
            .clone()
            .any(|(_, &other)| names_bound(written, other) != inside)
        {
            return None;
        }
        let shown = |pattern: s::PatternId| tree[pattern].span().text(self.source).to_owned();
        let bracketed: Vec<String> = alternatives
            .iter()
            .enumerate()
            .map(|(other, &pattern)| {
                if other == at {
                    shown(inner)
                } else {
                    shown(pattern)
                }
            })
            .collect();
        Some(
            error(self.module, span, message)
                .label(format!("this binds `{name}` to `{}` alone", shown(inner)))
                .help(format!(
                    "to bind `{name}` to any of them, bracket the alternatives: `{name} is ({})`",
                    bracketed.join(" | ")
                )),
        )
    }

    /// A pattern that must match whatever it is handed, a binding's or a
    /// lambda's, which no `|` may choose within.
    fn total_pattern(&mut self, pattern: s::PatternId) -> Result<h::Pattern, PassError> {
        if let Some(span) = named_whole(self.tree, pattern) {
            return Err(error(
                self.module,
                span,
                "this binding names the value and takes it apart at once",
            )
            .help("bind the name on its own line, then take that name apart on the next"));
        }
        let resolved = self.pattern(pattern)?;
        if resolved.has_alternatives() {
            return Err(error(
                self.module,
                self.tree[pattern].span(),
                "a binding's pattern cannot choose: an `|` stands among a clause's parameters or in a test",
            )
            .help("test the value: `value is (A(x) | B(x)) else return …`"));
        }
        Ok(resolved)
    }

    fn pattern(&mut self, pattern: s::PatternId) -> Result<h::Pattern, PassError> {
        let tree = self.tree;
        self.pattern_written(&tree[pattern])
    }

    /// [`Self::pattern`], of the pattern itself.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each pattern, saying what it binds and matches"
    )]
    fn pattern_written(&mut self, pattern: &s::Pattern) -> Result<h::Pattern, PassError> {
        let tree = self.tree;
        match pattern {
            s::Pattern::Wild(_) => Ok(h::Pattern::Wild),
            s::Pattern::Bind(name) => {
                let spelling = self.symbols.intern(name.text(self.source));
                // A binding's pattern or a test's binds a name already in
                // scope again, where it matched; a clause's head binding
                // one twice is looked after below.
                if let Some(bound) = &self.shadowing
                    && !bound.contains(&spelling)
                    && self.locals.contains_key(&spelling)
                    && !self
                        .alternative
                        .as_ref()
                        .is_some_and(|first| first.contains_key(&spelling))
                {
                    if self.matching {
                        return self.rebind(*name, spelling);
                    }
                    return self.assign(*name, spelling);
                }
                // An alternative after the first binds the names the first did.
                let alternate = self
                    .alternative
                    .as_ref()
                    .is_some_and(|first| first.contains_key(&spelling));
                let again_here = match &mut self.shadowing {
                    Some(bound) => !bound.insert(spelling) && !alternate,
                    None => self.locals.contains_key(&spelling),
                };
                // In a clause's head or a test, a name bound again is a fresh
                // local asked equal to the first; what reads it reads the
                // first.
                if again_here
                    && (self.matching || self.shadowing.is_none())
                    && !self.choosing
                    && self.compared.is_some()
                    && let Some(first) = self.locals.get(&spelling).copied()
                {
                    let first = self.sites.expr(name.0, h::ExprKind::Local(first));
                    let again = h::LocalId(self.next_local);
                    self.next_local = self
                        .next_local
                        .checked_add(1)
                        .expect("fewer than 2^32 locals");
                    if let Some(compared) = self.compared.as_mut() {
                        compared.push(Compared {
                            value: first,
                            local: again,
                            span: name.0,
                        });
                    }
                    return Ok(h::Pattern::Bind(again));
                }
                if again_here && !self.choosing {
                    let shown = name.text(self.source);
                    return Err(error(
                        self.module,
                        name.0,
                        format!("`{shown}` is written twice in a pattern that cannot fail"),
                    )
                    .label("written again here")
                    .help("a name written twice asks its parts equal, which only a clause's head or a test may ask: give each part a name of its own"));
                }
                if again_here {
                    let shown = name.text(self.source);
                    return Err(error(
                        self.module,
                        name.0,
                        format!("`{shown}` is written twice in an alternative of an `|`"),
                    )
                    .label("written again here")
                    .help("a name written twice asks its parts equal, which an alternative cannot ask of the whole clause: compare in a guard"));
                }
                let again = self
                    .alternative
                    .as_ref()
                    .and_then(|first| first.get(&spelling).copied());
                let local = again.unwrap_or_else(|| {
                    let local = h::LocalId(self.next_local);
                    self.next_local = self
                        .next_local
                        .checked_add(1)
                        .expect("fewer than 2^32 locals");
                    local
                });
                self.locals.insert(spelling, local);
                Ok(h::Pattern::Bind(local))
            }
            s::Pattern::Constructor {
                span,
                qualifier,
                name,
                fields,
            } => {
                let spelling = self.symbols.intern(name.text(self.source));
                let fields = tree[*fields]
                    .iter()
                    .map(|&field| self.pattern(field))
                    .collect::<Result<_, _>>()?;
                if let Some(qualifier) = qualifier {
                    let constructor = self.qualified(*qualifier, *name)?;
                    return Ok(h::Pattern::Constructor(constructor, fields));
                }
                if let Some(ConstructorSubstitution { sum, constructor }) = self.standing
                    && sum == spelling
                {
                    return Ok(h::Pattern::Constructor(constructor, fields));
                }
                // Anywhere else, a pattern must always match, and a sum's
                // name matches one constructor at a time.
                if !fields.is_empty() && standing_sum(self.scope, spelling).is_some() {
                    let shown = name.text(self.source);
                    return Err(error(
                        self.module,
                        *span,
                        format!(
                            "`{shown}(…)` stands for each of `{shown}`'s constructors only \
                             among a clause's parameters"
                        ),
                    )
                    .help("take the value apart in a clause of its own"));
                }
                // A word no visible declaration claims is a structural tag;
                // one some declaration claims is its position's to decide.
                Ok(match self.scope.constructors.get(&spelling) {
                    Some(candidates) => h::Pattern::Dual(self.dual(spelling, candidates), fields),
                    None if capitalised(name.text(self.source)) => {
                        h::Pattern::Tag(spelling, fields)
                    }
                    None => {
                        return Err(error(
                            self.module,
                            *span,
                            format!("unknown constructor `{}`", name.text(self.source)),
                        ));
                    }
                })
            }
            s::Pattern::Number {
                numeral, negative, ..
            } => Ok(h::Pattern::Number {
                magnitude: literal::magnitude(*numeral, self.source)
                    .expect("literals were validated while parsing"),
                sign: (*negative).into(),
                notation: (numeral.kind == s::NumeralKind::Character).into(),
            }),
            s::Pattern::Range { start, end, .. } => {
                let bound = |bound: &Option<s::Bound>| {
                    bound.map(|bound| h::Bound {
                        magnitude: literal::magnitude(bound.numeral, self.source)
                            .expect("literals were validated while parsing"),
                        sign: bound.negative.into(),
                        notation: (bound.numeral.kind == s::NumeralKind::Character).into(),
                    })
                };
                Ok(h::Pattern::Range(bound(start), bound(end)))
            }
            s::Pattern::List { elements, rest, .. } => Ok(h::Pattern::List(
                tree[*elements]
                    .iter()
                    .map(|&element| self.pattern(element))
                    .collect::<Result<_, _>>()?,
                rest.map(|rest| self.pattern(rest).map(Box::new))
                    .transpose()?,
            )),
            s::Pattern::Ending { front, last, .. } => Ok(h::Pattern::Ending(
                Box::new(self.pattern(*front)?),
                tree[*last]
                    .iter()
                    .map(|&element| self.pattern(element))
                    .collect::<Result<_, _>>()?,
            )),
            s::Pattern::String { parts, .. } => Ok(h::Pattern::String(
                tree[*parts]
                    .iter()
                    .flat_map(|span| {
                        literal::decode_text(span.text(self.source))
                            .expect("literals were validated while parsing")
                            .into_owned()
                            .into_bytes()
                    })
                    .collect(),
            )),
            s::Pattern::Tuple { members, .. } => Ok(h::Pattern::Tuple(
                tree[*members]
                    .iter()
                    .map(|&member| self.pattern(member))
                    .collect::<Result<_, _>>()?,
            )),
            s::Pattern::Record { fields, open, .. } => {
                let mut resolved = tree[*fields]
                    .iter()
                    .map(|field| {
                        Ok((
                            self.symbols.intern(field.name.text(self.source)),
                            self.pattern(field.pattern)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, PassError>>()?;
                if let Some(written) =
                    twice(tree[*fields].iter().map(|field| field.name), self.source)
                {
                    return Err(repeated(self.module, written.0, written.text(self.source)));
                }
                resolved.sort_by_key(|(name, _)| *name);
                Ok(h::Pattern::Record(resolved, *open))
            }
            s::Pattern::Or { span, alternatives } => self.alternatives(*span, &tree[*alternatives]),
            s::Pattern::Equal { span, name } => {
                let shown = span.text(self.source);
                if self.choosing {
                    return Err(error(
                        self.module,
                        *span,
                        format!("`{shown}` compares outside any `|`, which an alternative not holding it could not answer"),
                    )
                    .help("test each alternative on its own, joined by `|`: `r is Ok(==n) | r is Err(_)`"));
                }
                if self.compared.is_none() {
                    return Err(error(
                        self.module,
                        *span,
                        format!("`{shown}` compares only in a clause's head or a test"),
                    )
                    .help("a binding's pattern cannot fail: test the value with `value is pattern else return …`"));
                }
                // Within its own pattern, a name asks equality by being
                // written again.
                let spelling = self.symbols.intern(name.text(self.source));
                let own = self
                    .shadowing
                    .as_ref()
                    .is_none_or(|bound| bound.contains(&spelling));
                if own && self.locals.contains_key(&spelling) {
                    let written = name.text(self.source);
                    return Err(error(
                        self.module,
                        *span,
                        format!("`{shown}` compares with a name from outside its pattern, and this pattern binds `{written}`"),
                    )
                    .help(format!("to ask two of its parts equal, write `{written}` again in place of `{shown}`")));
                }
                let value = self.written(&s::Expr {
                    span: name.0,
                    kind: s::ExprKind::Name(*name),
                })?;
                let local = h::LocalId(self.next_local);
                self.next_local = self
                    .next_local
                    .checked_add(1)
                    .expect("fewer than 2^32 locals");
                if let Some(compared) = self.compared.as_mut() {
                    compared.push(Compared {
                        value,
                        local,
                        span: *span,
                    });
                }
                Ok(h::Pattern::Bind(local))
            }
            s::Pattern::Paren { pattern, .. } => self.pattern(*pattern),
            s::Pattern::As { name, pattern, .. } => {
                let h::Pattern::Bind(local) = self.pattern_written(&s::Pattern::Bind(*name))?
                else {
                    unreachable!("a name binds a local")
                };
                Ok(h::Pattern::As(local, Box::new(self.pattern(*pattern)?)))
            }
        }
    }

    fn expr(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        // A value in parentheses is the value, written where they are.
        if let s::ExprKind::Paren(inner) = tree[expression].kind {
            let mut grouped = self.expr(inner)?;
            grouped.span = tree[expression].span;
            return Ok(grouped);
        }
        // Alone, a test binds for nothing after it.
        if let s::ExprKind::Is(..) = tree[expression].kind {
            let before = self.locals.clone();
            let tested = self.condition(expression);
            self.hide(&before);
            self.locals = before;
            return tested;
        }
        self.written(&tree[expression])
    }

    /// [`Self::expr`], of the expression itself.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each expression, saying what it reads and binds"
    )]
    fn written(&mut self, expression: &s::Expr) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        let kind = match expression.kind {
            s::ExprKind::Name(name) => self.name(name)?,
            s::ExprKind::Number(numeral) if numeral.kind == s::NumeralKind::Decimal => {
                let (digits, scale) = literal::decimal(numeral, self.source)
                    .expect("literals were validated while parsing");
                h::ExprKind::Decimal(digits, scale)
            }
            s::ExprKind::Number(numeral) if numeral.kind == s::NumeralKind::Character => {
                h::ExprKind::Character(
                    literal::scalar(numeral, self.source)
                        .expect("literals were validated while parsing"),
                )
            }
            s::ExprKind::Number(numeral) => h::ExprKind::Number(
                literal::magnitude(numeral, self.source)
                    .expect("literals were validated while parsing"),
            ),
            s::ExprKind::String(parts) => h::ExprKind::String(
                tree[parts]
                    .iter()
                    .map(|&part| match part {
                        s::StringPart::Text(span) => Ok(h::StringPart::Text(
                            literal::decode_text(span.text(self.source))
                                .expect("literals were validated while parsing")
                                .as_bytes()
                                .to_vec(),
                        )),
                        s::StringPart::Splice(spliced, width) => {
                            let value = self.expr(spliced)?;
                            let expression = &tree[spliced];
                            let to_str = self.symbols.intern("to_str");
                            let text = self.sites.expr(
                                expression.span,
                                h::ExprKind::Method(
                                    Box::new(value),
                                    to_str,
                                    expression.span,
                                    Vec::new(),
                                ),
                            );
                            self.sites.splice(text.site);
                            let Some(width) = width else {
                                return Ok(h::StringPart::Splice(text));
                            };
                            // `${value:>7}` is `value.to_str().pad_start(7)`.
                            let pad = self.symbols.intern(match width.align {
                                s::Align::Left => "pad_end",
                                s::Align::Right => "pad_start",
                            });
                            let columns = self.sites.expr(
                                width.columns.span,
                                h::ExprKind::Number(
                                    literal::magnitude(width.columns, self.source)
                                        .expect("literals were validated while parsing"),
                                ),
                            );
                            let padded = self.sites.expr(
                                expression.span,
                                h::ExprKind::Method(
                                    Box::new(text),
                                    pad,
                                    width.columns.span,
                                    vec![columns],
                                ),
                            );
                            Ok(h::StringPart::Splice(padded))
                        }
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            s::ExprKind::List(elements, rest) => h::ExprKind::List(
                tree[elements]
                    .iter()
                    .map(|&element| self.expr(element))
                    .collect::<Result<_, _>>()?,
                rest.map(|rest| self.expr(rest).map(Box::new)).transpose()?,
            ),
            s::ExprKind::Record(fields) => {
                let fields = tree[fields]
                    .iter()
                    .map(|field| match tree[field.path] {
                        [name] => Ok((name, field.value)),
                        _ => Err(error(
                            self.module,
                            expression.span,
                            "a field of a field is replaced only in an update: \
                             `{a.b: value, *base}`",
                        )),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                h::ExprKind::Record(self.record_fields(&fields)?)
            }
            s::ExprKind::Update(fields, base) => {
                let base = self.expr(base)?;
                if tree[fields].iter().all(|field| field.path.len() == 1) {
                    let fields: Vec<_> = tree[fields]
                        .iter()
                        .map(|field| (tree.get(field.path, 0), field.value))
                        .collect();
                    h::ExprKind::Update(Box::new(base), self.record_fields(&fields)?)
                } else {
                    // `{a.b: v, *base}` is `{a: {b: v, *base.a}, *base}`,
                    // the base worked out once and read at each depth.
                    let local = self.fresh_local();
                    let read = self.sites.expr(base.span, h::ExprKind::Local(local));
                    let paths: Vec<_> = tree[fields]
                        .iter()
                        .map(|field| (&tree[field.path], field.value))
                        .collect();
                    let result = self.path_update(read, &paths, expression.span)?;
                    h::ExprKind::Block(Box::new(h::Body {
                        bindings: vec![h::Binding {
                            pattern: h::Pattern::Bind(local),
                            value: base,
                        }],
                        result: self.sites.expr(expression.span, result),
                    }))
                }
            }
            // A lambda's parameters are its own names, shadowing any around
            // it of the same spelling.
            s::ExprKind::Lambda(patterns, body) => self.lambda(
                |resolver| {
                    tree[patterns]
                        .iter()
                        .map(|&pattern| resolver.total_pattern(pattern))
                        .collect()
                },
                body,
            )?,
            // A section is a lambda of one parameter, named by its dot,
            // which the chain's first receiver reads.
            s::ExprKind::Section(body) => {
                let start = usize::try_from(expression.span.start).expect("u32 fits usize");
                let dot = s::Name(s::Span::new(start, start + 1));
                self.lambda(
                    |resolver| Ok(vec![resolver.pattern_written(&s::Pattern::Bind(dot))?]),
                    body,
                )?
            }
            // A block's names leave with it, as a lambda's do, and so do
            // those it bound again.
            s::ExprKind::Block(lines) => {
                let saved = self.locals.clone();
                self.nested += 1;
                let body = self.lines(&tree[lines], None);
                self.nested -= 1;
                self.locals = saved;
                h::ExprKind::Block(Box::new(body?))
            }
            s::ExprKind::Paren(_) => unreachable!("a value in parentheses is read as the value"),
            s::ExprKind::Call(head, arguments) => {
                let applied = self.applied(head)?;
                if matches!(tree[tree.bare(head)].kind, s::ExprKind::Name(_))
                    && self.is_value_reference(&applied.kind)
                {
                    return Err(self.called_value(tree[head].span));
                }
                let arguments = self.parts(tree[arguments].iter().copied())?;
                h::ExprKind::Call(Box::new(applied), arguments)
            }
            s::ExprKind::Member(head, member) => {
                if let Some(found) = self.static_member(head, member) {
                    self.value_or(expression.span, found?)
                } else if let Some(variable) = self.type_variable(head) {
                    // `a.zero`: a value a `where` bound on `a` names.
                    h::ExprKind::Associated(variable, self.symbols.intern(member.text(self.source)))
                } else {
                    h::ExprKind::Member(
                        Box::new(self.expr(head)?),
                        self.symbols.intern(member.text(self.source)),
                    )
                }
            }
            s::ExprKind::Method {
                receiver: head,
                name: member,
                arguments,
            } => {
                if let Some(found) = self.static_member(head, member) {
                    let found = found?;
                    if matches!(found, h::ExprKind::Global(global) if self.values.contains(&global))
                    {
                        return Err(self.called_value(tree[head].span.through(member.0)));
                    }
                    let arguments = self.parts(tree[arguments].iter().copied())?;
                    h::ExprKind::Call(
                        Box::new(h::Expr {
                            site: self.sites.fresh(),
                            span: tree[head].span.through(member.0),
                            kind: found,
                        }),
                        arguments,
                    )
                } else if let Some(variable) = self.type_variable(head) {
                    // `a.of_nat(n)`: a member a `where` bound on `a` names.
                    let arguments = self.parts(tree[arguments].iter().copied())?;
                    h::ExprKind::Call(
                        Box::new(h::Expr {
                            site: self.sites.fresh(),
                            span: tree[head].span.through(member.0),
                            kind: h::ExprKind::Associated(
                                variable,
                                self.symbols.intern(member.text(self.source)),
                            ),
                        }),
                        arguments,
                    )
                } else {
                    // The receiver is read first, as it is written.
                    let mut parts =
                        self.parts(std::iter::once(head).chain(tree[arguments].iter().copied()))?;
                    let arguments = parts.split_off(1);
                    let receiver = parts
                        .pop()
                        .expect("a method's receiver is one of its parts");
                    h::ExprKind::Method(
                        Box::new(receiver),
                        self.symbols.intern(member.text(self.source)),
                        member.0,
                        arguments,
                    )
                }
            }
            s::ExprKind::Unary(operator, value) => {
                h::ExprKind::Unary(operator, Box::new(self.expr(value)?))
            }
            s::ExprKind::Try(value) => h::ExprKind::Try(Box::new(self.expr(value)?)),
            // What the condition binds is seen by `yes` alone, and what a
            // branch binds by that branch alone.
            s::ExprKind::If { condition, yes, no } => {
                let before = self.locals.clone();
                let condition = self.condition(condition);
                self.nested += 1;
                let yes = condition.and_then(|condition| Ok((condition, self.expr(yes)?)));
                self.hide(&before);
                self.locals.clone_from(&before);
                let no = yes.and_then(|yes| Ok((yes, self.expr(no)?)));
                self.nested -= 1;
                self.locals.clone_from(&before);
                let ((condition, yes), no) = no?;
                h::ExprKind::If(Box::new(condition), Box::new(yes), Box::new(no))
            }
            s::ExprKind::Return(value) => h::ExprKind::Return(Box::new(self.expr(value)?)),
            s::ExprKind::Match(value, arms) => {
                let value = self.expr(value)?;
                let resolved = tree[arms]
                    .iter()
                    .map(|&arm| self.arm(arm))
                    .collect::<Result<_, _>>()?;
                h::ExprKind::Match(Box::new(value), resolved)
            }
            s::ExprKind::Arms(_) => unreachable!("the parser refuses arms no `is` takes"),
            s::ExprKind::Is(..) => unreachable!("a test is read by where it is held"),
            // What the left binds is seen by the right, and no further.
            s::ExprKind::Binary {
                op: s::BinaryOp::And,
                left,
                right,
            } => {
                let before = self.locals.clone();
                let both = self
                    .condition(left)
                    .and_then(|left| Ok((left, self.condition(right)?)));
                self.hide(&before);
                self.locals = before;
                let (left, right) = both?;
                h::ExprKind::Binary(s::BinaryOp::And, Box::new(left), Box::new(right))
            }
            s::ExprKind::Wild
            | s::ExprKind::Equal(_)
            | s::ExprKind::Range { .. }
            | s::ExprKind::Ending(..) => {
                unreachable!("the parser refuses a pattern's form outside a pattern")
            }
            s::ExprKind::Tuple(members) => h::ExprKind::Tuple(
                tree[members]
                    .iter()
                    .map(|&member| self.expr(member))
                    .collect::<Result<_, _>>()?,
            ),
            s::ExprKind::Binary {
                op: operator,
                left,
                right,
            } => {
                let left = self.expr(left)?;
                // The right of `|` is worked out only where the left has not
                // decided.
                let conditional = matches!(operator, s::BinaryOp::Or);
                self.conditional += u32::from(conditional);
                let right = self.expr(right);
                self.conditional -= u32::from(conditional);
                h::ExprKind::Binary(operator, Box::new(left), Box::new(right?))
            }
        };
        Ok(h::Expr {
            site: self.sites.fresh(),
            span: expression.span,
            kind,
        })
    }

    /// What a call's head names. A sum's own name applied is the
    /// constructor its clause's head took apart, in this copy of it.
    fn applied(&mut self, id: s::ExprId) -> Result<h::Expr, PassError> {
        let head = s::Expr {
            kind: self.tree[self.tree.bare(id)].kind,
            ..self.tree[id]
        };
        let s::ExprKind::Name(name) = head.kind else {
            return self.expr(id);
        };
        let Some(spelling) = self.symbols.find(name.text(self.source)) else {
            return self.expr(id);
        };
        if let Some(ConstructorSubstitution { sum, constructor }) = self.standing
            && sum == spelling
        {
            return Ok(self
                .sites
                .expr(head.span, h::ExprKind::Constructor(constructor)));
        }
        if standing_sum(self.scope, spelling).is_some() {
            let shown = name.text(self.source);
            return Err(error(
                self.module,
                head.span,
                format!(
                    "`{shown}(…)` builds the constructor its clause took apart, and this \
                     clause takes none apart as `{shown}`"
                ),
            )
            .help(format!(
                "name the constructor, or take the value apart as `{shown}(…)` among the \
                 clause's parameters"
            )));
        }
        self.expr(id)
    }

    fn name(&mut self, name: s::Name) -> Result<h::ExprKind, PassError> {
        let spelling = self.symbols.intern(name.text(self.source));
        if let Some(&local) = self.locals.get(&spelling) {
            self.read.insert(local);
            return Ok(h::ExprKind::Local(local));
        }
        if let Some(&global) = self.scope.values.get(&spelling) {
            return Ok(self.value_or(name.0, h::ExprKind::Global(global)));
        }
        if let Some(methods) = self.methods
            && let Some(&method) = methods.methods.get(&spelling)
        {
            return Ok(self.value_or(name.0, h::ExprKind::Global(method)));
        }
        if let Some(candidates) = self.scope.constructors.get(&spelling) {
            return Ok(h::ExprKind::Dual(self.dual(spelling, candidates)));
        }
        // A capitalised word nothing visible declares is a structural tag: it
        // exists by being written, and belongs to no module.
        if capitalised(name.text(self.source)) {
            return Ok(h::ExprKind::Tag(spelling));
        }
        if self.hidden.contains(&spelling) {
            let error = error(
                self.module,
                name.0,
                format!(
                    "`{}` is bound by a test, and seen only where that test is known to have held",
                    name.text(self.source)
                ),
            )
            .label("not known to hold here");
            let error = if self.hidden_in_arguments.contains(&spelling) {
                error.help(
                    "a test's names go along `&`, not into a call's arguments: `r is Ok(v) & v < 100`",
                )
            } else {
                error
            };
            return Err(error.help("a test binds along its `&` chain, into `then`, into its clause from a guard, for the lines below its `else` line, and into its arm from an arm's pattern; past an `|` only what both sides bind, and nothing under `!` or in `else`"));
        }
        Err(error(
            self.module,
            name.0,
            format!("unknown name `{}`", name.text(self.source)),
        ))
    }

    /// A use of `found`: where it is a value, its definition called, and
    /// otherwise `found` itself.
    fn value_or(&mut self, span: s::Span, found: h::ExprKind) -> h::ExprKind {
        match found {
            h::ExprKind::Global(global) if self.values.contains(&global) => {
                let definition = self.sites.expr(span, found);
                h::ExprKind::Call(Box::new(definition), Vec::new())
            }
            found => found,
        }
    }

    /// Whether `resolved` is a value's use, as [`Self::value_or`] makes it.
    fn is_value_reference(&self, resolved: &h::ExprKind) -> bool {
        matches!(resolved, h::ExprKind::Call(definition, arguments)
            if arguments.is_empty()
                && matches!(definition.kind, h::ExprKind::Global(global) if self.values.contains(&global)))
    }

    /// A value, at `span`, written as a function called.
    fn called_value(&self, span: s::Span) -> PassError {
        let shown = span.text(self.source);
        error(
            self.module,
            span,
            format!("`{shown}` is a value, not a function: write `{shown}`"),
        )
    }

    /// The type variable a head spells, where it is a lowercase word naming
    /// no local and no value: only a `where` bound can mean it.
    fn type_variable(&mut self, head: s::ExprId) -> Option<Symbol> {
        let s::ExprKind::Name(name) = self.tree[self.tree.bare(head)].kind else {
            return None;
        };
        let text = name.text(self.source);
        if !text.starts_with(|character: char| character.is_ascii_lowercase()) {
            return None;
        }
        let spelling = self.symbols.intern(text);
        let named = self.locals.contains_key(&spelling)
            || self.scope.values.contains_key(&spelling)
            || self
                .methods
                .is_some_and(|binding| binding.methods.contains_key(&spelling));
        (!named).then_some(spelling)
    }

    /// A record expression's fields, each named once.
    /// `base` with each path's field replaced: the paths sharing a first
    /// field replace it with `base`'s field updated by the rest of them.
    /// A field replaced whole is replaced by no path through it as well.
    fn path_update(
        &mut self,
        base: h::Expr,
        paths: &[(&[s::Name], s::ExprId)],
        span: s::Span,
    ) -> Result<h::ExprKind, PassError> {
        let spelled = |path: &[s::Name]| {
            path.iter()
                .map(|name| name.text(self.source))
                .collect::<Vec<_>>()
                .join(".")
        };
        for (at, (path, _)) in paths.iter().enumerate() {
            if paths[..at]
                .iter()
                .any(|(earlier, _)| spelled(earlier) == spelled(path))
                && let (Some(first), Some(last)) = (path.first(), path.last())
            {
                return Err(repeated(
                    self.module,
                    first.0.through(last.0),
                    &spelled(path),
                ));
            }
        }
        let mut heads: Vec<Symbol> = Vec::new();
        let mut groups: HashMap<Symbol, Vec<(&[s::Name], s::ExprId)>> = HashMap::default();
        for &(path, value) in paths {
            let head = self.symbols.intern(path[0].text(self.source));
            if !groups.contains_key(&head) {
                heads.push(head);
            }
            groups.entry(head).or_default().push((&path[1..], value));
        }
        let mut fields = Vec::with_capacity(heads.len());
        for head in heads {
            let group = &groups[&head];
            let value = match group.as_slice() {
                [([], value)] => self.expr(*value)?,
                _ if group.iter().any(|(rest, _)| rest.is_empty()) => {
                    return Err(error(
                        self.module,
                        span,
                        format!(
                            "`{}` is replaced whole and in part",
                            self.symbols.text(head)
                        ),
                    )
                    .help("replace it whole, or each part of it, not both"));
                }
                _ => {
                    let read = self.read_again(&base);
                    let inner = self
                        .sites
                        .expr(span, h::ExprKind::Member(Box::new(read), head));
                    let updated = self.path_update(inner, group, span)?;
                    self.sites.expr(span, updated)
                }
            };
            fields.push((head, value));
        }
        Ok(h::ExprKind::Update(Box::new(base), fields))
    }

    /// `base`, a local or a field of one read again, at sites of its own:
    /// each read is an expression of its own, typed where it stands.
    fn read_again(&mut self, base: &h::Expr) -> h::Expr {
        let kind = match &base.kind {
            h::ExprKind::Local(local) => h::ExprKind::Local(*local),
            h::ExprKind::Member(inner, field) => {
                h::ExprKind::Member(Box::new(self.read_again(inner)), *field)
            }
            _ => unreachable!("a path update's base is a local or a field of one"),
        };
        self.sites.expr(base.span, kind)
    }

    fn record_fields(
        &mut self,
        fields: &[(s::Name, s::ExprId)],
    ) -> Result<Vec<(Symbol, h::Expr)>, PassError> {
        let mut seen = HashSet::default();
        let mut resolved = Vec::with_capacity(fields.len());
        for &(written, value) in fields {
            let name = self.symbols.intern(written.text(self.source));
            if !seen.insert(name) {
                return Err(repeated(self.module, written.0, written.text(self.source)));
            }
            resolved.push((name, self.expr(value)?));
        }
        Ok(resolved)
    }

    /// A word some declaration claims, numbered so checking can say which
    /// reading its position chose.
    fn dual(&mut self, spelling: Symbol, candidates: &[Symbol]) -> h::Dual {
        let site = self.sites.fresh();
        h::Dual {
            site,
            spelling,
            candidates: candidates.to_vec(),
            home: self
                .methods
                .and_then(|binding| binding.constructors.get(&spelling).copied()),
        }
    }

    /// What `Type.member` names, where the head is a visible type: one of
    /// its methods, or one of the constructors it exports.
    fn static_member(
        &mut self,
        head: s::ExprId,
        member: s::Name,
    ) -> Option<Result<h::ExprKind, PassError>> {
        let s::ExprKind::Name(owner) = self.tree[self.tree.bare(head)].kind else {
            return None;
        };
        let owner_spelling = self.symbols.intern(owner.text(self.source));
        let binding = self.scope.types.get(&owner_spelling)?;
        if capitalised(member.text(self.source)) {
            return Some(self.qualified(owner, member).map(h::ExprKind::Constructor));
        }
        let member_spelling = self.symbols.intern(member.text(self.source));
        Some(
            binding
                .methods
                .get(&member_spelling)
                .copied()
                .map(h::ExprKind::Global)
                .ok_or_else(|| {
                    error(
                        self.module,
                        member.0,
                        format!(
                            "type `{}` has no method `{}`",
                            owner.text(self.source),
                            member.text(self.source)
                        ),
                    )
                }),
        )
    }

    /// The constructor `Type.Ctor` names: that type's, outright, never a
    /// structural tag. A constructor the type does not export here is
    /// private, and naming it qualified is no way round that.
    fn qualified(&mut self, owner: s::Name, member: s::Name) -> Result<Symbol, PassError> {
        let owner_spelling = self.symbols.intern(owner.text(self.source));
        let member_spelling = self.symbols.intern(member.text(self.source));
        self.scope
            .types
            .get(&owner_spelling)
            .ok_or_else(|| {
                error(
                    self.module,
                    owner.0,
                    format!("unknown type `{}`", owner.text(self.source)),
                )
            })?
            .constructors
            .get(&member_spelling)
            .copied()
            .ok_or_else(|| {
                error(
                    self.module,
                    member.0,
                    format!(
                        "type `{}` has no constructor `{}` visible here",
                        owner.text(self.source),
                        member.text(self.source)
                    ),
                )
            })
    }
}

/// Whether a word is spelled as a type, constructor or tag is: capitalised.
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

/// The first of `names` written again after it, read from `source`.
fn twice(names: impl Iterator<Item = s::Name>, source: &str) -> Option<s::Name> {
    let mut seen = HashSet::default();
    names
        .into_iter()
        .find(|name| !seen.insert(name.text(source)))
}

/// That a record names `field`, written again at `span`, twice.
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
    fn resolves_prelude_types_constructors_and_static_methods() {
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
    fn rejects_an_unresolved_name_at_its_span() {
        let fixture = Fixture::new("resolve");
        let entry = fixture.write("main.fn", "f = missing\n");
        let loaded =
            modules::load_program(&entry, crate::standard_path(), &crate::test_host()).unwrap();
        let failure = crate::resolve(loaded).unwrap_err();
        let at = failure.location().expect("a place in the source");
        assert_eq!((at.line, at.column, at.width), (1, 5, 7));
    }
}
