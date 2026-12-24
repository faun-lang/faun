//! Resolve module-local source names into canonical globals and compact locals.

// Keeping each exhaustive match together exposes omitted syntax variants.
#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use crate::ast::Arrow;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Serialize};

use super::ast as s;
use super::diagnostic::{Diagnostic, ModuleSite, PassError};
use super::examples::{Example, examples};
use super::hir as h;
use super::literal;
use super::modules::{
    Interface, LoadedModule, LoadedSources, ModuleId, TypeBinding, TypeKind, name_clash,
};
use super::spelling::closest;
use super::unimported::{QualifiedWord, UnimportedConstructor, UnimportedMember};
use super::warnings::Warnings;
use super::{Sources, Symbol, Symbols};
use faun_diagnostics::PassErrors;
use faun_diagnostics::coverage::Alone;
use faun_diagnostics::names::{
    Again, HiddenPlace, MemberKind, MemberUse, NameError, NameKind, Outside, OwnerKind, Tested,
};
use faun_diagnostics::warnings::{UnusedBinding, Warning};

/// Incremental resolution reuses globals and aliases from earlier modules.
#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct Resolution {
    resolved_modules: usize,
    #[serde(serialize_with = "crate::sorted::set")]
    values: Values,
    #[serde(serialize_with = "crate::sorted::map")]
    aliases: Aliases,
    #[serde(serialize_with = "crate::sorted::map")]
    constraint_aliases: ConstraintAliases,
    #[serde(serialize_with = "crate::sorted::map")]
    expanded: Aliases,
}

#[derive(Clone, Copy)]
struct ModuleSyntax<'a> {
    source: &'a str,
    tree: &'a s::Tree,
}

#[derive(Clone, Copy)]
struct ModuleScope<'a> {
    scope: &'a Scope,
    values: &'a Values,
    /// Every loaded module, by ID.
    modules: &'a [LoadedModule],
    package: &'a [ModuleId],
}

struct ResolutionIds<'a> {
    symbols: &'a mut Symbols,
    sites: &'a mut h::Sites,
    warnings: &'a mut Warnings,
    callers: &'a mut Callers,
}

/// The module's `_call`s, by how many arguments each passes.
type Callers = std::collections::BTreeMap<usize, Symbol>;

impl ResolutionIds<'_> {
    const fn reborrow(&mut self) -> ResolutionIds<'_> {
        ResolutionIds {
            symbols: self.symbols,
            sites: self.sites,
            warnings: self.warnings,
            callers: self.callers,
        }
    }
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
    /// Given `recording`, adds a recorder for each module resolved, whose
    /// errors leave holes in the program.
    ///
    /// # Errors
    /// Reports every module's unknown or duplicate names at their source spans.
    ///
    /// # Panics
    /// Panics if a loaded module's source is absent from the source collection.
    pub(crate) fn resolve(
        &mut self,
        input: LoadedSources<'_>,
        package: &[ModuleId],
        prelude: &Interface,
        sites: &mut h::Sites,
        warnings: &mut Warnings,
        recording: Option<&mut Recording>,
    ) -> Result<h::Program, Diagnostic> {
        let LoadedSources {
            modules,
            sources,
            symbols,
        } = input;
        let to_diagnostic = |errors: PassErrors| {
            errors.into_diagnostic(|module| {
                sources
                    .get(modules[module.index()].source)
                    .expect("loaded module has source")
            })
        };
        let part = &modules[self.resolved_modules..];
        let mut resolved = Vec::with_capacity(part.len());
        let mut aliases = HashMap::default();
        let mut constraint_aliases = HashMap::default();
        let mut scopes = Vec::with_capacity(part.len());
        for module in part {
            let mut scope = prelude.clone();
            scope.merge(&module.scope).map_err(|clash| {
                let source = sources
                    .get(module.source)
                    .expect("loaded module has source");
                name_clash(clash, symbols, source, &module.syntax)
            })?;
            let scope = Scope::new(scope, importable_types(module, modules, symbols));
            scopes.push(match &recording {
                Some(recording) => {
                    let labels = recording.is_labelled.then(|| Labels::new(module.id));
                    scope.recording(Recorder::new(labels))
                }
                None => scope,
            });
        }
        values(part, &scopes, sources, symbols, &mut self.values);
        let mut errors = PassErrors::default();
        for (module, scope) in part.iter().zip(&scopes) {
            let source = sources
                .get(module.source)
                .expect("loaded module has source")
                .text();
            let outcome = resolve_module(
                module,
                source,
                ModuleScope {
                    scope,
                    values: &self.values,
                    modules,
                    package,
                },
                ResolutionIds {
                    symbols,
                    sites,
                    warnings,
                    callers: &mut Callers::default(),
                },
                NewAliases {
                    aliases: &mut aliases,
                    constraint_aliases: &mut constraint_aliases,
                },
            );
            scope.warn_of_unused_imports(module, package, source, symbols, warnings);
            resolved.extend(errors.collect(outcome));
        }
        errors.finish().map_err(to_diagnostic)?;
        let new_aliases: Vec<Symbol> = aliases.keys().copied().collect();
        let new_constraints: Vec<Symbol> = constraint_aliases.keys().copied().collect();
        self.aliases.extend(aliases);
        self.constraint_aliases.extend(constraint_aliases);
        let expanded = self.expand_aliases(
            &mut resolved,
            AliasNames {
                fresh: &new_aliases,
                fresh_constraints: &new_constraints,
            },
            symbols,
        );
        match recording {
            Some(recording) => {
                // An alias left in a type cannot be checked.
                if expanded.is_err() {
                    resolved.clear();
                }
                let recorders = scopes.into_iter().filter_map(Scope::into_recorder);
                recording.recorders.extend(recorders);
            }
            None => expanded.map_err(to_diagnostic)?,
        }
        self.resolved_modules = modules.len();
        Ok(h::Program { modules: resolved })
    }
}

type Values = HashSet<Symbol>;

fn values(
    modules: &[LoadedModule],
    scopes: &[Scope],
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
                    let global =
                        spelled(clause.name).and_then(|name| scope.names.values.get(&name));
                    values.extend(global);
                }
                s::Item::Data(data) => {
                    let Some(binding) =
                        spelled(data.name).and_then(|name| scope.names.types.get(&name))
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

/// Examples in a type's method block resolve after the type, inside its
/// block.
#[derive(Clone, Copy)]
enum Step<'a> {
    Item(&'a s::Item),
    Example(&'a s::DataDecl, &'a s::Clause),
}

fn in_order<'a>(items: &'a [s::Item], tree: &'a s::Tree) -> impl Iterator<Item = Step<'a>> {
    items.iter().flat_map(move |item| {
        let (data, methods) = match item {
            s::Item::Data(data) => (Some(data), &tree[data.methods]),
            _ => (None, &[][..]),
        };
        let examples = methods
            .iter()
            .filter_map(move |method| match (data, method) {
                (Some(data), s::MethodItem::Expect(expect)) => Some(Step::Example(data, expect)),
                _ => None,
            });
        std::iter::once(Step::Item(item)).chain(examples)
    })
}

fn resolve_module(
    module: &LoadedModule,
    source: &str,
    names: ModuleScope<'_>,
    ids: ResolutionIds<'_>,
    aliases: NewAliases<'_>,
) -> Result<h::Module, PassErrors> {
    let scope = &names.scope.names;
    let tree = &module.syntax.tree;
    let mut resolver = ModuleResolver {
        module,
        syntax: ModuleSyntax { source, tree },
        names,
        ids,
        aliases,
        items: Vec::new(),
        expectations: Vec::new(),
        examples: Vec::new(),
        written_examples: examples(&module.syntax, source),
    };
    let mut errors = PassErrors::default();
    for step in in_order(&module.syntax.items, tree) {
        errors.collect(resolver.step(step));
    }
    if !names.scope.is_recorded() {
        errors.finish()?;
    }
    let ModuleResolver {
        mut items,
        expectations,
        examples,
        ids:
            ResolutionIds {
                symbols,
                sites,
                callers,
                ..
            },
        ..
    } = resolver;
    items.extend(
        callers
            .iter()
            .map(|(&arguments, &name)| h::Item::Clause(caller(name, arguments, sites))),
    );
    let mut visible_methods: Vec<_> = scope
        .types
        .values()
        .flat_map(|binding| binding.methods.values().copied())
        .collect();
    visible_methods.sort_unstable();
    visible_methods.dedup();
    let mut visible_constructors: Vec<_> = scope.constructors.values().flatten().copied().collect();
    visible_constructors.sort_unstable();
    visible_constructors.dedup();
    let unimported_constructors = UnimportedConstructor::all(module, scope, names.modules, symbols);
    Ok(h::Module {
        source: module.id,
        visible_methods,
        visible_constructors,
        unimported_constructors,
        items,
        expectations,
        examples,
    })
}

/// `_call(f, a, b) -> f(a, b)`, so that a `return` in the lambda passed as `f`
/// leaves the lambda alone.
fn caller(name: Symbol, arguments: usize, sites: &mut h::Sites) -> h::Clause {
    let nowhere = s::Span::new(0, 0);
    let count = u32::try_from(arguments).expect("a call's arguments fit u32");
    let mut read = |local| sites.expr(nowhere, h::ExprKind::Local(h::LocalId(local)));
    let function = read(0);
    let passed = (1..=count).map(&mut read).collect();
    let result = sites.expr(nowhere, h::ExprKind::Call(Box::new(function), passed));
    h::Clause {
        site: sites.fresh(),
        span: nowhere,
        name,
        patterns: (0..=count)
            .map(|local| h::Pattern::Bind(h::LocalId(local)))
            .collect(),
        pattern_spans: Vec::new(),
        guard: None,
        body: h::Body {
            bindings: Vec::new(),
            result,
        },
        locals: count + 1,
        effects: Vec::new(),
    }
}

struct ModuleResolver<'a> {
    module: &'a LoadedModule,
    syntax: ModuleSyntax<'a>,
    names: ModuleScope<'a>,
    ids: ResolutionIds<'a>,
    aliases: NewAliases<'a>,
    items: Vec<h::Item>,
    expectations: Vec<Symbol>,
    examples: Vec<(Symbol, Symbol)>,
    written_examples: Vec<Example>,
}

impl ModuleResolver<'_> {
    fn step(&mut self, step: Step<'_>) -> Result<(), PassErrors> {
        match step {
            Step::Item(s::Item::Data(data)) => {
                let data = resolve_data(
                    self.module.id,
                    data,
                    self.syntax,
                    self.names,
                    self.ids.reborrow(),
                )?;
                self.items.push(h::Item::Data(data));
            }
            Step::Item(s::Item::Signature(signature)) => {
                let name = self.global(signature.name)?;
                let signature = resolve_signature(
                    self.module.id,
                    signature,
                    name,
                    self.syntax,
                    self.names.scope,
                    self.ids.symbols,
                )?;
                self.items.push(h::Item::Signature(signature));
            }
            Step::Item(s::Item::Clause(clause)) => {
                let name = self.global(clause.name)?;
                self.clause(clause, name, None)?;
            }
            Step::Item(s::Item::Expect(expect)) => self.expectation(expect, None)?,
            Step::Example(data, expect) => {
                let spelling = self.ids.symbols.intern(data.name.text(self.syntax.source));
                let block = self.names.scope.names.types.get(&spelling);
                self.expectation(expect, block)?;
            }
            Step::Item(s::Item::Alias(alias)) => self.alias(alias)?,
            Step::Item(s::Item::Constraints(alias)) => self.constraint_alias(alias)?,
            Step::Item(s::Item::Header(_) | s::Item::Import(_) | s::Item::Exports(_)) => {}
            Step::Item(s::Item::Error(_)) => {
                unreachable!("a module that did not parse is not loaded")
            }
        }
        Ok(())
    }

    fn global(&mut self, name: s::Name) -> Result<Symbol, PassError> {
        global_value(
            self.module.id,
            name,
            self.syntax.source,
            self.names.scope,
            self.ids.symbols,
        )
    }

    fn clause(
        &mut self,
        clause: &s::Clause,
        name: Symbol,
        block: Option<&TypeBinding>,
    ) -> Result<(), PassErrors> {
        let clauses = resolve_clause(
            self.module.id,
            clause,
            name,
            self.syntax,
            self.names,
            block,
            self.ids.reborrow(),
        )?;
        self.items.extend(clauses.into_iter().map(h::Item::Clause));
        Ok(())
    }

    fn expectation(
        &mut self,
        clause: &s::Clause,
        block: Option<&TypeBinding>,
    ) -> Result<(), PassErrors> {
        let symbols = &mut *self.ids.symbols;
        let name = symbols.intern(&format!(
            "{}$$expect {}",
            symbols.text(self.module.namespace),
            self.expectations.len() + 1
        ));
        let spelling = symbols.intern("expect");
        let boolean = symbols.intern("Bool");
        let Some(boolean) = self.names.scope.names.types.get(&boolean) else {
            let problem = NameError::ExpectWithoutBool;
            return Err(error(self.module.id, clause.span, problem).into());
        };
        self.items.push(h::Item::Signature(h::SignatureDecl {
            span: clause.span,
            name,
            spelling,
            parameters: Vec::new(),
            arrow: Arrow::Pure,
            result: h::Type::Named(boolean.canonical, Vec::new()),
            source: h::SignatureSource::Expect,
            constraints: Vec::new(),
        }));
        self.clause(clause, name, block)?;
        let value = clause.results.otherwise;
        let value = value.expect("an expectation has no guard");
        certain_expectation::warn(self.module.id, value, self.syntax, self.ids.warnings);
        self.expectations.push(name);
        let example = self
            .written_examples
            .iter()
            .find(|example| example.expect == clause.span);
        if let Some(example) = example {
            let example = self.ids.symbols.intern(&example.text(self.syntax.source));
            self.examples.push((name, example));
        }
        Ok(())
    }

    fn alias(&mut self, alias: &s::AliasDecl) -> Result<(), PassError> {
        let symbols = &mut *self.ids.symbols;
        let scope = self.names.scope;
        let local = symbols.intern(alias.name.text(self.syntax.source));
        let canonical = scope.names.types[&local].canonical;
        let ty = written_type(self.module.id, alias.ty, self.syntax, scope, symbols)?;
        let parameters = alias_parameters(self.module.id, alias, &ty, self.syntax, symbols)?;
        self.aliases.aliases.insert(
            canonical,
            Alias {
                parameters,
                ty,
                module: self.module.id,
                span: alias.span,
            },
        );
        Ok(())
    }

    fn constraint_alias(&mut self, alias: &s::ConstraintAliasDecl) -> Result<(), PassError> {
        let ModuleSyntax { source, tree } = self.syntax;
        let symbols = &mut *self.ids.symbols;
        let scope = self.names.scope;
        let local = symbols.intern(alias.name.text(source));
        let canonical = scope.names.types[&local].canonical;
        let owner = ParameterOwner {
            kind: OwnerKind::ConstraintAlias,
            name: alias.name,
        };
        let parameters = declared_parameters(
            self.module.id,
            owner,
            &tree[alias.parameters],
            &[],
            self.syntax,
            symbols,
        )?;
        let constraints = tree[alias.constraints]
            .iter()
            .map(|constraint| {
                resolve_constraint(self.module.id, constraint, self.syntax, scope, symbols)
            })
            .collect::<Result<_, _>>()?;
        self.aliases.constraint_aliases.insert(
            canonical,
            ConstraintAlias {
                parameters,
                constraints,
                module: self.module.id,
                span: alias.span,
            },
        );
        Ok(())
    }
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
    let owner = ParameterOwner {
        kind: OwnerKind::Alias,
        name: alias.name,
    };
    let syntax = ModuleSyntax { source, tree };
    let parameters = declared_parameters(
        module,
        owner,
        &tree[alias.params],
        &[alias.ty],
        syntax,
        symbols,
    )?;
    let mut named = Vec::new();
    variables(ty, &mut named);
    if let Some(unused) = parameters
        .iter()
        .find(|parameter| !named.contains(parameter))
    {
        return Err(error(
            module,
            alias.span,
            NameError::UnusedParameter {
                alias: name.to_owned(),
                parameter: symbols.text(*unused).to_owned(),
            },
        ));
    }
    Ok(parameters)
}

/// What declares type parameters.
#[derive(Clone, Copy)]
struct ParameterOwner {
    kind: OwnerKind,
    name: s::Name,
}

impl From<TypeKind> for OwnerKind {
    fn from(kind: TypeKind) -> Self {
        match kind {
            TypeKind::Data => Self::Type,
            TypeKind::Alias => Self::Alias,
            TypeKind::Constraints => Self::ConstraintAlias,
        }
    }
}

/// The parameters `owner` declares, each once, and every type variable
/// `written` in its definition among them.
fn declared_parameters(
    module: ModuleId,
    owner: ParameterOwner,
    parameters: &[s::Name],
    written: &[s::TypeId],
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    symbols: &mut Symbols,
) -> Result<Vec<Symbol>, PassError> {
    let name = || owner.name.text(source).to_owned();
    if let Some(Repeated { first, again }) = twice(parameters.iter().copied(), source) {
        let problem = NameError::RepeatedParameter {
            owner: owner.kind,
            name: name(),
            parameter: again.text(source).to_owned(),
            first: first.0,
        };
        return Err(error(module, again.0, problem));
    }
    let is_declared = |variable: &str| {
        parameters
            .iter()
            .any(|parameter| parameter.text(source) == variable)
    };
    let undeclared = written
        .iter()
        .find_map(|&ty| undeclared_variable(tree, source, &is_declared, ty));
    if let Some(variable) = undeclared {
        return Err(error(
            module,
            variable.0,
            NameError::UndeclaredParameter {
                owner: owner.kind,
                name: name(),
                variable: variable.text(source).to_owned(),
            },
        ));
    }
    Ok(parameters
        .iter()
        .map(|parameter| symbols.intern(parameter.text(source)))
        .collect())
}

fn undeclared_variable(
    tree: &s::Tree,
    source: &str,
    is_declared: &impl Fn(&str) -> bool,
    ty: s::TypeId,
) -> Option<s::Name> {
    let each = |types: s::Run<s::TypeId>| {
        tree[types]
            .iter()
            .find_map(|&ty| undeclared_variable(tree, source, is_declared, ty))
    };
    match tree[ty] {
        s::Type::Hole { .. } => None,
        s::Type::Named {
            name, arguments, ..
        } => {
            let text = name.text(source);
            if text.starts_with(|first: char| first.is_ascii_lowercase()) && !is_declared(text) {
                return Some(name);
            }
            each(arguments)
        }
        s::Type::Tuple { members, .. } => each(members),
        s::Type::Function {
            parameters, result, ..
        } => each(parameters).or_else(|| undeclared_variable(tree, source, is_declared, result)),
        s::Type::Variants { constructors, .. } => tree[constructors]
            .iter()
            .find_map(|constructor| each(constructor.fields)),
        s::Type::Record { fields, .. } => tree[fields]
            .iter()
            .find_map(|field| undeclared_variable(tree, source, is_declared, field.ty)),
    }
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
    ) -> Result<(), PassErrors> {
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
                .map_err(|(_, problem)| error(alias.module, alias.span, problem))?;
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
            .map_err(|problem| error(alias.module, alias.span, problem))?;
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
        let mut errors = PassErrors::default();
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
                            let field_type = expand(field, expanded, symbols, &mut Vec::new())
                                .map_err(|problem| error(id, span, problem));
                            if let Some(field_type) = errors.collect(field_type) {
                                *field = field_type;
                            }
                        }
                        for method in &mut data.methods {
                            if let h::MethodItem::Signature(signature) = method {
                                let signed = expand_signature(
                                    signature,
                                    ExpandedAliases {
                                        aliases: expanded,
                                        constraint_aliases,
                                    },
                                    symbols,
                                )
                                .map_err(|(span, problem)| error(id, span, problem));
                                errors.collect(signed);
                            }
                        }
                    }
                    h::Item::Signature(signature) => {
                        let signed = expand_signature(
                            signature,
                            ExpandedAliases {
                                aliases: expanded,
                                constraint_aliases,
                            },
                            symbols,
                        )
                        .map_err(|(span, problem)| error(id, span, problem));
                        errors.collect(signed);
                    }
                    h::Item::Clause(_) => {}
                }
            }
        }
        errors.finish()
    }
}

fn expand_signature(
    signature: &mut h::SignatureDecl,
    ExpandedAliases {
        aliases,
        constraint_aliases,
    }: ExpandedAliases<'_>,
    symbols: &mut Symbols,
) -> Result<(), (s::Span, NameError)> {
    let spans = match &signature.source {
        h::SignatureSource::Written { constraints, .. } => constraints.as_slice(),
        h::SignatureSource::Expect | h::SignatureSource::Implied => &[],
    };
    let expanded = expand_constraints(&signature.constraints, constraint_aliases, symbols)
        .map_err(|(at, problem)| (spans.get(at).copied().unwrap_or(signature.span), problem))?;
    let (constraints, sources): (Vec<_>, Vec<_>) = expanded
        .into_iter()
        .map(|ExpandedConstraint { member, source }| (member, source))
        .unzip();
    signature.constraints = constraints;
    if let h::SignatureSource::Written { constraints, .. } = &mut signature.source {
        *constraints = sources.into_iter().map(|at| constraints[at]).collect();
    }
    if let Some(found) = handed_out_through_alias(signature, aliases, symbols) {
        return Err(found);
    }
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
        *ty = expand(ty, aliases, symbols, &mut Vec::new())
            .map_err(|problem| (signature.span, problem))?;
    }
    if signature.parameters.is_empty()
        && let h::Type::Function(parameters, arrow, result) = &signature.result
    {
        let (parameters, arrow, result) = (parameters.clone(), *arrow, (**result).clone());
        signature.parameters = parameters;
        signature.arrow = arrow;
        signature.result = result;
    }
    Ok(())
}

/// Find a `*` that an alias, or a constraint alias, writes where the
/// definition gives a value out. Resolution already refused one written in
/// the signature itself, outside an alias's arguments.
fn handed_out_through_alias(
    signature: &h::SignatureDecl,
    aliases: &Aliases,
    symbols: &Symbols,
) -> Option<(s::Span, NameError)> {
    let (parameter_spans, result_span) = match &signature.source {
        h::SignatureSource::Written {
            parameters, result, ..
        } => (Some(parameters), *result),
        h::SignatureSource::Expect | h::SignatureSource::Implied => (None, signature.span),
    };
    let parts = signature
        .parameters
        .iter()
        .enumerate()
        .map(|(index, ty)| {
            let span = parameter_spans
                .and_then(|spans| spans.get(index).copied())
                .unwrap_or(signature.span);
            (ty, Flow::In, span)
        })
        .chain([(&signature.result, Flow::Out, result_span)])
        .chain(
            signature
                .constraints
                .iter()
                .filter_map(|constraint| match constraint {
                    // The caller supplies what a bound requires, as it does a callback.
                    h::Constraint::Member { ty, .. } => Some((ty, Flow::In, signature.span)),
                    h::Constraint::Alias { .. } => None,
                }),
        );
    for (ty, flow, span) in parts {
        if let Some(rest) = handed_out_rest(ty, flow, aliases, symbols) {
            let alias = match rest {
                HandedOut::Written => None,
                HandedOut::ThroughAlias(alias) => Some(symbols.spelling(alias).to_owned()),
            };
            return Some((span, NameError::HandedOutRest { alias }));
        }
    }
    None
}

/// Where a `*` that crosses out of the definition came from.
enum HandedOut {
    Written,
    ThroughAlias(Symbol),
}

/// Find a row with `*` in `ty` that crosses out of the definition.
fn handed_out_rest(
    ty: &h::Type,
    flow: Flow,
    aliases: &Aliases,
    symbols: &Symbols,
) -> Option<HandedOut> {
    match ty {
        h::Type::Named(name, _) if aliases.contains_key(name) => {
            // A broken alias is reported by its expansion.
            let expanded = expand(ty, aliases, symbols, &mut Vec::new()).ok()?;
            handed_out_rest(&expanded, flow, &HashMap::default(), symbols)
                .map(|_| HandedOut::ThroughAlias(*name))
        }
        h::Type::Function(parameters, _, result) => parameters
            .iter()
            .find_map(|ty| handed_out_rest(ty, flow.reversed(), aliases, symbols))
            .or_else(|| handed_out_rest(result, flow, aliases, symbols)),
        h::Type::Variants(_, true) | h::Type::Record(_, true) if flow == Flow::Out => {
            Some(HandedOut::Written)
        }
        _ => ty
            .children()
            .into_iter()
            .find_map(|ty| handed_out_rest(ty, flow, aliases, symbols)),
    }
}

/// Repeated applications of an alias with the same arguments share the same
/// fresh variables. Conflicting requirements for one member are rejected. An
/// error has the position in `written` of the constraint it is about.
fn expand_constraints(
    written: &[h::Constraint],
    aliases: &ConstraintAliases,
    symbols: &mut Symbols,
) -> Result<Vec<ExpandedConstraint>, (usize, NameError)> {
    let mut expansion = Expansion {
        aliases,
        applications: Vec::new(),
        applied: HashSet::default(),
        expanding: Vec::new(),
        through: None,
        source: 0,
        members: Vec::new(),
    };
    for (at, constraint) in written.iter().enumerate() {
        expansion.source = at;
        let added = expansion.add(constraint.clone(), symbols);
        added.map_err(|problem| (at, problem))?;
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

/// `member` is a [`h::Constraint::Member`], and `source` the position of the
/// written constraint it is from.
struct ExpandedConstraint {
    member: h::Constraint,
    source: usize,
}

struct Expansion<'a> {
    aliases: &'a ConstraintAliases,
    applications: Vec<AliasApplication>,
    applied: HashSet<usize>,
    expanding: Vec<Symbol>,
    through: Option<AppliedAlias>,
    /// The position of the written constraint that is being expanded.
    source: usize,
    members: Vec<ExpandedConstraint>,
}

impl Expansion<'_> {
    fn add(&mut self, constraint: h::Constraint, symbols: &mut Symbols) -> Result<(), NameError> {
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
        let earlier = self
            .members
            .iter()
            .find_map(|required| match &required.member {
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
            Some(_) => Err(NameError::ConflictingBounds {
                variable: symbols.text(variable).to_owned(),
                member: symbols.text(member).to_owned(),
            }),
            None => {
                let through = self
                    .through
                    .filter(|alias| alias.variable == variable)
                    .map(|alias| alias.name);
                self.members.push(ExpandedConstraint {
                    member: h::Constraint::Member {
                        variable,
                        member,
                        ty,
                        through,
                    },
                    source: self.source,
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
    ) -> Result<(), NameError> {
        let aliases = self.aliases;
        let spelled = symbols.spelling(name).to_owned();
        let alias = &aliases[&name];
        if self.expanding.contains(&name) {
            return Err(NameError::RecursiveConstraintAlias { alias: spelled });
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
            return Err(NameError::OversizedConstraintAlias {
                alias: symbols.spelling(outermost).to_owned(),
                limit: ALIAS_PARTS,
            });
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
                        return Err(NameError::BoundOnType {
                            alias: spelled,
                            parameter: symbols.text(*variable).to_owned(),
                        });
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
) -> Result<h::Type, NameError> {
    let spelled = |name: Symbol| symbols.spelling(name).to_owned();
    Ok(match ty {
        h::Type::Named(name, arguments) if aliases.contains_key(name) => {
            let alias = &aliases[name];
            if expanding.contains(name) {
                return Err(NameError::RecursiveAlias {
                    alias: spelled(*name),
                });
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
                return Err(NameError::OversizedAlias {
                    alias: spelled(*name),
                    limit: ALIAS_PARTS,
                });
            }
            let replacements = alias.parameters.iter().copied().zip(arguments).collect();
            substituted(&definition, &replacements)
        }
        _ => ty.try_map(&mut |ty| expand(ty, aliases, symbols, expanding))?,
    })
}

mod types;
use types::{Flow, resolve_constraint, resolve_data, resolve_signature, written_type};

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

/// Each branch of a clause becomes a clause of its own. A parameter is unused
/// where no branch reads it.
fn resolve_clause(
    module: ModuleId,
    clause: &s::Clause,
    name: Symbol,
    syntax: ModuleSyntax<'_>,
    names: ModuleScope<'_>,
    methods: Option<&TypeBinding>,
    mut ids: ResolutionIds<'_>,
) -> Result<Vec<h::Clause>, PassErrors> {
    let mut errors = PassErrors::default();
    let mut unused: Option<Vec<WrittenBinding>> = None;
    let mut clauses = Vec::new();
    for branch in syntax.tree.branches(clause.results) {
        let resolved = resolve_branch(
            module,
            ClauseBranch { clause, branch },
            name,
            syntax,
            names,
            methods,
            ids.reborrow(),
        );
        let Some(ResolvedBranch { clause, unread }) = errors.collect(resolved) else {
            continue;
        };
        clauses.push(clause);
        unused = Some(match unused {
            Some(earlier) => unread_in_both(earlier, &unread),
            None => unread,
        });
    }
    errors.finish()?;
    for WrittenBinding {
        span, name, kind, ..
    } in unused.unwrap_or_default()
    {
        let name = ids.symbols.text(name).to_owned();
        let warning = Warning::UnusedBinding { name, kind };
        ids.warnings.add(ModuleSite { module, span }, warning);
    }
    Ok(clauses)
}

struct ResolvedBranch {
    clause: h::Clause,
    /// The parameters that this branch does not read.
    unread: Vec<WrittenBinding>,
}

fn unread_in_both(earlier: Vec<WrittenBinding>, later: &[WrittenBinding]) -> Vec<WrittenBinding> {
    let both = earlier.into_iter().filter_map(|parameter| {
        let again = later.iter().find(|later| later.span == parameter.span)?;
        Some(if again.kind == UnusedBinding::InBraces {
            WrittenBinding {
                kind: UnusedBinding::InBraces,
                ..parameter
            }
        } else {
            parameter
        })
    });
    both.collect()
}

#[derive(Clone, Copy)]
struct ClauseBranch<'a> {
    clause: &'a s::Clause,
    branch: s::Branch,
}

fn resolve_branch(
    module: ModuleId,
    written: ClauseBranch<'_>,
    name: Symbol,
    ModuleSyntax { source, tree }: ModuleSyntax<'_>,
    ModuleScope {
        scope,
        values,
        modules,
        package,
    }: ModuleScope<'_>,
    methods: Option<&TypeBinding>,
    ResolutionIds {
        symbols,
        sites,
        warnings,
        callers,
    }: ResolutionIds<'_>,
) -> Result<ResolvedBranch, PassErrors> {
    let type_variables = signed::signature_variables(
        &modules[module.index()].syntax.items,
        tree,
        source,
        methods.map(|binding| symbols.spelling(binding.canonical)),
        written.clause.name,
    );
    let mut resolver = ClauseResolver {
        module,
        source,
        tree,
        type_variables,
        scope,
        values,
        modules,
        package,
        methods,
        symbols,
        sites,
        warnings,
        callers,
        locals: HashMap::default(),
        bound_at: HashMap::default(),
        block: BlockNumber(0),
        blocks: 1,
        lambda: BlockNumber(0),
        next_local: 0,
        alternative: None,
        compared: Some(Vec::new()),
        alternatives: PatternAlternatives::Outside,
        hidden: HashMap::default(),
        tested: Vec::new(),
        untested: HashSet::default(),
        hidden_in_arguments: Vec::new(),
        named_call: None,
        splice: None,
        in_parameters: false,
        line: None,
        within: Alone::Parameters,
        bound: Vec::new(),
        read: HashSet::default(),
        lambdas: HashMap::default(),
        unknown: HashSet::default(),
        effects: Vec::new(),
        errors: PassErrors::default(),
    };
    scope.record(Recorder::start_clause);
    let outcome = resolver.clause(written, name);
    let mut errors = resolver.errors;
    errors.collect(outcome).ok_or(errors)
}

impl ClauseResolver<'_> {
    /// Record which of the parameters just bound are named with a `!`.
    fn mark_effects(&mut self, bound: &HashMap<Symbol, h::LocalId>) {
        let mut marked: Vec<_> = bound
            .iter()
            .filter(|(name, _)| self.symbols.text(**name).ends_with('!'))
            .map(|(&name, &local)| h::EffectParameter { local, name })
            .collect();
        marked.sort_by_key(|effect| effect.local);
        self.effects.extend(marked);
    }

    fn clause(
        &mut self,
        ClauseBranch { clause, branch }: ClauseBranch<'_>,
        name: Symbol,
    ) -> Result<ResolvedBranch, PassErrors> {
        let tree = self.tree;
        self.in_parameters = true;
        let patterns = tree[clause.patterns]
            .iter()
            .map(|&pattern| self.pattern(pattern))
            .collect::<Result<_, _>>()?;
        self.in_parameters = false;
        let parameters = std::mem::take(&mut self.bound);
        let compared = self.compared.take().unwrap_or_default();
        self.mark_effects(&self.locals.clone());
        // Bindings from a clause guard are visible in its body.
        let written = branch
            .guard
            .map(|guard| self.condition(guard))
            .transpose()?;
        let guard = prepend_equalities(compared, written, self.sites);
        let body = self.clause_body(branch.result)?;
        // An unknown name may be a misspelled read of a local.
        std::mem::take(&mut self.errors).finish()?;
        self.warn_of_unused(branch.result);
        let unread = self.unread_parameters(parameters, branch.result);
        let effects = std::mem::take(&mut self.effects);
        let site = self.sites.fresh();
        self.scope.record(|recorder| recorder.end_clause(site));
        let clause = h::Clause {
            site,
            span: clause.name.0.through(body.result.span),
            name,
            patterns,
            pattern_spans: tree[clause.patterns]
                .iter()
                .map(|&pattern| tree[pattern].span())
                .collect(),
            guard,
            body,
            locals: self.next_local,
            effects,
        };
        Ok(ResolvedBranch { clause, unread })
    }
}

/// Equality tests in a head use the matched type's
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

/// A lambda bound to a name, with the locals it reads, so each use resolves
/// it afresh as if it were written there.
struct BoundLambda {
    lambda: s::ExprId,
    scope: HashMap<Symbol, h::LocalId>,
}

struct WrittenBinding {
    local: h::LocalId,
    span: s::Span,
    name: Symbol,
    kind: UnusedBinding,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PatternAlternatives {
    Outside,
    Inside,
}

/// A block of lines, numbered in the order they are opened, so that a block
/// has a greater number than those it is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct BlockNumber(u32);

#[derive(Clone, Copy)]
struct BoundAt {
    span: s::Span,
    /// The block whose lines may give the name its next value. A parameter's
    /// is the body.
    block: BlockNumber,
}

/// The line whose pattern is being resolved, once its value is.
struct Line {
    /// The locals its value reads.
    read: HashSet<h::LocalId>,
    /// The first local that its pattern may bind.
    first: h::LocalId,
}

struct Alternatives {
    left: h::Expr,
    right: h::Expr,
}

struct ClauseResolver<'a> {
    module: ModuleId,
    source: &'a str,
    tree: &'a s::Tree,
    scope: &'a Scope,
    values: &'a Values,
    modules: &'a [LoadedModule],
    package: &'a [ModuleId],
    methods: Option<&'a TypeBinding>,
    /// The type variables of the definition's written signature, which no
    /// local may be named.
    type_variables: HashSet<String>,
    symbols: &'a mut Symbols,
    sites: &'a mut h::Sites,
    warnings: &'a mut Warnings,
    callers: &'a mut Callers,
    locals: HashMap<Symbol, h::LocalId>,
    bound_at: HashMap<h::LocalId, BoundAt>,
    block: BlockNumber,
    blocks: u32,
    /// The block of the innermost lambda's body.
    lambda: BlockNumber,
    next_local: u32,
    /// Later pattern alternatives reuse the first alternative's local IDs.
    alternative: Option<HashMap<Symbol, h::LocalId>>,
    /// The names that a test bound, and what they went out of scope with.
    hidden: HashMap<Symbol, HiddenPlace>,
    tested: Vec<Symbol>,
    /// The names that a test bound where it is not known to have succeeded.
    untested: HashSet<Symbol>,
    /// A test in one argument cannot introduce a local into another argument.
    hidden_in_arguments: Vec<Symbol>,
    /// The call whose function is being resolved.
    named_call: Option<NamedCall>,
    /// The innermost `${…}` being resolved.
    splice: Option<s::Span>,
    compared: Option<Vec<Compared>>,
    alternatives: PatternAlternatives,
    /// Whether the clause's parameters are being resolved.
    in_parameters: bool,
    line: Option<Line>,
    /// What the pattern of a line or of a lambda's parameter is written in.
    within: Alone,
    /// The names that the parameters bind, then those that lines bind, with `=`.
    bound: Vec<WrittenBinding>,
    read: HashSet<h::LocalId>,
    /// Lambdas bound to names, written in place of each use.
    lambdas: HashMap<h::LocalId, BoundLambda>,
    /// Each unknown name is reported at its first use in the clause.
    unknown: HashSet<Symbol>,
    /// The parameters named with a `!`, of the clause and of its lambdas.
    effects: Vec<h::EffectParameter>,
    errors: PassErrors,
}

mod bindings;
mod builders;
mod certain_expectation;
mod expressions;
pub(crate) mod labels;
mod patterns;
mod scope;
use labels::Labels;
use scope::Scope;
use uses::{Recorder, Recording};
mod signed;
mod suggestions;
pub mod uses;
use suggestions::{NamedCall, importable_types};

fn capitalised(word: &str) -> bool {
    word.starts_with(|character: char| character.is_ascii_uppercase())
}

fn global_value(
    module: ModuleId,
    name: s::Name,
    source: &str,
    scope: &Scope,
    symbols: &mut Symbols,
) -> Result<Symbol, PassError> {
    let spelling = symbols.intern(name.text(source));
    scope.names.values.get(&spelling).copied().ok_or_else(|| {
        error(
            module,
            name.0,
            NameError::Unknown {
                kind: NameKind::Value,
                name: name.text(source).to_owned(),
                similar: None,
            },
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
            NameError::Unknown {
                kind: NameKind::Method,
                name: name.text(source).to_owned(),
                similar: None,
            },
        )
    })
}

fn similar<'a>(
    name: &str,
    candidates: impl IntoIterator<Item = &'a Symbol>,
    symbols: &Symbols,
) -> Option<String> {
    let spelled = candidates.into_iter().map(|&symbol| symbols.text(symbol));
    closest(name, spelled).map(str::to_owned)
}

/// Two names that are spelled alike.
struct Repeated {
    first: s::Name,
    again: s::Name,
}

fn twice(names: impl IntoIterator<Item = s::Name>, source: &str) -> Option<Repeated> {
    let mut seen = HashMap::default();
    names.into_iter().find_map(|again| {
        let first = seen.insert(again.text(source), again)?;
        Some(Repeated { first, again })
    })
}

fn reject_repeated_field(
    module: ModuleId,
    fields: impl IntoIterator<Item = s::Name>,
    source: &str,
) -> Result<(), PassError> {
    twice(fields, source).map_or(Ok(()), |Repeated { first, again }| {
        let problem = NameError::RepeatedField {
            field: again.text(source).to_owned(),
            first: first.0,
        };
        Err(error(module, again.0, problem))
    })
}

fn error(module: ModuleId, span: s::Span, problem: NameError) -> PassError {
    problem.at(module, span)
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
