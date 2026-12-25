//! Finds which definitions of a package others can reach.
//!
//! A definition leads to the globals, constructors and types that it names.
//! Which method a call uses depends on the receiver's type, which isn't known
//! here. So a call leads to every method of the package with that name. The
//! extra ones can only add to what is reached.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::Symbol;
use crate::context::Context;
use crate::hir as h;
use crate::modules::LoadedProgram;

/// The package's methods, by the name that a call uses.
pub(crate) struct Methods(HashMap<Symbol, Vec<Symbol>>);

impl Methods {
    pub(crate) fn of(loaded: &LoadedProgram) -> Self {
        let mut methods: HashMap<Symbol, Vec<Symbol>> = HashMap::default();
        for &id in &loaded.package {
            for binding in loaded.module(id).scope.types.values() {
                for (&spelling, &canonical) in &binding.methods {
                    methods.entry(spelling).or_default().push(canonical);
                }
            }
        }
        Self(methods)
    }
}

/// The definitions of a program's package.
pub(crate) struct Package {
    /// The names that each definition uses.
    definitions: HashMap<Symbol, Vec<Symbol>>,
    /// The names of the definitions, in source order.
    pub(crate) order: Vec<Symbol>,
    /// The type that each constructor of the package builds.
    owners: HashMap<Symbol, Symbol>,
    pub(crate) expectations: Vec<Symbol>,
}

impl Package {
    pub(crate) fn of(program: &h::Program, cx: &Context) -> Self {
        let mut package = Self {
            definitions: HashMap::default(),
            order: Vec::new(),
            owners: HashMap::default(),
            expectations: Vec::new(),
        };
        for module in &program.modules {
            if !cx.package.contains(&module.source) {
                continue;
            }
            package
                .expectations
                .extend(module.expectations.iter().copied());
            for item in &module.items {
                item_names(
                    item,
                    &mut package.definitions,
                    &mut package.order,
                    &mut package.owners,
                );
            }
        }
        package
    }

    /// Returns the definitions that a definition using `names` leads to.
    fn edges(&self, names: &[Symbol], methods: &Methods) -> Vec<Symbol> {
        let mut next = Vec::new();
        for name in names {
            next.push(self.owners.get(name).copied().unwrap_or(*name));
            next.extend(methods.0.get(name).into_iter().flatten().copied());
        }
        next.retain(|name| self.definitions.contains_key(name));
        next
    }

    /// Returns the definitions that `roots` can reach, including `roots`.
    pub(crate) fn reach(&self, roots: &[Symbol], methods: &Methods) -> HashSet<Symbol> {
        let mut reached = HashSet::default();
        let mut pending = roots.to_vec();
        pending.retain(|root| self.definitions.contains_key(root));
        while let Some(name) = pending.pop() {
            if reached.insert(name) {
                pending.extend(self.edges(&self.definitions[&name], methods));
            }
        }
        reached
    }
}

/// Records what `item` defines and the names that it uses.
fn item_names(
    item: &h::Item,
    definitions: &mut HashMap<Symbol, Vec<Symbol>>,
    order: &mut Vec<Symbol>,
    owners: &mut HashMap<Symbol, Symbol>,
) {
    let mut define = |name: Symbol, names: Vec<Symbol>| {
        let definition = definitions.entry(name).or_insert_with(|| {
            order.push(name);
            Vec::new()
        });
        definition.extend(names);
    };
    match item {
        h::Item::Data(data) => {
            let mut names = Vec::new();
            for constructor in &data.constructors {
                owners.insert(constructor.name, data.name);
                for field in &constructor.fields {
                    type_names(field, &mut names);
                }
            }
            if let Some(wrapper) = &data.wrapper {
                owners.insert(wrapper.constructor, data.name);
                type_names(&wrapper.field, &mut names);
            }
            define(data.name, names);
            for method in &data.methods {
                match method {
                    h::MethodItem::Signature(signature) => {
                        define(signature.name, signature_names(signature));
                    }
                    h::MethodItem::Clause(clause) => {
                        define(clause.name, clause_names(clause));
                    }
                }
            }
        }
        h::Item::Signature(signature) => {
            define(signature.name, signature_names(signature));
        }
        h::Item::Clause(clause) => define(clause.name, clause_names(clause)),
    }
}

fn signature_names(signature: &h::SignatureDecl) -> Vec<Symbol> {
    let mut names = Vec::new();
    for ty in signature.parameters.iter().chain([&signature.result]) {
        type_names(ty, &mut names);
    }
    for constraint in &signature.constraints {
        match constraint {
            h::Constraint::Member { ty, .. } => type_names(ty, &mut names),
            h::Constraint::Alias { arguments, .. } => {
                for ty in arguments {
                    type_names(ty, &mut names);
                }
            }
        }
    }
    names
}

fn type_names(ty: &h::Type, names: &mut Vec<Symbol>) {
    if let h::Type::Named(name, _) = ty {
        names.push(*name);
    }
    for child in ty.children() {
        type_names(child, names);
    }
}

fn clause_names(clause: &h::Clause) -> Vec<Symbol> {
    let mut names = Vec::new();
    for pattern in &clause.patterns {
        pattern_names(pattern, &mut names);
    }
    if let Some(guard) = &clause.guard {
        expr_names(guard, &mut names);
    }
    body_names(&clause.body, &mut names);
    names
}

fn body_names(body: &h::Body, names: &mut Vec<Symbol>) {
    for binding in &body.bindings {
        pattern_names(&binding.pattern, names);
    }
    for expression in body.exprs() {
        expr_names(expression, names);
    }
}

fn expr_names(expression: &h::Expr, names: &mut Vec<Symbol>) {
    match &expression.kind {
        h::ExprKind::Global(name) | h::ExprKind::Constructor(name) => {
            names.push(*name);
        }
        h::ExprKind::Method(_, member, ..) | h::ExprKind::Member(_, member) => {
            names.push(*member);
        }
        h::ExprKind::Lambda(patterns, _) => {
            for pattern in patterns {
                pattern_names(pattern, names);
            }
        }
        h::ExprKind::Is(test) => pattern_names(&test.pattern, names),
        h::ExprKind::Match(_, arms) => {
            for arm in arms {
                pattern_names(&arm.pattern, names);
            }
        }
        h::ExprKind::Block(body) => {
            for binding in &body.bindings {
                pattern_names(&binding.pattern, names);
            }
        }
        _ => {}
    }
    expression.for_each_child(|inner| expr_names(inner, names));
}

fn pattern_names(pattern: &h::Pattern, names: &mut Vec<Symbol>) {
    let inner: &[h::Pattern] = match pattern {
        h::Pattern::Constructor(name, inner) => {
            names.push(*name);
            inner
        }
        h::Pattern::Tag(_, inner) | h::Pattern::Tuple(inner) | h::Pattern::Or(inner) => inner,
        h::Pattern::List(elements, rest) => {
            if let Some(rest) = rest {
                pattern_names(rest, names);
            }
            elements
        }
        h::Pattern::Ending(front, elements) => {
            pattern_names(front, names);
            elements
        }
        h::Pattern::Record(fields, _) => {
            for (_, field) in fields {
                pattern_names(field, names);
            }
            &[]
        }
        h::Pattern::As(_, inner) => {
            pattern_names(inner, names);
            &[]
        }
        h::Pattern::Wild
        | h::Pattern::Bind(_)
        | h::Pattern::Number { .. }
        | h::Pattern::Range(..)
        | h::Pattern::String(_) => &[],
    };
    for pattern in inner {
        pattern_names(pattern, names);
    }
}
