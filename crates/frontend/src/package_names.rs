//! What each definition of a package names, so what a set of them reaches.
//!
//! The edges are what a definition names: a global, a constructor, a type,
//! and, since a method is found by its type, every method of the package
//! spelled as a member it asks for. Over-approximating them only widens what
//! is reached.

use std::collections::VecDeque;
use std::collections::hash_map::Entry;

use rustc_hash::FxHashMap as HashMap;

use crate::ast::Span;
use crate::context::Context;
use crate::hir as h;
use crate::modules::LoadedProgram;
use crate::{ModuleId, Symbol};

/// The canonical methods of the package that each spelling may name.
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

/// A definition of the package: where it is written and what it names.
pub(crate) struct Definition {
    pub(crate) module: ModuleId,
    pub(crate) names: Vec<Named>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum NameOrigin {
    Written,
    Candidate,
}
#[derive(Clone, Copy)]
pub(crate) struct Named {
    pub(crate) name: Symbol,
    pub(crate) at: Span,
    pub(crate) origin: NameOrigin,
}

const fn written(name: Symbol, at: Span) -> Named {
    Named {
        name,
        at,
        origin: NameOrigin::Written,
    }
}

const fn may_be(name: Symbol, at: Span) -> Named {
    Named {
        name,
        at,
        origin: NameOrigin::Candidate,
    }
}

/// The definitions of a program's package.
pub(crate) struct Package {
    pub(crate) definitions: HashMap<Symbol, Definition>,
    /// Each definition's name, in the order the package writes them.
    pub(crate) order: Vec<Symbol>,
    /// The type each constructor of the package makes.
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
                    module.source,
                    &mut package.definitions,
                    &mut package.order,
                    &mut package.owners,
                );
            }
        }
        package
    }

    /// The definitions `definition` reaches.
    fn edges(&self, definition: &Definition, methods: &Methods) -> Vec<Symbol> {
        let mut next = Vec::new();
        for named in &definition.names {
            next.push(self.owners.get(&named.name).copied().unwrap_or(named.name));
            next.extend(methods.0.get(&named.name).into_iter().flatten().copied());
        }
        next.retain(|name| self.definitions.contains_key(name));
        next
    }

    /// What `roots` reach, each with the definition it was first reached
    /// from, none for a root.
    pub(crate) fn reach(
        &self,
        roots: &[Symbol],
        methods: &Methods,
    ) -> HashMap<Symbol, Option<Symbol>> {
        let mut parents = HashMap::default();
        let mut queue = VecDeque::new();
        for &root in roots {
            if self.definitions.contains_key(&root)
                && let Entry::Vacant(entry) = parents.entry(root)
            {
                entry.insert(None);
                queue.push_back(root);
            }
        }
        while let Some(name) = queue.pop_front() {
            for next in self.edges(&self.definitions[&name], methods) {
                if let Entry::Vacant(entry) = parents.entry(next) {
                    entry.insert(Some(name));
                    queue.push_back(next);
                }
            }
        }
        parents
    }
}

/// Record what `item` defines and names.
fn item_names(
    item: &h::Item,
    module: ModuleId,
    definitions: &mut HashMap<Symbol, Definition>,
    order: &mut Vec<Symbol>,
    owners: &mut HashMap<Symbol, Symbol>,
) {
    let mut define = |name: Symbol, names: Vec<Named>| {
        let definition = definitions.entry(name).or_insert_with(|| {
            order.push(name);
            Definition {
                module,
                names: Vec::new(),
            }
        });
        definition.names.extend(names);
    };
    match item {
        h::Item::Data(data) => {
            let mut names = Vec::new();
            for constructor in &data.constructors {
                owners.insert(constructor.name, data.name);
                for field in &constructor.fields {
                    type_names(field, data.span, &mut names);
                }
            }
            if let Some(wrapper) = &data.wrapper {
                owners.insert(wrapper.constructor, data.name);
                type_names(&wrapper.field, data.span, &mut names);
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

fn signature_names(signature: &h::SignatureDecl) -> Vec<Named> {
    let mut names = Vec::new();
    for ty in signature.parameters.iter().chain([&signature.result]) {
        type_names(ty, signature.span, &mut names);
    }
    for constraint in &signature.constraints {
        match constraint {
            h::Constraint::Member { ty, .. } => type_names(ty, signature.span, &mut names),
            h::Constraint::Alias { arguments, .. } => {
                for ty in arguments {
                    type_names(ty, signature.span, &mut names);
                }
            }
        }
    }
    names
}

fn type_names(ty: &h::Type, span: Span, names: &mut Vec<Named>) {
    if let h::Type::Named(name, _) = ty {
        names.push(written(*name, span));
    }
    for child in ty.children() {
        type_names(child, span, names);
    }
}

fn clause_names(clause: &h::Clause) -> Vec<Named> {
    let mut names = Vec::new();
    for pattern in &clause.patterns {
        pattern_names(pattern, clause.span, &mut names);
    }
    if let Some(guard) = &clause.guard {
        expr_names(guard, &mut names);
    }
    body_names(&clause.body, &mut names);
    names
}

fn body_names(body: &h::Body, names: &mut Vec<Named>) {
    for binding in &body.bindings {
        pattern_names(&binding.pattern, binding.value.span, names);
    }
    for expression in body.exprs() {
        expr_names(expression, names);
    }
}

fn expr_names(expression: &h::Expr, names: &mut Vec<Named>) {
    let span = expression.span;
    match &expression.kind {
        h::ExprKind::Global(name) | h::ExprKind::Constructor(name) => {
            names.push(written(*name, span));
        }
        h::ExprKind::Dual(dual) => {
            names.extend(dual.candidates.iter().map(|&name| may_be(name, span)));
        }
        h::ExprKind::Method(_, member, at, _) => names.push(may_be(*member, *at)),
        h::ExprKind::Member(_, member) => names.push(may_be(*member, span)),
        h::ExprKind::Lambda(patterns, _) => {
            for pattern in patterns {
                pattern_names(pattern, span, names);
            }
        }
        h::ExprKind::Is(test) => pattern_names(&test.pattern, span, names),
        h::ExprKind::Match(_, arms) => {
            for arm in arms {
                pattern_names(&arm.pattern, span, names);
            }
        }
        h::ExprKind::Block(body) => {
            for binding in &body.bindings {
                pattern_names(&binding.pattern, span, names);
            }
        }
        _ => {}
    }
    expression.for_each_child(|inner| expr_names(inner, names));
}

fn pattern_names(pattern: &h::Pattern, span: Span, names: &mut Vec<Named>) {
    let inner: &[h::Pattern] = match pattern {
        h::Pattern::Constructor(name, inner) => {
            names.push(written(*name, span));
            inner
        }
        h::Pattern::Dual(dual, inner) => {
            names.extend(dual.candidates.iter().map(|&name| may_be(name, span)));
            inner
        }
        h::Pattern::Tag(_, inner) | h::Pattern::Tuple(inner) | h::Pattern::Or(inner) => inner,
        h::Pattern::List(elements, rest) => {
            if let Some(rest) = rest {
                pattern_names(rest, span, names);
            }
            elements
        }
        h::Pattern::Ending(front, elements) => {
            pattern_names(front, span, names);
            elements
        }
        h::Pattern::Record(fields, _) => {
            for (_, field) in fields {
                pattern_names(field, span, names);
            }
            &[]
        }
        h::Pattern::As(_, inner) => {
            pattern_names(inner, span, names);
            &[]
        }
        h::Pattern::Wild
        | h::Pattern::Bind(_)
        | h::Pattern::Number { .. }
        | h::Pattern::Range(..)
        | h::Pattern::String(_) => &[],
    };
    for pattern in inner {
        pattern_names(pattern, span, names);
    }
}
