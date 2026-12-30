//! A recursive type needs a way to build its first value. Keep only
//! dependencies between declarations when the parser recycles a batch.
use super::{Diagnostic, Index};
use faun_diagnostics::Span;
use faun_syntax::ast::{ConstructorDecl, DataRepresentation, Item, Run, Tree, Type, TypeId};
use rustc_hash::FxHashSet;

enum Need<'a> {
    Named(&'a str),
    All(Vec<Self>),
    Any(Vec<Self>),
}

impl<'a> Need<'a> {
    fn all(fields: impl Iterator<Item = Option<Self>>) -> Option<Self> {
        let mut fields: Vec<_> = fields.flatten().collect();
        if fields.len() > 1 {
            Some(Self::All(fields))
        } else {
            fields.pop()
        }
    }

    fn sum(source: &'a str, tree: &Tree, tags: Run<ConstructorDecl>) -> Option<Self> {
        // One constructor without dependencies suffices.
        let needs = tree[tags].iter().map(|tag| {
            Self::all(
                tree[tag.fields]
                    .iter()
                    .map(|&id| Self::field(source, tree, id)),
            )
        });
        if tags.is_empty() {
            None
        } else {
            Some(Self::Any(needs.collect::<Option<_>>()?))
        }
    }

    fn field(source: &'a str, tree: &Tree, id: TypeId) -> Option<Self> {
        let need = |&id| Self::field(source, tree, id);
        match tree[id] {
            Type::Named { name, .. } => Some(Self::Named(name.text(source))),
            Type::Tuple { members, .. } => Self::all(tree[members].iter().map(need)),
            Type::Record { fields, .. } => Self::all(tree[fields].iter().map(|f| need(&f.ty))),
            Type::Variants { constructors, .. } => Self::sum(source, tree, constructors),
            Type::Function { .. } | Type::Hole { .. } => None,
        }
    }

    fn ready(&self, waiting: &FxHashSet<&str>) -> bool {
        match self {
            Self::Named(name) => !waiting.contains(name),
            Self::All(fields) => fields.iter().all(|f| f.ready(waiting)),
            Self::Any(tags) => tags.iter().any(|t| t.ready(waiting)),
        }
    }
}

#[derive(Default)]
pub(super) struct Types<'a>(Vec<(&'a str, Span, Need<'a>)>);

impl<'a> Types<'a> {
    pub(super) fn add(&mut self, source: &'a str, tree: &Tree, item: &Item) {
        let (name, span, ty) = match item {
            Item::Data(d) => (d.name, d.span, d.representation),
            Item::Alias(a) => (a.name, a.span, DataRepresentation::Wrapper(a.ty)),
            _ => return,
        };
        let need = match ty {
            DataRepresentation::Wrapper(id) => Need::field(source, tree, id),
            DataRepresentation::Sum(tags) => Need::sum(source, tree, tags),
        };
        if let Some(need) = need {
            self.0.push((name.text(source), span, need));
        }
    }

    pub(super) fn check(mut self, file: &Index<'_>) -> Result<(), Diagnostic> {
        let mut waiting: FxHashSet<_> = self.0.iter().map(|d| d.0).collect();
        while !self.0.is_empty() {
            let before = self.0.len();
            self.0
                .retain(|(name, _, need)| !need.ready(&waiting) || !waiting.remove(name));
            if self.0.len() == before {
                let (name, span, _) = self.0[0];
                return Err(file.at(span, format!("type {name} has no values")));
            }
        }
        Ok(())
    }
}
