//! What an editor needs of resolution: where each name is written and what it
//! means there, in code that may not compile.
//!
//! A compile records nothing and stops at an error. With a `Recorder`, an
//! expression or a pattern in error becomes a hole, and what is around it
//! still resolves.

use rustc_hash::FxHashMap as HashMap;

use super::labels::Labels;
use super::{ModuleId, Symbol, h, s};

/// What a written name means.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Meaning {
    /// A definition or a method.
    Value(Symbol),
    Type(Symbol),
    Constructor(Symbol),
    /// A local, by where it is bound first.
    Local(s::Span),
    Module(ModuleId),
    /// A field of a record.
    Field(Symbol),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Use {
    pub span: s::Span,
    pub meaning: Meaning,
}

/// A name that means nothing, and the locals that can be read there.
#[derive(Clone, Debug)]
pub struct Unknown {
    pub span: s::Span,
    pub locals: Vec<Local>,
}

#[derive(Clone, Copy, Debug)]
pub struct Local {
    pub name: Symbol,
    pub bound: s::Span,
}

/// A member's meaning depends on its receiver's type.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MemberUse {
    pub(crate) span: s::Span,
    pub(crate) name: Symbol,
    pub(crate) site: h::SiteId,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct WrittenExpr {
    pub(crate) span: s::Span,
    pub(crate) site: h::SiteId,
}

pub(crate) type LocalSpans = HashMap<h::LocalId, s::Span>;

/// What an editor asks resolution to record.
#[derive(Debug, Default)]
pub(crate) struct Recording {
    /// Whether each field and tag written gets an identity.
    pub(crate) is_labelled: bool,
    /// One for each module resolved.
    pub(crate) recorders: Vec<Recorder>,
}

/// What one module's names mean.
#[derive(Debug, Default)]
pub(crate) struct Recorder {
    pub(crate) uses: Vec<Use>,
    pub(crate) members: Vec<MemberUse>,
    pub(crate) expressions: Vec<WrittenExpr>,
    pub(crate) unknown: Vec<Unknown>,
    /// Where each clause's locals are bound, by the clause's site.
    pub(crate) clauses: HashMap<h::SiteId, LocalSpans>,
    /// Those of the clause being resolved.
    bound: LocalSpans,
    pub(crate) labels: Option<Labels>,
}

impl Recorder {
    pub(super) fn new(labels: Option<Labels>) -> Self {
        Self {
            labels,
            ..Self::default()
        }
    }

    pub(super) fn name(&mut self, name: s::Name, meaning: Meaning) {
        self.uses.push(Use {
            span: name.0,
            meaning,
        });
    }

    /// The alternatives of a pattern bind one local in several places.
    pub(super) fn bind(&mut self, local: h::LocalId, span: s::Span) {
        self.bound.entry(local).or_insert(span);
        self.read(local, span);
    }

    pub(super) fn read(&mut self, local: h::LocalId, span: s::Span) {
        if let Some(&bound) = self.bound.get(&local) {
            let meaning = Meaning::Local(bound);
            self.uses.push(Use { span, meaning });
        }
    }

    pub(super) fn unknown(&mut self, name: s::Name, locals: &HashMap<Symbol, h::LocalId>) {
        let locals = locals
            .iter()
            .filter_map(|(&name, local)| {
                let bound = *self.bound.get(local)?;
                Some(Local { name, bound })
            })
            .collect();
        self.unknown.push(Unknown {
            span: name.0,
            locals,
        });
    }

    pub(super) fn expression(&mut self, written: &s::Expr, resolved: &h::Expr) {
        let h::Expr {
            site,
            span,
            ref kind,
        } = *resolved;
        self.expressions.push(WrittenExpr { span, site });
        if let Some(labels) = &mut self.labels {
            labels.expression(written, resolved);
        }
        let member = match (&written.kind, kind) {
            (&s::ExprKind::Member(_, member), &h::ExprKind::Member(_, name))
            | (&s::ExprKind::Method { name: member, .. }, &h::ExprKind::Method(_, name, ..)) => {
                Some((member, name))
            }
            _ => None,
        };
        self.members.extend(member.map(|(member, name)| MemberUse {
            span: member.0,
            name,
            site,
        }));
    }

    /// Each clause numbers its locals anew.
    pub(super) fn start_clause(&mut self) {
        self.bound.clear();
    }

    pub(super) fn end_clause(&mut self, clause: h::SiteId) {
        self.clauses.insert(clause, std::mem::take(&mut self.bound));
    }
}
