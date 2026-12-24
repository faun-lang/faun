//! Which place writes each record field's and tag's name, for an editor that
//! asks where else one is written.
//!
//! A record or a tag has no declaration that its labels could refer to, so
//! each place that writes one has an identity of its own, a type that nothing
//! else has. A record holds its fields' identities in further fields, and a
//! tag holds its own after its values. Inference then meets two identities
//! wherever it makes two labels one, through any alias, row or signature.

use rustc_hash::FxHashMap as HashMap;

use super::{ModuleId, Scope, Symbol, Symbols, h, s};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Label {
    /// The field that holds the identity in a record.
    pub(crate) beside: Symbol,
    /// A type, and the constructor of its one value.
    pub(crate) identity: Symbol,
}

impl Label {
    pub(super) const fn ty(self) -> h::Type {
        h::Type::Named(self.identity, Vec::new())
    }

    pub(super) const fn pattern(self) -> h::Pattern {
        h::Pattern::Constructor(self.identity, Vec::new())
    }

    pub(super) const fn value(self, span: s::Span, sites: &mut h::Sites) -> h::Expr {
        sites.expr(span, h::ExprKind::Constructor(self.identity))
    }
}

/// The identity of every label of the checked standard library, which has no
/// places. No name that a program writes has a `'`.
pub(crate) const UNWRITTEN: &str = "'";

/// The field that holds the identity of the field `label`.
pub(crate) fn beside(label: Symbol, symbols: &mut Symbols) -> Symbol {
    let text = format!("{}'", symbols.text(label));
    symbols.intern(&text)
}

/// The labels that one module writes.
#[derive(Debug)]
pub(crate) struct Labels {
    module: ModuleId,
    pub(crate) places: HashMap<s::Span, Label>,
    /// The labels of the expressions that read a field or are a tag alone.
    pub(crate) sites: HashMap<h::SiteId, Label>,
}

impl Labels {
    pub(super) fn new(module: ModuleId) -> Self {
        Self {
            module,
            places: HashMap::default(),
            sites: HashMap::default(),
        }
    }

    fn add(&mut self, name: s::Name, label: Symbol, symbols: &mut Symbols) -> Label {
        let identity = format!("{}'{}", self.module.index(), name.0.start);
        let label = Label {
            beside: beside(label, symbols),
            identity: symbols.intern(&identity),
        };
        self.places.insert(name.0, label);
        label
    }

    pub(super) fn expression(&mut self, written: &s::Expr, resolved: &h::Expr) {
        let ((s::ExprKind::Member(_, name), h::ExprKind::Member(..))
        | (s::ExprKind::Name(name), h::ExprKind::Tag(_))) = (&written.kind, &resolved.kind)
        else {
            return;
        };
        if let Some(&label) = self.places.get(&name.0) {
            self.sites.insert(resolved.site, label);
        }
    }
}

impl Scope {
    /// The label that `name` writes, where labels are asked for.
    pub(super) fn label(
        &self,
        name: s::Name,
        spelling: Symbol,
        symbols: &mut Symbols,
    ) -> Option<Label> {
        self.with_labels(|labels| labels.add(name, spelling, symbols))
    }

    /// Give another name the identity of `label`, which one record has once.
    pub(super) fn label_again(&self, name: s::Name, label: Label) {
        self.with_labels(|labels| labels.places.insert(name.0, label));
    }

    pub(super) fn label_site(&self, site: h::SiteId, label: Option<Label>) {
        self.with_labels(|labels| labels.sites.extend(label.map(|label| (site, label))));
    }

    pub(super) fn label_at(&self, site: h::SiteId) -> Option<Label> {
        self.with_labels(|labels| labels.sites.get(&site).copied())?
    }

    fn with_labels<T>(&self, read: impl FnOnce(&mut Labels) -> T) -> Option<T> {
        self.recorder
            .as_ref()?
            .borrow_mut()
            .labels
            .as_mut()
            .map(read)
    }
}
