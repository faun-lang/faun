//! Identifies each place that writes the name of a record field or a tag, so
//! that an editor can find the other places that write the same one.
//!
//! Records and tags have no declaration that these labels could refer to. Each
//! place that writes a label therefore gets its own identity, which is a type
//! that nothing else uses. A record has an extra field for the identity of each
//! of its fields, and a tag has its identity after its values. When inference
//! unifies two labels, through any alias, row or signature, it also compares
//! their identities, which shows that the labels are the same.

use rustc_hash::FxHashMap as HashMap;

use super::{ModuleId, Scope, Symbol, Symbols, h, s};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Label {
    /// The extra field that contains the identity in a record.
    pub(crate) beside: Symbol,
    /// A type that has one value. The constructor of that value has the same
    /// name.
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

/// The identity of every label in the standard library, which is checked
/// separately and has no places for its labels. No name in a program can
/// contain a `'`.
pub(crate) const UNWRITTEN: &str = "'";

/// Returns the name of the field that contains the identity of the field
/// `label`.
pub(crate) fn beside(label: Symbol, symbols: &mut Symbols) -> Symbol {
    let text = format!("{}'", symbols.text(label));
    symbols.intern(&text)
}

/// The labels that one module writes.
#[derive(Debug)]
pub(crate) struct Labels {
    module: ModuleId,
    pub(crate) places: HashMap<s::Span, Label>,
    /// The labels of the expressions that read a field, or that are a tag
    /// without values.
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
    /// Creates the label that `name` writes, if an editor asked for labels.
    pub(super) fn label(
        &self,
        name: s::Name,
        spelling: Symbol,
        symbols: &mut Symbols,
    ) -> Option<Label> {
        self.with_labels(|labels| labels.add(name, spelling, symbols))
    }

    /// Gives `name` the identity of `label`. An update of `a.b` and `a.c`
    /// writes `a` twice, but the record has one field `a`.
    pub(super) fn label_again(&self, name: s::Name, label: Label) {
        self.with_labels(|labels| labels.places.insert(name.0, label));
    }

    pub(super) fn label_site(&self, site: h::SiteId, label: Option<Label>) {
        self.with_labels(|labels| labels.sites.extend(label.map(|label| (site, label))));
    }

    pub(super) fn label_at(&self, site: h::SiteId) -> Option<Label> {
        self.with_labels(|labels| labels.sites.get(&site).copied())?
    }

    /// The label that `name` writes, if it has been created.
    pub(super) fn label_of(&self, name: s::Name) -> Option<Label> {
        self.with_labels(|labels| labels.places.get(&name.0).copied())?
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
