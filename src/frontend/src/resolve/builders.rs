//! Expand a record builder, `f.{a: x, b: y, c: z}`, into calls of `f`.
//!
//! Each field is evaluated once, in the order written, and bound to a local.
//! The first call pairs the first two fields, and each later call pairs the
//! record built so far with the next field:
//!
//! ```text
//! f(f(x, y, |a, b| {a, b}), z, |{a, b}, c| {a, b, c})
//! ```
//!
//! The calls are checked like any others, so any function that fits them can
//! build records. A field named `_` is passed to the function, but the lambdas
//! leave it out of the record.

use super::labels::Label;
use super::{ClauseResolver, NameError, PassError, Symbol, error, h, s};

impl ClauseResolver<'_> {
    pub(super) fn built(
        &mut self,
        span: s::Span,
        function: s::ExprId,
        record: s::ExprId,
    ) -> Result<h::ExprKind, PassError> {
        let tree = self.tree;
        if !names_a_function(tree, function) {
            return Err(error(
                self.module,
                tree[function].span,
                NameError::BuilderFunction,
            ));
        }
        let fields = match tree[record].kind {
            s::ExprKind::Record(fields) => &tree[fields],
            s::ExprKind::Update(..) => {
                return Err(error(
                    self.module,
                    tree[record].span,
                    NameError::BuilderBase,
                ));
            }
            _ => unreachable!("the parser reads a record after a builder's `.`"),
        };
        if fields.len() < 2 {
            return Err(error(
                self.module,
                tree[record].span,
                NameError::BuilderFields {
                    count: fields.len(),
                },
            ));
        }
        let wild = self.symbols.intern("_");
        let mut built = Vec::with_capacity(fields.len());
        let mut bindings = Vec::with_capacity(fields.len());
        for field in fields {
            let [written] = tree[field.path] else {
                return Err(error(
                    self.module,
                    tree[record].span,
                    NameError::NestedFieldOutsideUpdate,
                ));
            };
            let name = self.symbols.intern(written.text(self.source));
            let earlier = built.iter().position(|field: &Built| field.name == name);
            if let Some(earlier) = earlier.filter(|_| name != wild) {
                let problem = NameError::RepeatedField {
                    field: written.text(self.source).to_owned(),
                    first: tree.get(fields[earlier].path, 0).0,
                };
                return Err(error(self.module, written.0, problem));
            }
            let value = self.expr(field.value)?;
            let local = self.fresh_local();
            let kept = name != wild;
            built.push(Built {
                name,
                label: kept
                    .then(|| self.scope.label(written, name, self.symbols))
                    .flatten(),
                kept,
                local,
                span: value.span,
            });
            bindings.push(h::Binding {
                pattern: h::Pattern::Bind(local),
                pattern_span: written.0,
                value,
            });
        }
        let mut so_far = self
            .sites
            .expr(built[0].span, h::ExprKind::Local(built[0].local));
        self.sites.build_field(so_far.site, built[0].name);
        for added in 1..built.len() {
            let earlier: Vec<_> = built[..added]
                .iter()
                .filter(|field| field.kept)
                .map(|field| (field, self.fresh_local()))
                .collect();
            let built_so_far = if added == 1 {
                earlier
                    .first()
                    .map_or(h::Pattern::Wild, |&(_, local)| h::Pattern::Bind(local))
            } else {
                h::Pattern::Record(
                    earlier
                        .iter()
                        .flat_map(|&(field, local)| {
                            let label = field.label.map(|label| (label.beside, label.pattern()));
                            std::iter::once((field.name, h::Pattern::Bind(local))).chain(label)
                        })
                        .collect(),
                    false,
                )
            };
            let next = built[added]
                .kept
                .then(|| (&built[added], self.fresh_local()));
            let fields = earlier
                .iter()
                .copied()
                .chain(next)
                .flat_map(|(field, local)| {
                    let value = self.sites.expr(span, h::ExprKind::Local(local));
                    let label = field
                        .label
                        .map(|label| (label.beside, label.value(span, self.sites)));
                    std::iter::once((field.name, value)).chain(label)
                })
                .collect();
            let record = self.sites.expr(span, h::ExprKind::Record(fields));
            let added_value = next.map_or(h::Pattern::Wild, |(_, local)| h::Pattern::Bind(local));
            let combine = self.sites.expr(
                span,
                h::ExprKind::Lambda(vec![built_so_far, added_value], Box::new(record)),
            );
            let field = self
                .sites
                .expr(built[added].span, h::ExprKind::Local(built[added].local));
            self.sites.build_field(field.site, built[added].name);
            let callee = self.expr(function)?;
            so_far = self.sites.expr(
                span,
                h::ExprKind::Call(Box::new(callee), vec![so_far, field, combine]),
            );
            self.sites.build(so_far.site);
        }
        Ok(h::ExprKind::Block(Box::new(h::Body {
            bindings,
            result: so_far,
        })))
    }
}

/// A builder's field, bound to `local` before the first call.
struct Built {
    name: Symbol,
    label: Option<Label>,
    /// False for a field named `_`, which is passed to the function but left
    /// out of the record.
    kept: bool,
    local: h::LocalId,
    span: s::Span,
}

/// Returns whether `function` is a name or a path to one. The calls can repeat
/// such an expression without evaluating anything twice.
fn names_a_function(tree: &s::Tree, function: s::ExprId) -> bool {
    match tree[function].kind {
        s::ExprKind::Name(_) => true,
        s::ExprKind::Member(head, _) => names_a_function(tree, head),
        _ => false,
    }
}
