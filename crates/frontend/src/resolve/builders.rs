//! Expand a record builder, `f <- {a: x, b: y, c: z}`, into calls of `f`.
//!
//! Each field is evaluated once, in the order written, and bound to a local.
//! The first call pairs the first two fields, and each later call pairs the
//! record built so far with the next field:
//!
//! ```text
//! f(f(x, y, |a, b| {a, b}), z, |{a, b}, c| {a, b, c})
//! ```
//!
//! The calls are checked as any others, so any function that the calls fit
//! builds records.

use super::{ClauseResolver, PassError, ResolveError, Symbol, error, h, repeated, s};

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
                ResolveError::BuilderFunction,
            ));
        }
        let fields = match tree[record].kind {
            s::ExprKind::Record(fields) => &tree[fields],
            s::ExprKind::Update(..) => {
                return Err(error(
                    self.module,
                    tree[record].span,
                    ResolveError::BuilderBase,
                ));
            }
            _ => unreachable!("the parser reads a record after `<-`"),
        };
        if fields.len() < 2 {
            return Err(error(
                self.module,
                tree[record].span,
                ResolveError::BuilderFields {
                    count: fields.len(),
                },
            ));
        }
        let mut names: Vec<Symbol> = Vec::with_capacity(fields.len());
        let mut bindings = Vec::with_capacity(fields.len());
        let mut values = Vec::with_capacity(fields.len());
        for field in fields {
            let [written] = tree[field.path] else {
                return Err(error(
                    self.module,
                    tree[record].span,
                    ResolveError::NestedFieldOutsideUpdate,
                ));
            };
            let name = self.symbols.intern(written.text(self.source));
            if names.contains(&name) {
                return Err(repeated(self.module, written.0, written.text(self.source)));
            }
            names.push(name);
            let value = self.expr(field.value)?;
            let local = self.fresh_local();
            values.push((local, value.span));
            bindings.push(h::Binding {
                pattern: h::Pattern::Bind(local),
                pattern_span: written.0,
                value,
            });
        }
        let (first, first_span) = values[0];
        let mut so_far = self.sites.expr(first_span, h::ExprKind::Local(first));
        self.sites.build_field(so_far.site, names[0]);
        for added in 1..names.len() {
            let (value, value_span) = values[added];
            let earlier: Vec<_> = names[..added]
                .iter()
                .map(|&name| (name, self.fresh_local()))
                .collect();
            let next = self.fresh_local();
            let built_so_far = match earlier.as_slice() {
                [(_, local)] => h::Pattern::Bind(*local),
                _ => h::Pattern::Record(
                    earlier
                        .iter()
                        .map(|&(name, local)| (name, h::Pattern::Bind(local)))
                        .collect(),
                    false,
                ),
            };
            let fields = earlier
                .iter()
                .copied()
                .chain([(names[added], next)])
                .map(|(name, local)| (name, self.sites.expr(span, h::ExprKind::Local(local))))
                .collect();
            let record = self.sites.expr(span, h::ExprKind::Record(fields));
            let combine = self.sites.expr(
                span,
                h::ExprKind::Lambda(vec![built_so_far, h::Pattern::Bind(next)], Box::new(record)),
            );
            let field = self.sites.expr(value_span, h::ExprKind::Local(value));
            self.sites.build_field(field.site, names[added]);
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

/// Whether `function` is a name or a path to one, which the calls may
/// repeat without evaluating anything twice.
fn names_a_function(tree: &s::Tree, function: s::ExprId) -> bool {
    match tree[function].kind {
        s::ExprKind::Name(_) => true,
        s::ExprKind::Member(head, _) => names_a_function(tree, head),
        _ => false,
    }
}
