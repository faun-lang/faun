//! Builds the `close!` call that an error suggests, with the name that the
//! source gives the resource.

use super::{Closable, ExprKind, Facts, Instance, LocalId, Place, Type, d};
use crate::Symbol;
use crate::ast::Span;
use crate::check::{Ty, View};
use crate::specialize::{Pattern, TypeKind};
use crate::typed as t;
use faun_diagnostics::resources::{CloseCall, CloseResult};

impl Facts<'_> {
    /// Returns the result type of the method `close!` of `ty`, if the type has
    /// one that takes only the value.
    pub(super) fn closing(&self, ty: Type) -> Option<Ty> {
        let TypeKind::Named(owner, _) = ty.kind() else {
            return None;
        };
        let function = self.declared.functions.iter().find(|function| {
            let member = self.spelled(function.name).strip_suffix(".close!");
            member == Some(self.spelled(*owner))
        })?;
        match function.scheme.ty.view() {
            View::Function([parameter], result) => match parameter.view() {
                View::Named(name, _) if name == *owner => Some(result),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn close_call(&self, function: usize, closable: &Closable) -> Option<CloseCall> {
        let result = match self.closing(closable.ty)?.view() {
            View::Named(name, [_, error]) if name == self.result => {
                if self.returns_error(function, *error) {
                    CloseResult::Propagated
                } else {
                    CloseResult::Ignored
                }
            }
            _ => CloseResult::Nothing,
        };
        let name = self.name_of(function, closable.local);
        Some(CloseCall { name, result })
    }

    /// Returns whether the function can return every tag of `error` with `?`.
    fn returns_error(&self, function: usize, error: Ty) -> bool {
        let TypeKind::Named(name, arguments) =
            self.program.functions[function].key.signature.result.kind()
        else {
            return false;
        };
        let ([_, returned], View::Variants(tags, _)) = (arguments.as_slice(), error.view()) else {
            return false;
        };
        let TypeKind::Variants(returned) = returned.kind() else {
            return false;
        };
        let is_returned = |tag: Symbol| returned.iter().any(|(each, _)| *each == tag);
        *name == self.result && tags.iter().all(|(tag, _)| is_returned(*tag))
    }

    /// Returns the place where the source names `local`: its first use, or its
    /// binding if nothing uses it.
    fn name_of(&self, function: usize, local: LocalId) -> Option<Span> {
        let function = &self.program.functions[function];
        let d::Definition::Body(clauses) = &function.definition else {
            return None;
        };
        let mut name = None;
        let mut bound = None;
        let mut find = |binding: &d::Binding| {
            if matches!(binding.pattern, Pattern::Bind(each) if each == local) {
                bound = Some(super::place(&binding.value));
            }
        };
        for clause in clauses {
            clause.body.bindings.iter().for_each(&mut find);
            for expression in clause.exprs() {
                expression.for_each_within(&mut |inner| match &inner.kind {
                    ExprKind::Local(each) if *each == local => {
                        name.get_or_insert(inner.span);
                    }
                    ExprKind::Block(block) => block.bindings.iter().for_each(&mut find),
                    _ => {}
                });
            }
        }
        name.or_else(|| {
            let is_written = matches!(function.key.instance, Instance::Written);
            self.binding_name(bound.filter(|_| is_written)?)
        })
    }

    /// Returns the name that a line such as `name = value` binds to the value
    /// at `bound`.
    fn binding_name(&self, bound: Place) -> Option<Span> {
        let mut name = None;
        let mut find = |binding: &t::Binding| {
            let is_name = matches!(binding.pattern, t::Pattern::Bind(_));
            if binding.value.span == bound.span && is_name {
                name = Some(binding.pattern_span);
            }
        };
        let functions = self.declared.functions.iter();
        for function in functions.filter(|function| function.module == bound.module) {
            let t::Definition::Body(clauses) = &function.definition else {
                continue;
            };
            for clause in clauses {
                clause.body.bindings.iter().for_each(&mut find);
                for expression in clause.exprs() {
                    expression.for_each_within(&mut |inner| {
                        if let t::ExprKind::Block(block) = &inner.kind {
                            block.bindings.iter().for_each(&mut find);
                        }
                    });
                }
            }
        }
        name
    }
}
