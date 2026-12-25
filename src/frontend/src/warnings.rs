//! Collects the compiler's warnings.
//!
//! A stage adds a [`Warning`] to the [`Warnings`] of the
//! [`Context`](crate::context::Context) and continues.

use faun_diagnostics::ERRORS_SHOWN;
use faun_diagnostics::warnings::{Warning, last_shown};
use rustc_hash::FxHashSet as HashSet;

use crate::diagnostic::{Diagnostic, ModuleSite};
use crate::{ModuleId, Source, Symbol};

/// A type whose method inference chose for a receiver of unknown type. It
/// considered the type because `module` has it in scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct VisibleOwner {
    pub(crate) module: ModuleId,
    pub(crate) owner: Symbol,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Warnings(Vec<PlacedWarning>);

#[derive(Clone, Debug)]
struct PlacedWarning {
    at: ModuleSite,
    warning: Warning,
    /// The type that an unused import names. Inference may need the type's
    /// methods in scope even if no code names the type.
    provides: Option<Symbol>,
}

impl Warnings {
    pub(crate) fn add(&mut self, at: ModuleSite, warning: Warning) {
        self.0.push(PlacedWarning {
            at,
            warning,
            provides: None,
        });
    }

    /// Adds a warning unless the code at `at` already has one. The earlier
    /// warning says more.
    pub(crate) fn add_unless_warned(&mut self, at: ModuleSite, warning: Warning) {
        if self.0.iter().all(|earlier| earlier.at != at) {
            self.add(at, warning);
        }
    }

    /// Warns of an unused import of `name`. If `name` is a type, `provides` is
    /// that type.
    pub(crate) fn add_unused_import(
        &mut self,
        at: ModuleSite,
        name: String,
        provides: Option<Symbol>,
    ) {
        self.0.push(PlacedWarning {
            at,
            warning: Warning::UnusedImport { name },
            provides,
        });
    }

    /// Drops the warnings of imports that inference turned out to need.
    pub(crate) fn keep_imports(&mut self, needed: &HashSet<VisibleOwner>) {
        self.0.retain(|PlacedWarning { at, provides, .. }| {
            provides.is_none_or(|owner| {
                !needed.contains(&VisibleOwner {
                    module: at.module,
                    owner,
                })
            })
        });
    }

    /// Returns the warnings of the package's own modules, in source order. The
    /// rest are left out, because the reader can't fix a dependency.
    pub(crate) fn into_diagnostics<'s>(
        mut self,
        package: &[ModuleId],
        source: impl Fn(ModuleId) -> &'s Source,
    ) -> Vec<Diagnostic> {
        self.0
            .retain(|warning| package.contains(&warning.at.module));
        self.0
            .sort_by_key(|warning| (warning.at.module, warning.at.span));
        let count = self.0.len();
        let mut diagnostics: Vec<_> = self
            .0
            .into_iter()
            .take(ERRORS_SHOWN)
            .map(|PlacedWarning { at, warning, .. }| {
                warning.at(at).into_diagnostic(&source).into_warning()
            })
            .collect();
        if count > ERRORS_SHOWN
            && let Some(last) = diagnostics.pop()
        {
            diagnostics.push(last_shown(last, count));
        }
        diagnostics
    }
}
