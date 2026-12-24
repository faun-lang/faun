//! Collects what the compiler warns of.
//!
//! A stage adds a [`Warning`] with its facts to the [`Warnings`] of the
//! [`Context`](crate::context::Context) and goes on.

use faun_diagnostics::ERRORS_SHOWN;
use faun_diagnostics::warnings::{Warning, last_shown};
use rustc_hash::FxHashSet as HashSet;

use crate::diagnostic::{Diagnostic, Message, ModuleSite};
use crate::{ModuleId, Source, Symbol};

/// A type whose method inference chose for an unknown receiver, because
/// `module` has the type in scope.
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
    /// The type an unused import names. Inference may need its methods in
    /// scope where no code names it.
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

    /// Leaves out a warning of code that has one, which says more.
    pub(crate) fn add_unless_warned(&mut self, at: ModuleSite, warning: Warning) {
        if self.0.iter().all(|earlier| earlier.at != at) {
            self.add(at, warning);
        }
    }

    /// Warns of an import of `name`, the type `provides` where it is one.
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

    /// The warnings of the package's own modules, in source order. A reader
    /// cannot fix a dependency.
    pub(crate) fn into_diagnostics<'s>(
        mut self,
        package: &[ModuleId],
        source: impl Fn(ModuleId) -> &'s Source,
    ) -> Vec<Diagnostic> {
        self.0
            .retain(|warning| package.contains(&warning.at.module));
        self.0
            .sort_by_key(|warning| (warning.at.module, warning.at.span));
        // A lambda bound to a name is resolved again at each use.
        self.0
            .dedup_by(|again, first| again.at == first.at && again.warning == first.warning);
        let count = self.0.len();
        let mut diagnostics: Vec<_> = self
            .0
            .into_iter()
            .take(ERRORS_SHOWN)
            .map(|PlacedWarning { at, warning, .. }| {
                Message::from(warning)
                    .at(at.module, at.span)
                    .into_diagnostic(&source)
                    .into_warning()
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
