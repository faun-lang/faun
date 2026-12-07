//! What the compiler warns of, and how each warning is worded.
//!
//! A stage adds a [`Warning`] with its facts to the [`Warnings`] of the
//! [`Context`](crate::context::Context) and goes on. Only this file writes
//! sentences, by `notes/diagnostics.md`. `notes/lints.md` says what deserves
//! a warning.

use faun_syntax::ERRORS_SHOWN;

use crate::diagnostic::{Advised, Diagnostic, ModuleSite, Unplaced};
use crate::{ModuleId, Source};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Warning {
    /// Nothing reads a name that a line binds.
    UnusedBinding { name: String, kind: UnusedBinding },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnusedBinding {
    /// The name is all the line binds.
    Whole,
    /// As [`Self::Whole`], to the result of an effect, which must stay.
    EffectResult,
    /// The name is one of a pattern's, as in `(x, _) = pair`.
    Part,
    /// The name is also the field's, as in `{x, *} = point`.
    Field,
    Again,
    /// The branch or lambda that binds the name again ends, and the new value
    /// with it.
    AgainInBranch,
}

impl From<Warning> for Unplaced {
    fn from(warning: Warning) -> Self {
        match warning {
            Warning::UnusedBinding { name, kind } => {
                let warning = Self::from(format!("this binding of `{name}` is unused"));
                match kind {
                    UnusedBinding::Whole => {
                        warning.help(format!("remove the line, or name it `_{name}`"))
                    }
                    UnusedBinding::EffectResult => {
                        warning.help(format!("remove `{name} =`, or name it `_{name}`"))
                    }
                    UnusedBinding::Part => warning.help(format!("name it `_{name}`")),
                    UnusedBinding::Field => {
                        warning.help(format!("write `{name}: _`, or leave the field out with `*`"))
                    }
                    UnusedBinding::Again => warning
                        .label("bound again here")
                        .help(format!("read `{name}` after this line, or remove the binding")),
                    UnusedBinding::AgainInBranch => {
                        warning.label("bound again here").help(format!(
                            "bind the branch result to keep the new value: `{name} = if … then … else {name}`"
                        ))
                    }
                }
            }
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct Warnings(Vec<PlacedWarning>);

#[derive(Debug)]
struct PlacedWarning {
    at: ModuleSite,
    warning: Warning,
}

impl Warnings {
    pub(crate) fn add(&mut self, at: ModuleSite, warning: Warning) {
        self.0.push(PlacedWarning { at, warning });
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
        let count = self.0.len();
        let mut diagnostics: Vec<_> = self
            .0
            .into_iter()
            .take(ERRORS_SHOWN)
            .map(|PlacedWarning { at, warning }| {
                Unplaced::from(warning)
                    .at(at.module, at.span)
                    .into_diagnostic(&source)
                    .into_warning()
            })
            .collect();
        if count > ERRORS_SHOWN
            && let Some(last) = diagnostics.pop()
        {
            diagnostics.push(last.note(format!(
                "these are the first {ERRORS_SHOWN} of {count} warnings"
            )));
        }
        diagnostics
    }
}
