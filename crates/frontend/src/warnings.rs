//! What the compiler warns of, and how each warning is worded.
//!
//! A stage adds a [`Warning`] with its facts to the [`Warnings`] of the
//! [`Context`](crate::context::Context) and goes on. Only this file writes
//! sentences, by `docs/compiler/diagnostics.md`. `docs/compiler/lints.md` says what deserves
//! a warning.

use faun_syntax::ERRORS_SHOWN;
use rustc_hash::FxHashSet as HashSet;

use crate::diagnostic::{Advised, Diagnostic, ModuleSite, Unplaced};
use crate::{ModuleId, Source, Symbol};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Warning {
    /// Nothing reads a name that a line binds.
    UnusedBinding { name: String, kind: UnusedBinding },
    /// A line is a `Result` alone.
    IgnoredResult,
    /// A line is `x = x`.
    SelfBinding { name: String },
    UnusedImport {
        name: String,
        /// The type imported. Inference may need its methods in scope where no
        /// code names it.
        provides: Option<Symbol>,
    },
    /// Neither an export, `main!`, a method nor an expectation reaches a
    /// definition.
    UnusedDefinition { name: String },
    /// A pattern in an `is` matches every value.
    CertainTest { instead: InsteadOfTest },
    /// An expectation's two sides are written alike.
    SelfComparison,
    /// An expectation is `True` whatever the code does.
    CertainExpectation,
    /// A `dbg` is in a build without `--debug`.
    SilentDbg,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum InsteadOfTest {
    Nothing,
    /// The line that binds the pattern's names, `(a, _) = pair`.
    Binding(String),
    /// The pattern binds names, and has alternatives, as no binding can.
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnusedBinding {
    /// The name is all the line binds.
    Whole,
    /// The rest of the line must stay, as in `(x, _) = pair` or the result of
    /// an effect.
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
            Warning::IgnoredResult => Self::from("this `Result` is ignored")
                .help("pass its error on with `?`, or discard it: `_ = …`"),
            Warning::SelfBinding { name } => {
                Self::from(format!("this line binds `{name}` to itself")).help("remove the line")
            }
            Warning::UnusedImport { name, .. } => {
                Self::from(format!("this import of `{name}` is unused")).help("remove it")
            }
            Warning::UnusedDefinition { name } => {
                Self::from(format!("this definition of `{name}` is unused"))
                    .help(format!("remove it, or name it `_{name}`"))
            }
            Warning::CertainTest { instead } => {
                let warning = Self::from("this test is always true");
                match instead {
                    InsteadOfTest::Nothing => warning.help("remove the test"),
                    InsteadOfTest::Binding(line) => {
                        warning.help(format!("write a binding on its own line: `{line}`"))
                    }
                    InsteadOfTest::Unknown => warning,
                }
            }
            Warning::SelfComparison => Self::from("this expectation compares a value with itself")
                .help("compare it with the value it should be, or call `equals` to test that"),
            Warning::CertainExpectation => Self::from("this expectation is always true")
                .help("remove the `True`, or the expectation"),
            Warning::SilentDbg => Self::from("this `dbg` writes nothing without `--debug`")
                .help("remove it, or pass `--debug`"),
            Warning::UnusedBinding { name, kind } => unused_binding(&name, kind),
        }
    }
}

fn unused_binding(name: &str, kind: UnusedBinding) -> Unplaced {
    let warning = Unplaced::from(format!("this binding of `{name}` is unused"));
    match kind {
        UnusedBinding::Whole => warning.help(format!("remove the line, or name it `_{name}`")),
        UnusedBinding::Part => warning.help(format!("name it `_{name}`")),
        UnusedBinding::Field => warning.help(format!(
            "write `{name}: _`, or leave the field out with `*`"
        )),
        UnusedBinding::Again => warning.label("bound again here").help(format!(
            "read `{name}` after this line, or remove the binding"
        )),
        UnusedBinding::AgainInBranch => warning.label("bound again here").help(format!(
            "bind the branch result to keep the new value: `{name} = if … then … else {name}`"
        )),
    }
}

/// A type whose method inference chose for an unknown receiver, because
/// `module` has the type in scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct VisibleOwner {
    pub(crate) module: ModuleId,
    pub(crate) owner: Symbol,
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

    /// Drops the warnings of imports that inference turned out to need.
    pub(crate) fn keep_imports(&mut self, needed: &HashSet<VisibleOwner>) {
        self.0
            .retain(|PlacedWarning { at, warning }| match warning {
                Warning::UnusedImport {
                    provides: Some(owner),
                    ..
                } => !needed.contains(&VisibleOwner {
                    module: at.module,
                    owner: *owner,
                }),
                _ => true,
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
