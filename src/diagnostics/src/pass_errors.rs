//! [`PassErrors`] collects a pass's errors and reports them as one diagnostic.

use crate::diagnostic::{Advised as _, Diagnostic, PassError};
use crate::{ModuleId, Source};
use std::collections::BTreeSet;

/// The most errors that are shown for a file or a pass.
pub const ERRORS_SHOWN: usize = 20;

#[derive(Debug, Default)]
pub struct PassErrors(Vec<PassError>);

impl PassErrors {
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn add(&mut self, errors: impl Into<Self>) {
        self.0.append(&mut errors.into().0);
    }

    /// Returns a successful result's value and collects a failed one's errors.
    pub fn collect<T>(&mut self, result: Result<T, impl Into<Self>>) -> Option<T> {
        result.map_err(|errors| self.add(errors)).ok()
    }

    #[must_use]
    pub fn map(self, change: impl FnMut(PassError) -> PassError) -> Self {
        Self(self.0.into_iter().map(change).collect())
    }

    /// # Errors
    /// Returns the errors that were collected, if any.
    pub fn finish(self) -> Result<(), Self> {
        if self.is_empty() { Ok(()) } else { Err(self) }
    }

    /// # Panics
    /// Panics if no error was collected.
    pub fn into_diagnostic<'s>(mut self, source: impl Fn(ModuleId) -> &'s Source) -> Diagnostic {
        self.0.sort_by_key(|error| (error.at.module, error.at.span));
        // A derived definition repeats the errors of the one it comes from.
        self.0.dedup_by_key(|error| error.at);
        self.join_repeated(&source);
        let count = self.0.len();
        let mut diagnostics = self
            .0
            .into_iter()
            .take(ERRORS_SHOWN)
            .map(|error| error.into_diagnostic(&source));
        let mut first = diagnostics.next().expect("a failed pass has an error");
        first.also = diagnostics.collect();
        if count > ERRORS_SHOWN {
            first = first.note(format!(
                "these are the first {ERRORS_SHOWN} of {count} errors"
            ));
        }
        first
    }

    /// Joins errors that one change fixes. The first error is kept and gets a
    /// note with the lines of the others. An error with a rewrite is not joined
    /// to an earlier one, because the rewrite shows that error's own code.
    fn join_repeated<'s>(&mut self, source: impl Fn(ModuleId) -> &'s Source) {
        let mut kept: Vec<PassError> = Vec::with_capacity(self.0.len());
        let mut repeats: Vec<Vec<PassError>> = Vec::with_capacity(self.0.len());
        for error in self.0.drain(..) {
            let first = kept.iter().position(|first| {
                error.advice.has_one_fix
                    && error.rewrite.is_none()
                    && first.at.module == error.at.module
                    && first.message == error.message
            });
            if let Some(first) = first {
                repeats[first].push(error);
            } else {
                kept.push(error);
                repeats.push(Vec::new());
            }
        }
        self.0 = kept
            .into_iter()
            .zip(repeats)
            .map(|(error, repeats)| {
                let text = source(error.at.module).text();
                name_lines(error, &repeats, text)
            })
            .collect();
    }
}

/// Adds a note with the lines of `repeats`, except the line of `error` itself.
fn name_lines(error: PassError, repeats: &[PassError], text: &str) -> PassError {
    let line = |error: &PassError| {
        let start = usize::try_from(error.at.span.start).expect("u32 fits usize");
        text[..start].matches('\n').count() + 1
    };
    let own = line(&error);
    let lines: BTreeSet<_> = repeats.iter().map(line).collect();
    let lines: Vec<_> = lines.into_iter().filter(|&line| line != own).collect();
    match lines[..] {
        [] => error,
        [line] => error.note(format!("line {line} has the same error")),
        [first, second] => error.note(format!("lines {first} and {second} have the same error")),
        [first, .., last] => error.note(format!(
            "{} more lines have the same error, from line {first} to line {last}",
            lines.len()
        )),
    }
}

impl From<Vec<PassError>> for PassErrors {
    fn from(errors: Vec<PassError>) -> Self {
        Self(errors)
    }
}

impl From<PassError> for PassErrors {
    fn from(error: PassError) -> Self {
        Self(vec![error])
    }
}
