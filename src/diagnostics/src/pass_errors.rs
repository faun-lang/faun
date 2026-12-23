//! [`PassErrors`] collects a pass's errors and reports them as one diagnostic.

use crate::diagnostic::{Diagnostic, PassError};
use crate::{ModuleId, Source};

/// How many errors of a file or a pass are shown.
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
