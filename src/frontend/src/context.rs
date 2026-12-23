//! [`Context`] contains source and symbol data shared across compiler stages.
//!
//! Stage-specific trees refer to that data rather than copying it.
//! The context only grows as stages add names and sites.

use crate::ast::Span;
use crate::blessed::PreludeIds;
use crate::diagnostic::{Diagnostic, Location};
use crate::hir as h;
use crate::host::HostIds;
use crate::pass_errors::PassErrors;
use crate::warnings::Warnings;
use crate::{ModuleId, Source, SourceId, Sources, Symbols};

#[derive(Clone, Debug)]
pub struct Context {
    pub sources: Sources,
    pub symbols: Symbols,
    pub(crate) sites: h::Sites,
    pub(crate) module_sources: Vec<SourceId>,
    /// Compilation includes every definition in the entry's package.
    pub package: Vec<ModuleId>,
    /// Only the target's package can declare what the target provides.
    pub target: Vec<ModuleId>,
    pub prelude: PreludeIds,
    /// The host is absent while checking the standard package alone.
    pub host: Option<HostIds>,
    pub(crate) warnings: Warnings,
}

impl Context {
    /// Returns the selected host's ABI identities.
    ///
    /// # Panics
    /// Panics if the host has not been loaded.
    #[must_use]
    pub const fn host(&self) -> &HostIds {
        self.host.as_ref().expect("the host is loaded")
    }

    /// Places a message at a span in a loaded module.
    ///
    /// # Panics
    /// Panics if `module` is outside this program.
    #[must_use]
    pub fn diagnostic(&self, module: ModuleId, span: Span, message: String) -> Diagnostic {
        Diagnostic::new(message).at(self.source(module), span)
    }

    pub(crate) fn take_warnings(&mut self) -> Vec<Diagnostic> {
        std::mem::take(&mut self.warnings)
            .into_diagnostics(&self.package, |module| self.source(module))
    }

    /// Attach source text only when a pass fails.
    pub(crate) fn report<T>(
        &self,
        result: Result<T, impl Into<PassErrors>>,
    ) -> Result<T, Diagnostic> {
        result.map_err(|errors| errors.into().into_diagnostic(|module| self.source(module)))
    }

    /// Resolves a source span in a loaded module.
    ///
    /// # Panics
    /// Panics if `module` is outside this program.
    #[must_use]
    pub fn location(&self, module: ModuleId, span: Span) -> Location {
        Location::of(self.source(module), span)
    }

    /// The source of a loaded module. Public for tools, which read what
    /// checking drops, such as comments.
    ///
    /// # Panics
    /// Panics if `module` is outside this program.
    #[must_use]
    pub fn source(&self, module: ModuleId) -> &Source {
        self.sources
            .get(self.module_sources[module.index()])
            .expect("a resolved module has a source")
    }
}
