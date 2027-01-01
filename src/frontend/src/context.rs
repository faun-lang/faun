//! [`Context`] contains the sources and symbols that the stages of the compiler
//! share.
//!
//! The trees of each stage refer to this data and don't copy it. Stages only
//! add names and sites to it.

use crate::ast::Span;
use crate::blessed::PreludeIds;
use crate::diagnostic::{Diagnostic, Location, PassError};
use crate::hir as h;
use crate::host::HostIds;
use crate::warnings::Warnings;
use crate::{ModuleId, Source, SourceId, Sources, Symbol, Symbols};
use faun_diagnostics::PassErrors;
use rustc_hash::FxHashMap as HashMap;

#[derive(Clone, Debug)]
pub struct Context {
    pub sources: Sources,
    pub symbols: Symbols,
    pub(crate) sites: h::Sites,
    pub(crate) module_sources: Vec<SourceId>,
    /// The modules of the entry's package. All their definitions are compiled.
    pub package: Vec<ModuleId>,
    /// Only the target's package can declare what the target provides.
    pub target: Vec<ModuleId>,
    /// The modules of the standard package and of those the host is made of.
    pub library: Vec<ModuleId>,
    pub prelude: PreludeIds,
    /// The host is absent while checking the standard package alone.
    pub host: Option<HostIds>,
    pub(crate) warnings: Warnings,
    /// Errors for lines whose value nothing reads. They are reported once the
    /// types are right.
    pub(crate) discarded: Vec<PassError>,
    /// The request that a call of each function is in a task, by the function's name.
    pub(crate) requests: HashMap<Symbol, Symbol>,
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

    pub(crate) fn take_warnings(&mut self) -> Vec<Diagnostic> {
        std::mem::take(&mut self.warnings)
            .into_diagnostics(&self.package, |module| self.source(module))
    }

    /// Turns the errors of a pass into a diagnostic, which includes source
    /// text.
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

    /// Returns the source of a loaded module. It's public for tools that need
    /// what checking drops, such as comments.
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
