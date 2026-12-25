//! [`Platform`] holds the name of the selected target and the options that the
//! frontend needs.
//!
//! The layout of values and the format of images belong to the stages after
//! Barb.

#[derive(Clone, Debug)]
pub struct Platform {
    name: String,
    debug: DebugMode,
    source_locations: bool,
    longest_list: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DebugMode {
    Disabled,
    Enabled,
}

impl Platform {
    /// Selects a target by name. Its package is `targets/<name>` beside the
    /// standard one.
    #[must_use]
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            debug: DebugMode::Disabled,
            source_locations: false,
            longest_list: None,
        }
    }

    /// Makes `dbg` write to standard error, as in `faun run` and `faun test`.
    #[must_use]
    pub const fn with_debug(mut self) -> Self {
        self.debug = DebugMode::Enabled;
        self
    }

    /// Keeps the source location of each expression in Barb. `--symbols` and
    /// `faun emit storage` need them.
    #[must_use]
    pub const fn with_source_locations(mut self) -> Self {
        self.source_locations = true;
        self
    }

    /// Sets the length of the longest list that the target can store. A longer
    /// list literal is an error.
    #[must_use]
    pub const fn with_longest_list(mut self, longest: Option<u64>) -> Self {
        self.longest_list = longest;
        self
    }

    pub(crate) const fn longest_list(&self) -> Option<u64> {
        self.longest_list
    }

    pub(crate) const fn source_locations(&self) -> bool {
        self.source_locations
    }

    #[must_use]
    pub const fn debug(&self) -> DebugMode {
        self.debug
    }

    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }
}
