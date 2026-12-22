//! [`Platform`] carries the selected target's name and debug mode.
//!
//! Target representation and image generation belong below Barb.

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

impl From<bool> for DebugMode {
    fn from(enabled: bool) -> Self {
        if enabled {
            Self::Enabled
        } else {
            Self::Disabled
        }
    }
}

impl Platform {
    /// The target's package is `targets/<name>` beside the standard one.
    #[must_use]
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            debug: DebugMode::Disabled,
            source_locations: false,
            longest_list: None,
        }
    }

    /// With debugging enabled, `debug` writes to standard error.
    #[must_use]
    pub const fn with_debug(mut self, debug: DebugMode) -> Self {
        self.debug = debug;
        self
    }

    /// Preserve source occurrences for diagnostics about optimized layouts.
    #[must_use]
    pub const fn with_source_locations(mut self) -> Self {
        self.source_locations = true;
        self
    }

    /// A list literal with more elements than the target's longest list is
    /// refused where it is written.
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
