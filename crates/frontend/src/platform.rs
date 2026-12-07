//! [`Platform`] carries the selected target's name and debug mode.
//!
//! The frontend needs to know which routines consume a resource to check the
//! calls of them. Target representation and image generation belong below Barb.

#[derive(Clone, Debug)]
pub struct Platform {
    name: String,
    /// Each uses up its first argument, whose type is so a resource.
    consuming: Vec<String>,
    debug: DebugMode,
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
    /// The target's host module is `hosts/<name>.fn` in the standard package,
    /// and its system module `systems/<name>.fn`.
    #[must_use]
    pub fn new(name: impl Into<String>, consuming: impl IntoIterator<Item = String>) -> Self {
        Self {
            name: name.into(),
            consuming: consuming.into_iter().collect(),
            debug: DebugMode::Disabled,
        }
    }

    /// With debugging enabled, `dbg` writes to standard error.
    #[must_use]
    pub const fn with_debug(mut self, debug: DebugMode) -> Self {
        self.debug = debug;
        self
    }

    #[must_use]
    pub const fn debug(&self) -> DebugMode {
        self.debug
    }

    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    #[must_use]
    pub fn consumes(&self, routine: &str) -> bool {
        self.consuming.iter().any(|name| name == routine)
    }
}
