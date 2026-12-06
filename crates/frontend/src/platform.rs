//! [`Platform`] carries the selected host interface and debug mode.
//!
//! The frontend needs routine names and consumption rules to check host
//! calls. Target representation and image generation belong below Barb.

#[derive(Clone, Debug)]
pub struct Platform {
    name: String,
    routines: Vec<Routine>,
    debug: DebugMode,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Routine {
    pub name: String,
    /// A value of a resource type must be consumed exactly once.
    pub effect: ResourceEffect,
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

/// The effect applies to the routine's first argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceEffect {
    Retain,
    Consume,
}

impl Platform {
    /// The target's host module is `hosts/<name>.fn` in the standard package.
    #[must_use]
    pub fn new(name: impl Into<String>, routines: impl IntoIterator<Item = Routine>) -> Self {
        Self {
            name: name.into(),
            routines: routines.into_iter().collect(),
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
    pub fn routine(&self, name: &str) -> Option<&Routine> {
        self.routines.iter().find(|routine| routine.name == name)
    }
}
