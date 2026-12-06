//! What the frontend reads of the target a program is compiled for.
//!
//! A target says a great deal more -- how wide its word is, what each
//! routine reads and leaves in a machine's terms, how its image is written
//! -- and all of that is the tiers below Barb's to read. The frontend reads
//! three things: which host module says what `Host` offers, which routines
//! the target answers for, and which of them use up what they are handed.
//! Beside them it reads one thing of the build rather than the target:
//! whether `dbg` writes.
//! Whoever drives the compile says those, from the target it chose.

/// What the frontend reads of a target.
#[derive(Clone, Debug)]
pub struct Platform {
    name: String,
    routines: Vec<Routine>,
    debug: DebugMode,
}

/// A routine a target answers for, as the frontend reads one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Routine {
    /// The one name it has: what a program writes, and what the target is
    /// asked by.
    pub name: String,
    /// Whether it uses up the first argument it is handed: a resource, such
    /// as an open file, of which nothing may be asked afterwards. A type
    /// some routine uses up is a resource, which a program must use up
    /// exactly once.
    pub effect: ResourceEffect,
}

/// Whether generated code emits debug output.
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

/// How a routine uses its first argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceEffect {
    Retain,
    Consume,
}

impl Platform {
    /// The target named `name`, whose host module is `hosts/<name>.fn`
    /// beside the standard package, answering for `routines`.
    #[must_use]
    pub fn new(name: impl Into<String>, routines: impl IntoIterator<Item = Routine>) -> Self {
        Self {
            name: name.into(),
            routines: routines.into_iter().collect(),
            debug: DebugMode::Disabled,
        }
    }

    /// The same, with each `dbg` writing what it is handed on standard
    /// error, as `--debug` asks: see `notes/forms/debugging.md`.
    #[must_use]
    pub const fn with_debug(mut self, debug: DebugMode) -> Self {
        self.debug = debug;
        self
    }

    /// Whether each `dbg` writes what it is handed.
    #[must_use]
    pub const fn debug(&self) -> DebugMode {
        self.debug
    }

    /// What names the target, and its host module.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The routine the target answers to by `name`.
    #[must_use]
    pub fn routine(&self, name: &str) -> Option<&Routine> {
        self.routines.iter().find(|routine| routine.name == name)
    }
}
