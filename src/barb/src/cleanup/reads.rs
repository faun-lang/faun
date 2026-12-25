//! Track where each local is used, going backwards through a body.

use rustc_hash::FxHashMap as HashMap;

use super::super::Local;
use super::ArmOf;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Read {
    /// Only this arm uses the local.
    InArm(ArmOf),
    /// The body uses the local outside any arm, or several arms use it.
    Here,
}

pub(super) struct Reads {
    /// An unused local has no entry.
    by_local: HashMap<Local, Read>,
    /// The number of locals in scope at this point in the body.
    level: Local,
}

impl Reads {
    pub(super) fn at(level: Local) -> Self {
        Self {
            by_local: HashMap::default(),
            level,
        }
    }

    pub(super) const fn level(&self) -> Local {
        self.level
    }

    pub(super) fn add(&mut self, local: Local, read: Read) {
        self.by_local
            .entry(local)
            .and_modify(|known| {
                if *known != read {
                    *known = Read::Here;
                }
            })
            .or_insert(read);
    }

    /// Record `read` for the locals that `arm` uses from outside itself.
    pub(super) fn add_arm(&mut self, arm: Self, read: Read) {
        for local in arm.by_local.into_keys() {
            if local < self.level {
                self.add(local, read);
            }
        }
    }

    pub(super) fn bind(&mut self, count: usize) {
        self.level = self.level.offset(count);
    }

    /// Remove the last local from scope and return where it was used.
    pub(super) fn unbind(&mut self) -> Option<Read> {
        self.level = Local::at(self.level.index() - 1);
        self.by_local.remove(&self.level)
    }
}
