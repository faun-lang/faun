//! How a body reads the locals in scope, found from its end.

use rustc_hash::FxHashMap as HashMap;

use super::super::Local;
use super::ArmOf;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Read {
    /// Nowhere but in this arm.
    InArm(ArmOf),
    /// By an expression of the body itself, or in more than one arm.
    Here,
}

pub(super) struct Reads {
    /// A local that nothing reads has no entry.
    by_local: HashMap<Local, Read>,
    /// The level the next local takes.
    level: Local,
}

impl Reads {
    /// Of a body whose first binding takes `level`.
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

    /// Add `read` for each local of this body's scope that `arm` reads.
    pub(super) fn add_arm(&mut self, arm: Self, read: Read) {
        for local in arm.by_local.into_keys() {
            if local < self.level {
                self.add(local, read);
            }
        }
    }

    /// Bring the next `count` locals into scope.
    pub(super) fn bind(&mut self, count: usize) {
        self.level = self.level.offset(count);
    }

    /// Take the last local out of scope, with how the body reads it.
    pub(super) fn unbind(&mut self) -> Option<Read> {
        self.level = Local::at(self.level.index() - 1);
        self.by_local.remove(&self.level)
    }
}
