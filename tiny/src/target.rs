use crate::ssa::{FunId, Ssa};

/// A kind of machine to compile for.
pub trait Target: Sync {
    /// The name that `--target` accepts: the architecture and the system, such
    /// as `x86_64-linux`.
    fn name(&self) -> &'static str;

    /// Starts an executable. `source` is the size of the main file in bytes,
    /// to estimate how much room the code needs.
    fn begin(&self, source: usize) -> Box<dyn Emitter>;

    /// Whether the system calls in `library/host` are those of this target. Without
    /// them a program can use its arguments, standard streams and memory.
    fn has_host(&self) -> bool {
        false
    }
}

/// Writes one executable.
pub trait Emitter {
    /// Adds a function. Number 0 is `main!`.
    ///
    /// Each function arrives once, in no particular order, and can call
    /// functions that arrive later. The compiler reuses the storage of
    /// `function` for the next one.
    ///
    /// If [`Ssa::constant`] is set, the function computes a constant. The
    /// program must run these once at startup, in the order they arrive.
    /// [`Inst::Global`](crate::ssa::Inst::Global) reads their results, and 1
    /// is the first.
    fn function(&mut self, id: FunId, function: &Ssa);

    /// Returns the whole executable, once every function has arrived.
    fn finish(&mut self) -> &[u8];
}

impl Emitter for Box<dyn Emitter> {
    fn function(&mut self, id: FunId, function: &Ssa) {
        (**self).function(id, function);
    }

    fn finish(&mut self) -> &[u8] {
        (**self).finish()
    }
}
