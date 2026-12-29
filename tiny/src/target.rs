use crate::ssa::{FunId, Ssa};

/// A kind of machine to compile for.
pub trait Target: Sync {
    /// The name that `--target` accepts: the architecture and the system, such
    /// as `x86_64-linux`.
    fn name(&self) -> &'static str;

    /// Starts an executable. `source` is the size of the main file in bytes,
    /// to estimate how much room the code needs.
    ///
    /// The compiler can call this twice for one program and drop the first.
    fn begin(&self, source: usize) -> Box<dyn Emitter>;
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

    /// The compiler has marked shared values. A list without a mark can
    /// lose its start in place after the constants have been initialized.
    fn allow_list_views(&mut self) {}

    /// Returns the whole executable, once every function has arrived.
    fn finish(&mut self) -> &[u8];
}
