use crate::{Emitter, ProgramUses, System};

/// For programs that ask an operating system for nothing.
pub(crate) struct NoSystem;

impl System for NoSystem {
    fn start(&mut self, _: ProgramUses, _: &mut Emitter) {}

    fn exit(&mut self, out: &mut Emitter) {
        out.asm.halt();
    }

    fn finish(&mut self, _: &mut Emitter) {}
}
