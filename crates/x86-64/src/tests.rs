use crate::{Emitter, Operation, ProgramUses, System};

/// For programs that ask an operating system for nothing.
pub(crate) struct NoSystem;

impl System for NoSystem {
    fn number(&self, _: &str) -> Option<u64> {
        None
    }

    fn start(&mut self, _: ProgramUses, _: &mut Emitter) -> u32 {
        0
    }

    fn perform(&mut self, operation: Operation, _: &mut Emitter) {
        unreachable!("{operation:?} needs a system")
    }

    fn exit(&mut self, out: &mut Emitter) {
        out.asm.halt();
    }

    fn finish(&mut self, _: &mut Emitter) {}
}
