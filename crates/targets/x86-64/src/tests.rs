use crate::{Emitter, ProgramUses, System};

/// For programs that ask an operating system for nothing.
pub(crate) struct NoSystem;

impl System for NoSystem {
    fn start(&mut self, _: ProgramUses, _: &mut Emitter) {}

    fn exit(&mut self, out: &mut Emitter) {
        out.asm.halt();
    }

    fn kept(&self, id: u8) -> faun_machine::ir::DataId {
        unreachable!("a program that asks for nothing keeps nothing, not {id}")
    }
}
