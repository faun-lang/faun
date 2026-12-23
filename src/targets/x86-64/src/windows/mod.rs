//! What is Windows's own: how a program starts, the functions of Windows it
//! calls and the PE image.

mod import;
mod pe;
mod system;
#[cfg(test)]
mod tests;

use crate::features::Level;
use crate::selected::FramePointers;
use crate::{Options, generate, select};
use faun_machine::ir::Program;
pub(crate) use system::ROUTINES;
use system::Windows;

pub(crate) fn emit(program: &Program, level: Level) -> Vec<u8> {
    let options = Options {
        level,
        // An image has no table of symbols for a profiler to read.
        frame_pointers: FramePointers::Omitted,
    };
    let selection =
        select(program, options, ROUTINES).expect("accepted machine IR has an x86 selection");
    let mut program = program.clone();
    let padding = program.globals().len().next_multiple_of(8) - program.globals().len();
    program.global(&vec![0; padding]);
    let slots = program.global(&[0; Windows::SLOTS_BYTES]);
    let mut windows = Windows::for_selection(slots, &selection, &mut program);
    let code = generate(&mut program, &selection, options, &mut windows, 0)
        .expect("accepted machine IR has a valid x86 selected allocation");
    pe::image(&code, &program, slots, windows.called())
}
