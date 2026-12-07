//! How the memory a program may write is split between its heap, from the
//! bottom, and its frames, from the top.
//!
//! The split is made once, where the program is laid out, so nothing
//! measures one against the other as it runs. Frames take what the deepest
//! calls need. Only recursion can need more than there is sense in keeping
//! for it, and then frames are kept a quarter of the memory and checked.

use faun_core::ir::Program;

use super::calls;
use super::machine::Machine;

/// The hardware stack holds 128 return addresses, and the reset routine may
/// run into the entry rather than call it.
const DEEPEST: u32 = 129;

/// The smallest heap has one block, and a block is at least a header of
/// three words and a word.
const SMALLEST_HEAP: u16 = 8;

/// The simulator's table of argument addresses is at most this long, since
/// the arguments themselves are in one page.
const ARGUMENT_TABLE: u16 = 256;

/// What the frames of a program take at most.
#[derive(Clone, Copy, Debug)]
enum FrameNeeds {
    Known(u32),
    /// Recursion goes only as deep as the hardware stack.
    Recursive {
        most: u32,
    },
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct MemorySplit {
    needs: FrameNeeds,
    frames_top: u16,
    pub(crate) has_heap: bool,
    pub(crate) heap_start: u16,
    /// The frames stop here. Without a heap they may reach its start.
    pub(crate) frames_end: u16,
    pub(crate) checks_frames: bool,
}

impl MemorySplit {
    /// `frames` is the bytes of each function's frame.
    pub(crate) fn new(program: &Program, machine: Machine, frames: &[u32], start: u16) -> Self {
        let needs = calls::depth(program, frames).map_or_else(
            || FrameNeeds::Recursive {
                most: DEEPEST * frames.iter().copied().max().unwrap_or(0),
            },
            |depth| FrameNeeds::Known(depth.framed.bytes),
        );
        let unsplit = Self {
            needs,
            frames_top: machine.frames_top(),
            has_heap: program.reaches("heap_start"),
            heap_start: start,
            frames_end: start,
            checks_frames: false,
        };
        unsplit.starting_at(start)
    }

    /// The same split of less memory, as the image grows.
    pub(crate) fn starting_at(self, start: u16) -> Self {
        let room = u32::from(self.frames_top.saturating_sub(start));
        let kept = match self.needs {
            _ if !self.has_heap => room,
            FrameNeeds::Known(bytes) => bytes.min(room),
            FrameNeeds::Recursive { most } => most.min(room / 4),
        };
        let checks_frames = matches!(self.needs, FrameNeeds::Recursive { most } if most > kept);
        let kept = u16::try_from(kept).expect("no more than the memory");
        Self {
            heap_start: start,
            // Every object is on an even address, so the heap ends on one.
            frames_end: (self.frames_top - kept) & !1,
            checks_frames,
            ..self
        }
    }

    /// # Errors
    /// Reports a heap too small to hold anything.
    pub(crate) fn check(self, program: &Program, machine: Machine) -> Result<(), String> {
        let table = if program.entry_parameter(0, "argc").is_some() {
            ARGUMENT_TABLE
        } else {
            0
        };
        let room = self.frames_end.saturating_sub(self.heap_start);
        if self.has_heap && room < SMALLEST_HEAP + table {
            return Err(format!(
                "{} has {room} bytes left for the heap after the program and its frames",
                machine.name()
            ));
        }
        Ok(())
    }
}
