//! Divides the free memory between the heap at the bottom and the frames at the
//! top.
//!
//! The division is fixed when the program is laid out. If the program has no
//! heap, the frames get all of the memory. Otherwise they get what the deepest
//! calls need.
//!
//! For a program with recursion, that is the largest frame for every call that
//! the hardware stack has room for. If that is more than a quarter of the
//! memory, the frames get a quarter, and each function that has a frame checks
//! that there is room for it.

use faun_machine::ir::Program;
use faun_machine::targets::Target as _;

use super::calls;
use super::machine::Mos6502;
use super::system;

/// The largest number of frames in use at once. The hardware stack has room for
/// 128 return addresses, and the entry can have a frame without one, because
/// the start of the program may fall into it.
const DEEPEST: u32 = 129;

/// The bytes of the smallest block: a header of three words, and one word of
/// contents.
const SMALLEST_HEAP: u16 = 8;

/// The most memory that a program's frames can need.
#[derive(Clone, Copy, Debug)]
enum FrameNeeds {
    Known(u32),
    /// The program has recursion. `most` is the size of [`DEEPEST`] frames,
    /// each as large as the largest.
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
    /// The lowest address that the frames can use. If the program has no heap,
    /// this is `heap_start`.
    pub(crate) frames_end: u16,
    pub(crate) checks_frames: bool,
}

impl MemorySplit {
    /// Divides the memory from `start` up. `frames` contains the bytes of each
    /// function's frame.
    pub(crate) fn new(program: &Program, machine: Mos6502, frames: &[u32], start: u16) -> Self {
        let needs = calls::depth(program, frames, &[]).map_or_else(
            || FrameNeeds::Recursive {
                most: DEEPEST * frames.iter().copied().max().unwrap_or(0),
            },
            |depth| FrameNeeds::Known(depth.framed.bytes),
        );
        let unsplit = Self {
            needs,
            frames_top: machine.frames_top(),
            has_heap: system::called(machine.table(), program).any(|routine| routine.heap),
            heap_start: start,
            frames_end: start,
            checks_frames: false,
        };
        unsplit.starting_at(start)
    }

    /// Divides the memory again with a different start, which rises as the
    /// image grows.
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
            // The heap's size must be even, because every object is at an even
            // address.
            frames_end: (self.frames_top - kept) & !1,
            checks_frames,
            ..self
        }
    }

    /// # Errors
    /// Returns a message if the program needs a heap and there isn't room for
    /// the smallest one.
    pub(crate) fn check(self, machine: Mos6502) -> Result<(), String> {
        let room = self.frames_end.saturating_sub(self.heap_start);
        if self.has_heap && room < SMALLEST_HEAP {
            return Err(format!(
                "{} has {room} bytes left for the heap after the program and its frames",
                machine.name()
            ));
        }
        Ok(())
    }
}
