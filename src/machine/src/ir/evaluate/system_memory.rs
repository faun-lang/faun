//! The routines of [`MemoryRoutine`] for the interpreter, implemented as
//! strictly as a system is allowed to be.
//!
//! Mappings are placed far above the globals, with an unmapped page after each.
//! Growing a mapping always moves it. A program that uses an address after
//! unmapping or moving its mapping therefore gets an error.
//!
//! The heap starts at the end of the image and is stored at the end of the
//! globals. If the program calls `grow` after the heap's end was last set, the
//! heap can't be moved any more, just as if another mapping were in the way.

use std::collections::BTreeMap;

use super::{Error, Memory, Number};
use crate::platform::memory::MemoryRoutine;

const PAGE: u64 = 4096;
/// The most bytes that the mappings or the heap may have. Beyond it they fail
/// as they do on a system that is out of memory.
const MOST_BYTES: u64 = 1 << 30;
/// The result of a Linux system call that fails with `ENOMEM`. No block fits
/// above this address.
const NO_MEMORY: u64 = 12u64.wrapping_neg();

#[derive(Debug)]
pub(super) struct SystemMemory {
    /// The lowest address of any mapping.
    base: u64,
    next: u64,
    mappings: BTreeMap<u64, Vec<u8>>,
    heap: Option<HeapSpan>,
}

#[derive(Clone, Copy, Debug)]
struct HeapSpan {
    start: u64,
    end: u64,
}

impl SystemMemory {
    /// Creates an empty memory. Targets with words narrower than 64 bits have
    /// no room for mappings between the globals and the frame slots, so theirs
    /// always fail.
    pub(super) const fn new(word_bits: u16) -> Self {
        let base = if word_bits >= 64 { 1 << 40 } else { u64::MAX };
        Self {
            base,
            next: base,
            mappings: BTreeMap::new(),
            heap: None,
        }
    }

    pub(super) fn into_mappings(self) -> BTreeMap<u64, Vec<u8>> {
        self.mappings
    }

    pub(super) const fn holds(&self, address: u64) -> bool {
        address >= self.base
    }

    fn mapped_bytes(&self) -> u64 {
        self.mappings.values().map(|bytes| size(bytes.len())).sum()
    }

    /// Returns the start of the mapping that holds `len` bytes from `address`,
    /// and their range in it.
    fn find(&self, address: u64, len: usize) -> Result<(u64, std::ops::Range<usize>), Error> {
        let (&start, bytes) = self
            .mappings
            .range(..=address)
            .next_back()
            .ok_or(Error::InvalidMemory)?;
        let from = usize::try_from(address - start).map_err(|_| Error::InvalidMemory)?;
        let to = from
            .checked_add(len)
            .filter(|&to| to <= bytes.len())
            .ok_or(Error::InvalidMemory)?;
        Ok((start, from..to))
    }

    pub(super) fn read(&self, address: u64, len: usize) -> Result<&[u8], Error> {
        let (start, range) = self.find(address, len)?;
        Ok(&self.mappings[&start][range])
    }

    pub(super) fn write(&mut self, address: u64, bytes: &[u8]) -> Result<(), Error> {
        let (start, range) = self.find(address, bytes.len())?;
        let mapping = self.mappings.get_mut(&start).ok_or(Error::InvalidMemory)?;
        mapping[range].copy_from_slice(bytes);
        Ok(())
    }

    fn map(&mut self, bytes: u64) -> u64 {
        let pages = bytes.div_ceil(PAGE) * PAGE;
        if pages == 0
            || self.mapped_bytes() + pages > MOST_BYTES
            || self.next.checked_add(pages).is_none()
        {
            return NO_MEMORY;
        }
        let at = self.next;
        self.mappings.insert(
            at,
            vec![0; usize::try_from(pages).expect("below the most bytes")],
        );
        // Leave a page unmapped, so that writing past the end of a mapping
        // can't reach the next one.
        self.next = at + pages + PAGE;
        at
    }

    /// Splits a mapping so that the pages holding `bytes` from `at` are a
    /// mapping of their own.
    fn separate(&mut self, at: u64, bytes: u64) -> Result<(), Error> {
        let pages = bytes.div_ceil(PAGE) * PAGE;
        if pages == 0 || !at.is_multiple_of(PAGE) {
            return Err(Error::InvalidMemory);
        }
        let len = usize::try_from(pages).map_err(|_| Error::InvalidMemory)?;
        let (start, range) = self.find(at, len)?;
        let mapping = self.mappings.get_mut(&start).expect("a found mapping");
        let after = mapping.split_off(range.end);
        if range.start != 0 {
            let separate = mapping.split_off(range.start);
            self.mappings.insert(at, separate);
        }
        if !after.is_empty() {
            self.mappings.insert(at + pages, after);
        }
        Ok(())
    }

    fn unmap(&mut self, at: u64, bytes: u64) -> Result<(), Error> {
        self.separate(at, bytes)?;
        self.mappings.remove(&at);
        Ok(())
    }

    fn remap(&mut self, at: u64, bytes: u64, new_bytes: u64) -> Result<u64, Error> {
        self.separate(at, bytes)?;
        let pages = new_bytes.div_ceil(PAGE) * PAGE;
        if pages == 0 {
            return Err(Error::InvalidMemory);
        }
        let held = size(self.mappings[&at].len());
        if pages <= held {
            let kept = usize::try_from(pages).expect("no more than it held");
            self.mappings
                .get_mut(&at)
                .expect("a whole mapping")
                .truncate(kept);
            return Ok(at);
        }
        if self.mapped_bytes() - held + pages > MOST_BYTES {
            return Ok(NO_MEMORY);
        }
        let moved = self.next;
        self.next = moved + pages + PAGE;
        let mut contents = self.mappings.remove(&at).expect("a whole mapping");
        contents.resize(usize::try_from(pages).expect("below the most bytes"), 0);
        self.mappings.insert(moved, contents);
        Ok(moved)
    }
}

fn size(len: usize) -> u64 {
    u64::try_from(len).expect("a mapping smaller than the address space")
}

impl Memory<'_> {
    pub(super) fn perform(
        &mut self,
        routine: MemoryRoutine,
        args: &[Number],
    ) -> Result<Vec<Number>, Error> {
        let args: Vec<u64> = args
            .iter()
            .map(|arg| arg.small().ok_or(Error::InvalidMemory))
            .collect::<Result<_, _>>()?;
        let system = &mut self.system;
        Ok(match (routine, args.as_slice()) {
            (MemoryRoutine::Map, &[bytes]) => vec![Number::from(system.map(bytes))],
            (MemoryRoutine::Unmap, &[at, bytes]) => {
                system.unmap(at, bytes)?;
                Vec::new()
            }
            (MemoryRoutine::Remap, &[at, bytes, new_bytes]) => {
                vec![Number::from(system.remap(at, bytes, new_bytes)?)]
            }
            // This is only a hint, so it can be ignored.
            (MemoryRoutine::HugePages, &[_, _, _]) => Vec::new(),
            (MemoryRoutine::SetHeapEnd, &[at]) => vec![Number::from(self.set_heap_end(at)?)],
            _ => return Err(Error::InvalidProgram("a memory routine's arguments")),
        })
    }

    fn set_heap_end(&mut self, at: u64) -> Result<u64, Error> {
        let heap = if let Some(heap) = self.system.heap {
            heap
        } else {
            let start = self.globals_end(self.globals.len())?.next_multiple_of(8);
            self.resize_globals(start)?;
            HeapSpan { start, end: start }
        };
        self.system.heap = Some(heap);
        let blocked = heap.end != self.globals_end(self.globals.len())?;
        let below = self.system.base.min(self.stack.lowest());
        let room = MOST_BYTES.min(below.saturating_sub(heap.start));
        if at == 0 || blocked || at < heap.start || at - heap.start > room {
            return Ok(heap.end);
        }
        self.resize_globals(at)?;
        self.system.heap = Some(HeapSpan { end: at, ..heap });
        Ok(at)
    }

    /// Moves the end of the globals to the address `end`. Added bytes are zero.
    fn resize_globals(&mut self, end: u64) -> Result<(), Error> {
        let len = end
            .checked_sub(self.globals_base)
            .and_then(|len| usize::try_from(len).ok())
            .ok_or(Error::InvalidMemory)?;
        self.globals.truncate(len);
        self.globals.resize(len, 0);
        Ok(())
    }
}

#[cfg(test)]
#[path = "system_memory_tests.rs"]
mod tests;
