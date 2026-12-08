//! The memory routines of [`MemoryRoutine`], as a strict system would do them.
//!
//! Mappings and reservations lie far above the globals, a page apart, and
//! growing a mapping always moves it, so an address kept past an unmap or a
//! move reads as no memory. A reserved page reads as no memory until it is
//! committed, and again once it is decommitted.
//! The heap's end is the end of the globals, which grow from where the
//! image ends; a `grow` since the heap last moved its end stands in its way,
//! as another mapping would.

use std::collections::BTreeMap;

use super::{Error, Memory, Number};
use crate::platform::memory::MemoryRoutine;

const PAGE: u64 = 4096;
/// Fewer bytes than a run's memory would hold: past this, a mapping or the
/// heap fails as a system out of memory does.
const MOST_BYTES: u64 = 1 << 30;
/// What Linux returns for `ENOMEM`, an address no block fits above.
const NO_MEMORY: u64 = 12u64.wrapping_neg();

#[derive(Debug)]
pub(super) struct SystemMemory {
    /// Where mappings begin; none lies below it.
    base: u64,
    next: u64,
    mappings: BTreeMap<u64, Vec<u8>>,
    reservations: BTreeMap<u64, Reservation>,
    heap: Option<HeapSpan>,
}

#[derive(Debug, Default)]
struct Reservation {
    /// Its length, whole pages.
    bytes: u64,
    /// Its bytes up to the end of the last page ever committed.
    contents: Vec<u8>,
    /// Whether each page of `contents` is committed.
    committed: Vec<bool>,
}

impl Reservation {
    /// Where `len` bytes from `from` lie in its contents, where each page
    /// they touch is committed.
    fn committed(&self, from: u64, len: usize) -> Option<std::ops::Range<usize>> {
        let from = usize::try_from(from).ok()?;
        let to = from
            .checked_add(len)
            .filter(|&to| to <= self.contents.len())?;
        let pages = usize::try_from(PAGE).ok()?;
        (from / pages..to.div_ceil(pages))
            .all(|page| self.committed[page])
            .then_some(from..to)
    }

    /// The pages of `bytes` from `from`, which must lie inside it.
    fn pages(&self, from: u64, bytes: u64) -> Result<std::ops::Range<usize>, Error> {
        let to = from.checked_add(bytes.div_ceil(PAGE) * PAGE);
        match to {
            Some(to) if from.is_multiple_of(PAGE) && bytes != 0 && to <= self.bytes => {
                let page = |at: u64| usize::try_from(at / PAGE).map_err(|_| Error::InvalidMemory);
                Ok(page(from)?..page(to)?)
            }
            _ => Err(Error::InvalidMemory),
        }
    }

    fn committed_bytes(&self) -> u64 {
        size(self.committed.iter().filter(|&&page| page).count()) * PAGE
    }
}

#[derive(Clone, Copy, Debug)]
struct HeapSpan {
    start: u64,
    end: u64,
}

impl SystemMemory {
    /// A word narrower than 64 bits leaves no room for mappings between the
    /// globals and the frame slots.
    pub(super) const fn new(word_bits: u16) -> Self {
        let base = if word_bits >= 64 { 1 << 40 } else { u64::MAX };
        Self {
            base,
            next: base,
            mappings: BTreeMap::new(),
            reservations: BTreeMap::new(),
            heap: None,
        }
    }

    /// What each mapping holds, and what each reservation holds, its pages
    /// not committed as zeros, by where each lies.
    pub(super) fn into_contents(self) -> (BTreeMap<u64, Vec<u8>>, BTreeMap<u64, Vec<u8>>) {
        let reserved = self
            .reservations
            .into_iter()
            .map(|(at, reservation)| (at, reservation.contents))
            .collect();
        (self.mappings, reserved)
    }

    pub(super) const fn holds(&self, address: u64) -> bool {
        address >= self.base
    }

    /// The bytes mapped or committed.
    fn mapped_bytes(&self) -> u64 {
        let mapped: u64 = self.mappings.values().map(|bytes| size(bytes.len())).sum();
        let committed: u64 = self
            .reservations
            .values()
            .map(Reservation::committed_bytes)
            .sum();
        mapped + committed
    }

    /// The mapping holding `len` bytes from `address`, and where in it.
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

    /// The reservation holding `len` committed bytes from `address`, and
    /// where in it.
    fn find_committed(
        &self,
        address: u64,
        len: usize,
    ) -> Result<(u64, std::ops::Range<usize>), Error> {
        let (&start, reservation) = self
            .reservations
            .range(..=address)
            .next_back()
            .ok_or(Error::InvalidMemory)?;
        let range = reservation
            .committed(address - start, len)
            .ok_or(Error::InvalidMemory)?;
        Ok((start, range))
    }

    pub(super) fn read(&self, address: u64, len: usize) -> Result<&[u8], Error> {
        if let Ok((start, range)) = self.find(address, len) {
            return Ok(&self.mappings[&start][range]);
        }
        let (start, range) = self.find_committed(address, len)?;
        Ok(&self.reservations[&start].contents[range])
    }

    pub(super) fn write(&mut self, address: u64, bytes: &[u8]) -> Result<(), Error> {
        let contents = if let Ok((start, range)) = self.find(address, bytes.len()) {
            &mut self.mappings.get_mut(&start).ok_or(Error::InvalidMemory)?[range]
        } else {
            let (start, range) = self.find_committed(address, bytes.len())?;
            let reservation = self.reservations.get_mut(&start);
            &mut reservation.ok_or(Error::InvalidMemory)?.contents[range]
        };
        contents.copy_from_slice(bytes);
        Ok(())
    }

    fn reserve(&mut self, bytes: u64) -> u64 {
        let pages = bytes.div_ceil(PAGE) * PAGE;
        let Some(next) = self
            .next
            .checked_add(pages)
            .and_then(|end| end.checked_add(PAGE))
        else {
            return NO_MEMORY;
        };
        if pages == 0 {
            return NO_MEMORY;
        }
        let at = self.next;
        let reservation = Reservation {
            bytes: pages,
            ..Reservation::default()
        };
        self.reservations.insert(at, reservation);
        self.next = next;
        at
    }

    /// The reservation `bytes` from `at` lie in, which must be whole pages
    /// of it, and those pages.
    fn reserved(
        &mut self,
        at: u64,
        bytes: u64,
    ) -> Result<(&mut Reservation, std::ops::Range<usize>), Error> {
        let (&start, reservation) = self
            .reservations
            .range_mut(..=at)
            .next_back()
            .ok_or(Error::InvalidMemory)?;
        let pages = reservation.pages(at - start, bytes)?;
        Ok((reservation, pages))
    }

    /// Zero where the pages are committed, and one where they would take
    /// more than a run's memory.
    fn commit(&mut self, at: u64, bytes: u64) -> Result<u64, Error> {
        let held = self.mapped_bytes();
        let (reservation, pages) = self.reserved(at, bytes)?;
        let fresh = pages
            .clone()
            .filter(|&page| !reservation.committed.get(page).copied().unwrap_or(false))
            .count();
        if held + size(fresh) * PAGE > MOST_BYTES {
            return Ok(1);
        }
        let page = usize::try_from(PAGE).expect("a page fits memory");
        if reservation.committed.len() < pages.end {
            reservation.committed.resize(pages.end, false);
            reservation.contents.resize(pages.end * page, 0);
        }
        reservation.committed[pages].fill(true);
        Ok(0)
    }

    /// Its pages read as zeros when they are committed again.
    fn decommit(&mut self, at: u64, bytes: u64) -> Result<(), Error> {
        let (reservation, pages) = self.reserved(at, bytes)?;
        let page = usize::try_from(PAGE).expect("a page fits memory");
        let end = pages.end.min(reservation.committed.len());
        if pages.start < end {
            reservation.committed[pages.start..end].fill(false);
            reservation.contents[pages.start * page..end * page].fill(0);
        }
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
        // A page left unmapped after each keeps an overrun from landing in
        // the next.
        self.next = at + pages + PAGE;
        at
    }

    /// The mapping at `at`, which `bytes` must name whole.
    fn whole(&self, at: u64, bytes: u64) -> Result<(), Error> {
        match self.mappings.get(&at) {
            Some(mapping) if bytes != 0 && size(mapping.len()) == bytes.div_ceil(PAGE) * PAGE => {
                Ok(())
            }
            _ => Err(Error::InvalidMemory),
        }
    }

    fn unmap(&mut self, at: u64, bytes: u64) -> Result<(), Error> {
        self.whole(at, bytes)?;
        self.mappings.remove(&at);
        Ok(())
    }

    fn remap(&mut self, at: u64, bytes: u64, new_bytes: u64) -> Result<u64, Error> {
        self.whole(at, bytes)?;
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
    /// Perform `routine` on `args`, returning what it returns.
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
            (MemoryRoutine::SetHeapEnd, &[at]) => vec![Number::from(self.set_heap_end(at)?)],
            (MemoryRoutine::Reserve, &[bytes]) => vec![Number::from(system.reserve(bytes))],
            (MemoryRoutine::Commit, &[at, bytes]) => vec![Number::from(system.commit(at, bytes)?)],
            (MemoryRoutine::Decommit, &[at, bytes]) => {
                system.decommit(at, bytes)?;
                Vec::new()
            }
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

    /// Bytes added are zero.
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
