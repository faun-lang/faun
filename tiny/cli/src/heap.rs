//! An allocator for a program that runs briefly. It keeps the memory it gets
//! until the program ends and reuses freed blocks of the same size.

#![expect(unsafe_code, reason = "an allocator hands out raw memory")]

use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    ptr::{copy_nonoverlapping, null_mut},
};

/// How much to ask the system for at once. Pages that nothing uses cost nothing.
const CHUNK: usize = 1 << 20;
/// Larger blocks come from the system.
const MOST: usize = 1 << 16;
/// The size and the alignment of the smallest block.
const LEAST: usize = 16;
/// Blocks have a power of two as their size.
const SIZES: usize = (MOST / LEAST).ilog2() as usize + 1;

/// Each thread has its own blocks, so nothing needs a lock. A block that
/// another thread frees stays with that thread.
struct Blocks {
    /// The last freed block of each size.
    free: [Cell<*mut u8>; SIZES],
    /// The unused part of the last chunk.
    start: Cell<*mut u8>,
    left: Cell<usize>,
}

thread_local! {
    static BLOCKS: Blocks = const {
        Blocks {
            free: [const { Cell::new(null_mut()) }; SIZES],
            start: Cell::new(null_mut()),
            left: Cell::new(0),
        }
    };
}

/// The number of a block's size, from 0 for the smallest.
const fn class(size: usize) -> usize {
    ((size - 1) | (LEAST - 1)).ilog2() as usize + 1 - LEAST.ilog2() as usize
}

const fn ours(layout: Layout) -> bool {
    layout.size() <= MOST && layout.align() <= LEAST
}

/// The first word of a free block, which points to the one freed before it. A
/// block is aligned to 16 bytes.
const fn link(block: *mut u8) -> *mut *mut u8 {
    block.cast()
}

impl Blocks {
    #[cold]
    fn refill(&self) -> bool {
        // SAFETY: the layout isn't empty.
        let chunk = unsafe { System.alloc(Layout::new::<[u128; CHUNK / 16]>()) };
        if !chunk.is_null() {
            self.start.set(chunk);
            self.left.set(CHUNK);
        }
        !chunk.is_null()
    }

    fn take(&self, class: usize) -> *mut u8 {
        let free = self.free[class].get();
        if !free.is_null() {
            // SAFETY: `give` wrote this word, and nothing has used the block since.
            self.free[class].set(unsafe { link(free).read() });
            return free;
        }
        let size = LEAST << class;
        if self.left.get() < size && !self.refill() {
            return null_mut();
        }
        let block = self.start.get();
        // SAFETY: the chunk has at least `size` bytes left.
        self.start.set(unsafe { block.add(size) });
        self.left.set(self.left.get() - size);
        block
    }

    fn give(&self, block: *mut u8, class: usize) {
        // SAFETY: the block is free, aligned and has room for a pointer.
        unsafe { link(block).write(self.free[class].get()) };
        self.free[class].set(block);
    }
}

pub(crate) struct Heap;

// SAFETY: a block is in use or in one list, never both, and the size that
// callers pass back gives the same class as when they got it.
unsafe impl GlobalAlloc for Heap {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if ours(layout) {
            BLOCKS.with(|b| b.take(class(layout.size())))
        } else {
            // SAFETY: the same contract.
            unsafe { System.alloc(layout) }
        }
    }

    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ours(layout) {
            BLOCKS.with(|b| b.give(block, class(layout.size())));
        } else {
            // SAFETY: a block of this layout came from the system.
            unsafe { System.dealloc(block, layout) }
        }
    }

    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller checked the new size.
        let new = unsafe { Layout::from_size_align_unchecked(size, layout.align()) };
        match (ours(layout), ours(new)) {
            (true, true) if class(layout.size()) == class(size) => block,
            // SAFETY: the same contract.
            (false, false) => unsafe { System.realloc(block, layout, size) },
            // SAFETY: both blocks have at least this many bytes and are apart.
            _ => unsafe {
                let to = self.alloc(new);
                if !to.is_null() {
                    copy_nonoverlapping(block, to, layout.size().min(size));
                    self.dealloc(block, layout);
                }
                to
            },
        }
    }
}
