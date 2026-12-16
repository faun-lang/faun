# System memory

The heap's allocator is machine IR, the same on every target. Below it, a
target gives the runtime a few routines over the system's memory. This
note owns that interface: what each routine promises, how each target
provides it, and why the interface has the shape it has. How blocks are
laid out and counted is in [memory](memory.md).

## The routines

- **`map(bytes)`** returns a mapping of its own, whole pages, anywhere.
- **`unmap(at, bytes)`** gives back a whole mapping, its pages and its
  addresses.
- **`remap(at, bytes, new_bytes)`** makes a mapping larger or smaller and
  keeps its bytes. It may move the mapping, by moving its pages, never by
  copying its bytes. The old address is then no longer mapped.
- **`set_heap_end(at)`** moves the end of the heap, which grows up from
  where the image ends, and returns where it ends now. Where the system
  cannot move it, that is where it ended before. Zero only asks.

Every byte these routines add is zero, so the runtime never fills a fresh
block with zeros. `map` and `remap` fail as `grow` does, with an address
too near the top of memory for any block to fit above it. A target that
cannot do a routine at all does not provide it, and the runtime does
without it.

The reference interpreter does each strictly: a mapping lies a page apart
from the next, it always moves when it grows, and an address read after an
unmap or a move is an error. So a runtime that keeps a stale address fails
the fuzzer's comparison.

## Each target

- **x86-64 Linux:** `mmap`, `munmap`, `mremap` with `MREMAP_MAYMOVE`, and
  `brk`. Each but `mremap` is the system call itself, with its arguments
  where the kernel reads them. After mapping or resizing at least 2 MiB,
  the runtime asks Linux for transparent huge pages with `MADV_HUGEPAGE`.
  This can reduce page faults on dense buffers and arenas. Touching only
  part of a huge page can increase resident memory. The hint may fail
  without affecting the mapping.
- **AArch64 macOS:** `mmap` and `munmap`, to come. There is no `mremap`, and moving
  pages needs `mach_vm_remap`, a Mach message. `remap` will grow in place
  where an `mmap` at the address past the mapping is given that address.
- **x86-64 Windows:** `VirtualAlloc` and `VirtualFree`. A mapping will
  reserve more than it commits, so it can grow in place, and the heap will
  be one large reservation, committed as it grows.
- **wasm32:** linear memory only grows, and is one range. `memory.grow`
  will be `set_heap_end` growing; nothing else exists.
- **The 6502 and the MKR WiFi 1010** own a fixed heap and provide none of
  these.

## Large blocks

On x86-64 Linux a block of 128 KiB or more is a mapping of its own. It is
mapped when asked for, grows by `remap`, and is unmapped by its last
release. No block in the heap is ever that large: a request within a
smallest block of it is mapped too, and a block in the heap is not grown
past it. So a block's size alone says whether it is mapped, and the
release of a small block runs no new instruction. A program with no
sequence never asks for a block that large, and maps nothing.

Two buffers read and written together can run slowly when their bytes
have the same offsets within a page. On odd 4 KiB pages the allocator
skips the first 64 bytes if page rounding left that much room. Adjacent
mappings an odd number of pages long then start their data one cache
line apart within the page. There is no counter or extra page.

The header gives the usable size. The low 12 bits of the block address
give the skipped bytes. Release and growth recover the whole mapping
from the two, and the census counts it in full. Growth keeps the offset
when it fits. If growth needs that last line, it slides the block to the
start of the mapping once.

## Rationale

### Why map a large block alone?

In a heap, a buffer that doubles leaves its old copy behind: the next copy
is larger than the hole, so the hole is never reused, and its pages stay
resident. Mapped alone, a buffer grows by moving pages, and its copies are
given back. Reading 100 MiB whole held 298 MiB and ran 191 million
instructions; it holds 103 MiB and runs 66 million. Across the ratchet,
memory fell by 5% on geometric mean, by half for the programs that read
their input whole.

### Why 128 KiB?

64, 128 and 256 KiB were measured on the ratchet's programs, the Goose set
and the tiny programs. Memory and instructions differed by a few percent
between them; system calls did not. Sorting 150,000 lines made 421 calls at
64 KiB, 234 at 128 and 127 at 256, for 8.7, 9.2 and 10.2 MiB. 128 KiB is
the middle. A mapping's pages are faulted in afresh each time, where the
heap would reuse warm ones, which the ratchet's count of instructions does
not see.

### Why these routines and not reserve and commit?

Reserving address space and committing it later is how Windows works, and
macOS can do the same with `PROT_NONE` and `mprotect`. On Linux memory is
committed only when touched, so a reservation buys a range of addresses
that no other mapping can take, and it counts against an address-space
limit (`ulimit -v`). Moving the end of a heap and resizing a mapping say
what the runtime needs, and each target does them in its own way. Whether
Linux's heap should grow by `brk` or within a reservation, as Windows and
macOS will, is still open.

### Why no routine to drop a block's pages and keep its addresses?

`madvise` on Linux, `MADV_FREE` on macOS and `MEM_RESET` on Windows would
let free pages inside the heap go back to the system. Nothing uses it yet;
it is added with the first use.
