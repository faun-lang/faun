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
  where the kernel reads them.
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

## Rationale

### Why these routines and not reserve and commit?

Reserving address space and committing it later is how Windows works, and
macOS can do the same with `PROT_NONE` and `mprotect`. On Linux memory is
committed only when touched, so a reservation buys nothing there but a
range of addresses, and it counts against the limit a process may map.
Moving the end of a heap and resizing a mapping say what the runtime
needs, and each target does them in its own way.

### Why no routine to drop a block's pages and keep its addresses?

`madvise` on Linux, `MADV_FREE` on macOS and `MEM_RESET` on Windows would
let free pages inside the heap go back to the system. Nothing uses it yet;
it is added with the first use.
