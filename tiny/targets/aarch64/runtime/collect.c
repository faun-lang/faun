// Free allocations that nothing can reach, once the heap has doubled since the
// last time. Any word on the stack, in a register or in a reachable allocation
// can be a pointer to one, and so can an address inside one.
//
// Values of data types are cells, which only this file frees. A cell contains a
// tag and its fields, and a pointer to it is 8 less than its address. Cells of
// one size share chunks of 64 KB, and the collector marks them in a table.
//
// Other small allocations share pages by size. Both are in one reserved region,
// which the heap's state starts:
#define CHUNKS (1ULL << 20)  // each chunk's cell size and number of marked cells
#define PAGES (1ULL << 23)   // the size of the allocations in each page
#define LARGE (1ULL << 27)   // the large allocations in order of address
#define VISIT (1ULL << 28)   // a stack of the allocations to visit
#define MARKS (1ULL << 33)   // a byte for each word of the cells
#define SMALL (1ULL << 34)
#define CELLS (1ULL << 35)
#define END (1ULL << 36)
#define CHUNK (1 << 16)
// The size of a chunk's cells is odd once its free cells are in use.
typedef struct {
  u16 size, marked;
} Chunk;

#define LEAST 512
#define UNTIL_CELLS (1LL << 30)  // more pages than a program can allocate

static inline void *at(Heap *h, u64 offset) { return (u8 *)h + offset; }

// Let the collector run. A program calls this before it leaves allocations to
// the collector, and the first cell does too.
ROUTINE void collects(Heap *h) {
  if (h->budget >= UNTIL_CELLS / 2) h->budget -= UNTIL_CELLS;
}

// Start a loop that traces its state only after allocating as much as the state
// contained the last time. The checkpoint is a list with the total to wait for.
ROUTINE u64 *mark(Heap *h) {
  // Only a previous loop can have left garbage past its last trace.
  if (h->traced) collects(h);
  h->traced = 1;
  u64 *list = array(h, 1, 8);
  list[1] = h->total + 4096;
  return list;
}

ROUTINE void reclaim(Heap *h, u64 *mark, u64 *x, u64 *y, u64 shape_x, u64 shape_y) {
  if (h->total < mark[1]) return;
  if (shape_x) keep(h, x, shape_x);
  if (shape_y) keep(h, y, shape_y);
  u64 bytes = restore(h, mark, x, y);
  mark[1] = h->total + bytes + 4096;
}

// Look for free cells in the rest of a chunk. Its end can be too small for one.
static int find_run(Heap *h, u64 size, u64 chunk, u64 cell) {
  u64 cells = (u64)at(h, CELLS), last = cells + (chunk + 1) * CHUNK - size;
  u8 *marks = at(h, MARKS);
  while (cell <= last && marks[(cell - cells) / 8]) cell += size;
  if (cell > last) return 0;
  h->cells[size / 8].next = cell;
  do cell += size;
  while (cell <= last && !marks[(cell - cells) / 8]);
  h->cells[size / 8].end = cell;
  return 1;
}

COLD void find_cells(Heap *h, u64 size) {
  u64 cells = (u64)at(h, CELLS), end = h->cells[size / 8].end, chunk = 0;
  Chunk *chunks = at(h, CHUNKS);
  if (end) {
    chunk = (end - cells - 1) / CHUNK;
    if (find_run(h, size, chunk, end)) return;
    chunk++;
  }
  for (; chunk < h->chunks; chunk++) {
    if (chunks[chunk].size != size) continue;
    chunks[chunk].size++;
    if (find_run(h, size, chunk, cells + chunk * CHUNK)) return;
  }
  // No chunk of this size is left. Take an empty one.
  chunk = h->empty;
  while (chunk < h->chunks && chunks[chunk].size) chunk++;
  h->empty = chunk;
  if (chunk == h->chunks) {
    h->budget -= CHUNK / 4096;
    if (h->budget < 0) {
      collect(h);
      return find_cells(h, size);
    }
    if (chunk >= (END - CELLS) / CHUNK) failed();
    h->chunks++;
    collects(h);
    populate((void *)(cells + chunk * CHUNK), CHUNK);
  }
  chunks[chunk] = (Chunk){size + 1, 0};
  h->cells[size / 8].next = cells + chunk * CHUNK;
  h->cells[size / 8].end = cells + (chunk + 1) * CHUNK;
}

// Compiled code takes a free cell itself, and calls this if there is none.
QUICK u64 cell(Heap *h, u64 size) {
#ifdef STRESS
  collect(h);
#endif
  while (h->cells[size / 8].next + size > h->cells[size / 8].end) find_cells(h, size);
  u64 at = h->cells[size / 8].next;
  h->cells[size / 8].next = at + size;
  return at - 8;
}

// A page for allocations of one size.
static u64 *page(Heap *h, u64 size) {
  u64 *start = h->pages, offset = (u8 *)start - (u8 *)at(h, SMALL);
  if (offset % CHUNK == 0) {
    if (offset >= CELLS - SMALL) failed();
    populate(start, CHUNK);
  }
  h->pages += 4096 / 8;
  ((u16 *)at(h, PAGES))[offset / 4096] = size;
  return start;
}

typedef struct {
  Heap *heap;
  u64 cells, small;     // bytes in use
  u64 **large, **last;  // the large allocations, and the end of those
  u64 **pending;        // the end of the stack of those to visit
} Marker;

static inline void mark_list(Marker *m, u64 *list) {
  // A constant and a free slot don't have the mark of one in use.
  if ((*link_of(list) & (KEEP | USED)) != USED) return;
  *link_of(list) |= KEEP;
  *m->pending++ = list;
}

// Mark what a word points to, if anything.
static inline void visit(Marker *m, u64 word) {
  Heap *h = m->heap;
  u64 offset = word + 8 - (u64)at(h, CELLS);
  if (offset < m->cells) {
    u8 *marked = (u8 *)at(h, MARKS) + offset / 8;
    Chunk *chunk = (Chunk *)at(h, CHUNKS) + offset / CHUNK;
    if (offset % 8 || *marked || !chunk->size) return;
    *marked = 1;
    chunk->marked++;
    *m->pending++ = (u64 *)(word + 8);
    return;
  }
  offset = word - (u64)at(h, SMALL);
  if (offset < m->small) {
    u32 size = ((u16 *)at(h, PAGES))[offset / 4096];
    if (!size) return;
    // Allocations fill a page from its end.
    u32 end = ((4095 - offset % 4096) / size + 1) * size;
    if (end > 4096) return;
    return mark_list(m, (u64 *)((word | 4095) + 1 - end) + HEADER);
  }
  // Find the last large allocation that starts before the word.
  u64 **from = m->large, **to = m->last;
  if (from == to || word < (u64)*from) return;
  while (to - from > 1) {
    u64 **middle = from + (to - from) / 2;
    if ((u64)*middle <= word) {
      from = middle;
    } else {
      to = middle;
    }
  }
  if (word - (u64)*from < *size_of(*from)) mark_list(m, *from);
}

static void visit_all(Marker *m, u64 *from, u64 *to) {
  for (; from < to; from++) visit(m, *from);
}

COLD void collect(Heap *h) {
  // Callers have saved the other registers that they use.
  __builtin_unwind_init();
  u64 *stack;
  __asm__("mov %0, sp" : "=r"(stack));

  // Another mark can be left over from a loop. List the large allocations.
  Marker m = {
      .heap = h,
      .cells = h->chunks * CHUNK,
      .small = (u8 *)h->pages - (u8 *)at(h, SMALL),
      .large = at(h, LARGE),
      .last = at(h, LARGE),
      .pending = at(h, VISIT),
  };
  for (u64 *list = h->recent; list;) {
    u64 *next = previous(*link_of(list));
    *link_of(list) = (*link_of(list) & ~3ULL) | USED;
    if (*size_of(list) >= SMALL_MAX) {
      u64 **to = m.last++;
      for (; to > m.large && to[-1] > list; to--) *to = to[-1];
      *to = list;
    }
    list = next;
  }
  Chunk *chunks = at(h, CHUNKS);
  fill(at(h, MARKS), 0, m.cells / 64);
  fill((u64 *)h->cells, 0, sizeof h->cells / 8);
  h->empty = 0;

  visit_all(&m, stack, (u64 *)h);
  visit_all(&m, at(h, GLOBALS), (u64 *)at(h, GLOBALS) + h->constants);
  // A constant's lists can contain the only pointer to a cell.
  for (u64 *list = h->frozen; list; list = previous(*link_of(list))) *m.pending++ = list;
  while (m.pending > (u64 **)at(h, VISIT)) {
    u64 *next = *--m.pending, offset = (u64)next - (u64)at(h, CELLS);
    if (offset < m.cells) {
      u64 size = chunks[offset / CHUNK].size & ~7;
      visit_all(&m, next + 1, next + size / 8);
    } else if (*size_of(next) < SMALL_MAX) {
      visit_all(&m, next, next + *size_of(next) / 8 - HEADER);
    } else if (*next * 8 + LIST_HEADER <= *size_of(next)) {
      // Skip the unused end. A list with more items than words has no pointers.
      visit_all(&m, next + 1, next + 1 + *next);
    }
  }

  // Unlink the others. The rest keep their order, so a loop can still free
  // what comes after its checkpoint.
  u64 bytes = (u8 *)h - (u8 *)stack, *end = (u64 *)&h->recent;
  for (u64 *list = h->recent; list;) {
    u64 link = *link_of(list), *start = size_of(list), size = *start;
    if (link & KEEP) {
      *end = (u64)list | (*end & SHARED);
      end = link_of(list);
      *end = link & SHARED;
      bytes += size;
    } else if (size < SMALL_MAX) {
      free_slot(h, start);
    } else {
      unmap(start, size);
    }
    list = previous(link);
  }
  if (end == (u64 *)&h->recent) h->recent = NULL;

  // Count the cells. A chunk without any can take cells of another size.
  for (u64 i = 0; i < h->chunks; i++) {
    u64 size = chunks[i].size & ~7, marked = chunks[i].marked;
    bytes += size * marked;
    chunks[i] = (Chunk){marked ? size : 0, 0};
  }
  // Let the heap grow to twice what is in use, or half as much again if it
  // already has.
  i64 used = bytes / 4096;
  i64 size = h->chunks * (CHUNK / 4096) + m.small / 4096;
  i64 more = used / 2 + LEAST / 4, room = 2 * used + LEAST - size;
  h->budget = room > more ? room : more;
}
