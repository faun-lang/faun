// Lists and records. Each has the size in bytes, a link to the previous
// allocation, and the length or a bitmap of pointer fields, where pointers to
// it lead. The link is -1 for a constant, which must not change. Otherwise its
// low bits mark an allocation to keep (1), one in use (2) and a shared one (4).
#define KEEP 1
#define USED 2
#define SHARED 4
#define CONSTANT -1ULL
#define LIST_HEADER 24

static inline u64 *size_of(u64 *list) { return list - 2; }
static inline u64 *link_of(u64 *list) { return list - 1; }
static inline u64 *previous(u64 link) { return (u64 *)(link & ~7ULL); }

COLD void collect(Heap *h);
static u64 *page(Heap *h, u64 size);

static inline u64 *link_array(Heap *h, u64 *start, u64 first) {
  h->total += start[0];
  start[1] = (u64)h->recent;
  start[2] = first;
  return h->recent = start + HEADER;
}

// Spend part of the budget, and collect when none is left.
static inline void spend(Heap *h, i64 pages) {
  h->budget -= pages;
  if (h->budget < 0) collect(h);
}

// Free slots of one size link through their second word.
COLD void refill(Heap *h, u64 size) {
  u64 **slots = &h->slots[size / 8];
  spend(h, 1);
  if (*slots) return;
  u64 *start = page(h, size), *next = NULL;
  for (u64 at = 4096; at >= size;) {
    at -= size;
    u64 *slot = start + at / 8;
    slot[0] = size;
    slot[1] = (u64)next;
    next = slot;
  }
  *slots = next;
}

static inline u64 *take(Heap *h, u64 first, u64 size) {
#ifdef STRESS
  collect(h);
#endif
  u64 **slots = &h->slots[size / 8], *slot = *slots;
  if (__builtin_expect(!slot, 0)) {
    refill(h, size);
    slot = *slots;
  }
  *slots = (u64 *)slot[1];
  return link_array(h, slot, first);
}

QUICK u64 *record(Heap *h, u64 mask, u64 size) { return take(h, mask, size); }

// The items aren't set.
static u64 *array(Heap *h, u64 count) {
  if (count <= (1024 - LIST_HEADER) / 8) {
    // Round up to a power of two.
    u64 size = 2ULL << (63 - __builtin_clzll(count * 8 + LIST_HEADER - 1));
    return take(h, count, size);
  }
  if (count >> 45) failed();
  u64 size = (count * 8 + LIST_HEADER + PAGE - 1) & -PAGE;
  u64 *start = h->large;
  if (start && start[0] == size) {
    h->large = (u64 *)start[1];
  } else {
    spend(h, size / 4096);
    start = map(size, 0);
    start[0] = size;
  }
  return link_array(h, start, count);
}

ROUTINE u64 *new_array(Heap *h, u64 zero, u64 count) { return array(h, count); }

static inline void free_slot(Heap *h, u64 *start) {
  u64 **slots = &h->slots[start[0] / 8];
  start[1] = (u64)*slots;
  *slots = start;
}

// Everything allocated after a checkpoint is freed, except for what `keep` has
// marked, `x` and `y`. Return the bytes that stay.
ROUTINE u64 *checkpoint(Heap *h) { return h->recent; }
ROUTINE u64 restore(Heap *h, u64 *mark, u64 *x, u64 *y) {
  u64 *list = h->recent, *kept = mark, bytes = 0;
  while (list != mark) {
    u64 *start = size_of(list), link = *link_of(list), size = start[0];
    if (link & KEEP || list == x || list == y) {
      bytes += size;
      *link_of(list) = (u64)kept | (link & SHARED);
      kept = list;
    } else if (size < SMALL_MAX) {
      free_slot(h, start);
    } else if (!h->large || h->large[0] == size) {
      start[1] = (u64)h->large;
      h->large = start;
    } else {
      h->budget += size / 4096;
      unmap(start, size);
    }
    list = previous(link);
  }
  h->recent = kept;
  return bytes;
}

// Mark what the state of a loop contains. The shape is 8 for a record and
// otherwise a number of list layers, plus 8 if they end in records. A record's
// bitmap has a shape for each field.
ROUTINE void keep(Heap *h, u64 *list, u64 shape) {
  if ((i64)list == -1 || *link_of(list) == CONSTANT) return;
  *link_of(list) |= KEEP;
  if (shape == 1) return;
  if (shape == 8) {
    u64 *field = list + 1;
    for (u64 shapes = *list; shapes; shapes >>= 4, field++) {
      if (shapes & 15) keep(h, (u64 *)*field, shapes & 15);
    }
    return;
  }
  for (u64 i = *list; i; i--) keep(h, (u64 *)list[i], shape - 1);
}

// This state holds lists of scalars and lists of plain records. When little
// has been allocated since the checkpoint, keep all recent plain records
// instead of tracing every element. The sizes of the lists bound that slack.
ROUTINE void keep_state(Heap *h, u64 *state, u64 *mark) {
  if (*link_of(state) == CONSTANT) return;
  u64 fields = (*size_of(state) - LIST_HEADER) / 8, room = 0;
  for (u64 i = 1; i <= fields; i++) {
    u64 *list = (u64 *)state[i];
    if (*link_of(list) == CONSTANT) continue;
    *link_of(list) |= KEEP;
    room += *list;
  }
  room /= 32;
  for (u64 *at = h->recent; at != mark; at = previous(*link_of(at))) {
    if (!room--) return keep(h, state, 8);
  }
  for (u64 *at = h->recent; at != mark; at = previous(*link_of(at))) {
    if (*size_of(at) < 256 && !*at) *link_of(at) |= KEEP;
  }
}

// Save the result of a constant, and detach what its initializer has allocated,
// so that everything copies it before a change. The collector finds these
// allocations through their sizes, which nothing else reads.
ROUTINE void freeze(Heap *h, u64 result) {
  ((u64 *)((u8 *)h + GLOBALS))[h->constants++] = result;
  u64 *list = h->recent;
  h->recent = NULL;
  while (list) {
    u64 *next = previous(*link_of(list));
    *link_of(list) = CONSTANT;
    *size_of(list) = (u64)h->frozen;
    h->frozen = list;
    list = next;
  }
}

// Room for numbers and counted nodes, which stays in use until the program
// ends. Make sure that this many words and a header fit in one block.
static inline u64 *reserve(Heap *h, u64 count) {
  if (__builtin_expect((u64)(h->limit - h->cursor) <= count, 0)) {
    if (count >> 40) failed();
    u64 size = (count * 8 + 8 + PAGE - 1) & -PAGE;
    if (size < 1 << 20) size = 1 << 20;
    h->cursor = map(size, 0);
    h->limit = h->cursor + size / 8;
  }
  return h->cursor;
}

static inline u64 *words(Heap *h, u64 count) {
  u64 *at = reserve(h, count);
  h->cursor = at + count + 1;
  *at = count;
  return at;
}

// A counted node has the number of references, a bitmap of its fields that are
// nodes too, and up to three fields. Free nodes link through the first.
QUICK u64 *alloc(Heap *h, u64 header) {
  u64 *node = h->free;
  h->live++;
  if (node) {
    h->free = (u64 *)node[1];
  } else {
    node = words(h, 3);
  }
  *node = header;
  return node;
}

static inline void add_reference(u64 *node) {
  if (!node) return;
  u32 *count = (u32 *)node;
  if (*count == 0 || ++*count == 0) __builtin_trap();
}

static inline int drop_reference(u64 *node) {
  u32 *count = (u32 *)node;
  if (*count == 0) __builtin_trap();
  return --*count == 0;
}

static inline void put(Heap *h, u64 *node) {
  h->live--;
  node[1] = (u64)h->free;
  h->free = node;
}

QUICK void retain(Heap *h, u64 *node) { add_reference(node); }

// The fields of a node have been read. The last owner passes on its
// references to them, and any other needs new ones.
QUICK void recycle(Heap *h, u64 *node) {
  if (drop_reference(node)) return put(h, node);
  for (int i = 0; i < 3; i++) {
    if (*node >> (32 + i) & 1) add_reference((u64 *)node[i + 1]);
  }
}

// A node without owners waits in a list, so a long chain needs no stack. The
// link shares the header with the bitmap.
static inline u64 *drop(u64 *node, u64 *dead) {
  if (!node || !drop_reference(node)) return dead;
  *node = (u64)dead | *node >> 32 << 56;
  return node;
}
QUICK void release(Heap *h, u64 *node) {
  u64 *dead = drop(node, NULL);
  while (dead) {
    node = dead;
    u64 header = *node;
    dead = (u64 *)(header << 8 >> 8);
    for (int i = 0; i < 3; i++) {
      if (header >> (56 + i) & 1) dead = drop((u64 *)node[i + 1], dead);
    }
    put(h, node);
  }
}
