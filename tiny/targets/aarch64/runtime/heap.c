// Lists and records point at the length or the field bitmap. The word before
// that holds the reference count and kind. A literal has all its bits set.
#define POINTERS (1ULL << 32)
#define RECORD (2ULL << 32)
#define LIST_HEADER 24
#define IMMORTAL (~0ULL)

static inline int is_shared(u64 *list) { return (u32)list[-1] != 1; }
static inline int managed(u64 *list) { return list[-1] >> 32 == 1; }

// A view replaces a list's header. Its size word points at the allocation.
static inline u64 *base_of(u64 *list) {
  return list[-2] & 1 ? (u64 *)(list[-2] - 1) : list;
}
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

// Free slots of one size link through their second word.
COLD void refill(Heap *h, u64 size) {
  u64 *start = reserve(h, 511), *next = NULL;
  h->cursor = start + 512;
  for (u64 at = 4096; at >= size;) {
    at -= size;
    u64 *slot = start + at / 8;
    slot[0] = size;
    slot[1] = (u64)next;
    next = slot;
  }
  h->slots[size / 8] = next;
}

static inline u64 *take(Heap *h, u64 first, u64 size, u64 kind) {
  u64 *slot;
  if (size <= SMALL_MAX) {
    u64 **slots = &h->slots[size / 8];
    if (__builtin_expect(!*slots, 0)) refill(h, size);
    slot = *slots;
    *slots = (u64 *)slot[1];
  } else {
    size = (size + PAGE - 1) & -PAGE;
    slot = h->large;
    if (slot && slot[0] == size) {
      h->large = (u64 *)slot[1];
    } else {
      slot = map(size, 0);
      slot[0] = size;
    }
  }
  slot[1] = kind | 1;
  slot[2] = first;
  return slot + HEADER;
}

QUICK u64 *record(Heap *h, u64 mask, u64 size) { return take(h, mask, size, RECORD); }

// A list with room for this many bytes of items, which aren't set.
static u64 *array_bytes(Heap *h, u64 count, u64 bytes) {
  if (bytes >> 48) failed();
  u64 size = bytes + LIST_HEADER;
  if (size <= SMALL_MAX) size = 2ULL << (63 - __builtin_clzll(size - 1));
  return take(h, count, size, 0);
}

static u64 *array(Heap *h, u64 count, u64 stride) {
  u64 bytes;
  if (__builtin_mul_overflow(count, stride, &bytes)) failed();
  return array_bytes(h, count, bytes);
}

ROUTINE u64 *new_array(Heap *h, u64 zero, u64 count, u64 stride) { return array(h, count, stride); }

static inline void discard(Heap *h, u64 *value) {
  u64 *slot = base_of(value) - HEADER;
  u64 size = *slot;
#ifdef STRESS
  fill(slot + HEADER, 0xdead, size / 8 - HEADER);
#endif
  u64 **slots;
  if (size <= SMALL_MAX) slots = &h->slots[size / 8];
  else if (!h->large || h->large[0] == size) slots = &h->large;
  else return unmap(slot, size);
  slot[1] = (u64)*slots;
  *slots = slot;
}

QUICK void manage(Heap *h, u64 *list) { list[-1] |= POINTERS; }

QUICK void hold(Heap *h, u64 *value) {
  if ((i64)value <= 0 || value[-1] == IMMORTAL) return;
  if ((u32)value[-1] == 0 || (u32)++value[-1] == 0) __builtin_trap();
}

// A dead value's count becomes the link to the other values awaiting release.
// Its kind fits above the address. Even deep chains use constant stack space.
static inline u64 *decrement(u64 *value, u64 *dead) {
  if ((i64)value <= 0 || value[-1] == IMMORTAL) return dead;
  if ((u32)value[-1] == 0) __builtin_trap();
  if ((u32)--value[-1]) return dead;
  value[-1] = (u64)dead | value[-1] << 30;
  return value;
}

QUICK void drop(Heap *h, u64 *value) {
  u64 *dead = decrement(value, NULL);
  while (dead) {
    value = dead;
    u64 header = value[-1];
    dead = (u64 *)(header << 2 >> 2);
    if (header >> 62 == 1) {
      for (u64 i = *value; i; i--) dead = decrement((u64 *)value[i], dead);
    } else if (header >> 62 == 2) {
      for (u64 mask = *value; mask; mask &= mask - 1) {
        dead = decrement((u64 *)value[1 + __builtin_ctzll(mask)], dead);
      }
    }
    discard(h, value);
  }
}

// A constant keeps its claim until the program exits.
ROUTINE void freeze(Heap *h, u64 result) {
  ((u64 *)((u8 *)h + GLOBALS))[h->constants++] = result;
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
static inline u64 *drop_node(u64 *node, u64 *dead) {
  if (!node || !drop_reference(node)) return dead;
  *node = (u64)dead | *node >> 32 << 56;
  return node;
}
QUICK void release(Heap *h, u64 *node) {
  u64 *dead = drop_node(node, NULL);
  while (dead) {
    node = dead;
    u64 header = *node;
    dead = (u64 *)(header << 8 >> 8);
    for (int i = 0; i < 3; i++) {
      if (header >> (56 + i) & 1) dead = drop_node((u64 *)node[i + 1], dead);
    }
    put(h, node);
  }
}
