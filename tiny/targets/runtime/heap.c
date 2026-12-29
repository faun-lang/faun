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
    // Map at least as much as all before, so that a large heap gets huge pages.
    u64 least = h->mapped > 1 << 20 ? h->mapped : 1 << 20;
    if (size < least) size = least;
    h->mapped += size;
    h->cursor = map(size, 0);
    h->limit = h->cursor + size / 8;
  }
  return h->cursor;
}

// Free slots of one size link through their second word.
QUICK __attribute__((noinline)) void refill(Heap *h, u64 size) {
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
  // A record has at most 64 fields, one per bit in its mask.
  if (kind == RECORD && size > SMALL_MAX) __builtin_trap();
  if (size <= SMALL_MAX) {
    u64 **slots = &h->slots[size / 8];
    if (__builtin_expect(!*slots, 0)) refill(h, size);
    slot = *slots;
    *slots = (u64 *)slot[1];
  } else {
    // A power of two, so that a later list of a similar size can use it.
    u64 log = 64 - __builtin_clzll((size - 1) | PAGE / 2);
    size = 1ULL << log;
    slot = log <= KEEP_LOG ? h->large[log] : NULL;
    if (slot) {
      h->large[log] = (u64 *)slot[1];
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
  for (u64 i = HEADER; i < size / 8; i++) slot[i] = 0xdead;
#endif
  u64 **slots;
  if (size <= SMALL_MAX) slots = &h->slots[size / 8];
  else if (size <= 1 << KEEP_LOG) slots = &h->large[__builtin_ctzll(size)];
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

QUICK __attribute__((noinline)) void release(Heap *h, u64 *dead) {
  while (dead) {
    u64 *value = dead;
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

QUICK void drop(Heap *h, u64 *value) {
  if (decrement(value, NULL)) release(h, value);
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
