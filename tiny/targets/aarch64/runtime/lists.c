// This includes constants.
static inline int is_shared(u64 *list) { return *link_of(list) & SHARED; }

static inline u8 *item(u64 *list, u64 at, u64 stride) { return (u8 *)(list + 1) + at * stride; }

static inline void put_item(u8 *to, u64 value, u64 stride) {
  switch (stride) {
    case 1: *to = value; return;
    case 2: *(u16 *)to = value; return;
    case 4: *(u32 *)to = value; return;
    default: *(u64 *)to = value;
  }
}

ROUTINE u64 equal_words(Heap *h, u64 *a, u64 *b, u64 stride) {
  if (*a != *b) return 0;
  u64 n = *a * stride;
  for (; n >= 8; n -= 8) {
    if (*++a != *++b) return 0;
  }
  // Shift out what follows the last bytes.
  return !n || (a[1] ^ b[1]) << (64 - 8 * n) == 0;
}

// Large numbers can be equal at different addresses.
ROUTINE u64 equal_numbers(Heap *h, u64 *a, u64 *b) {
  if (*a != *b) return 0;
  for (u64 i = *a; i; i--) {
    if (a[i] != b[i] && exact_compare(h, a[i], b[i]) != 1) return 0;
  }
  return 1;
}

static u64 *copy_range(Heap *h, const void *items, u64 count, u64 stride) {
  u64 *list = array(h, count, stride);
  copy(list + 1, items, count * stride);
  return list;
}

static u64 *copy_list(Heap *h, u64 *list, u64 stride) {
  return copy_range(h, list + 1, *list, stride);
}

ROUTINE u64 *sublist(Heap *h, u64 *list, u64 start, u64 count, u64 stride) {
  if (start > *list) start = *list;
  if (count > *list - start) count = *list - start;
  return copy_range(h, item(list, start, stride), count, stride);
}

// A prefix of a private list can keep its storage.
ROUTINE u64 *trim(Heap *h, u64 *list, u64 start, u64 count, u64 stride) {
  if (start || is_shared(list)) return sublist(h, list, start, count, stride);
  if (count < *list) *list = count;
  return list;
}

// Without 0 items it's the same list. The rest of a private list becomes a view.
// A copy leaves room for the header of one, to drop more items from it later.
ROUTINE u64 *suffix(Heap *h, u64 *list, u64 start, u64 stride) {
  if (!start) return list;
  u64 count = *list - start, *base = NULL, *rest = (u64 *)item(list, start, stride) - 1;
  if (!h->views) return copy_range(h, rest + 1, count, stride);
  if (!is_shared(list)) base = base_of(list);
  if (!base || (base == list && start * stride < LIST_HEADER)) {
    u64 bytes = count * stride + LIST_HEADER;
    base = array_bytes(h, bytes / 8, bytes);  // The collector reads this far.
    copy(base + 4, rest + 1, count * stride);
    rest = base + 3;
  }
  *size_of(rest) = (u64)base | 1;
  *link_of(rest) = 0;
  *rest = count;
  return rest;
}

ROUTINE u64 *repeat_word(Heap *h, u64 word, u64 count, u64 stride) {
  u64 *list = array(h, count, stride);
  for (u64 bits = 8 * stride; bits < 64; bits *= 2) word |= word << bits;
  fill(list + 1, word, (count * stride + 7) / 8);
  return list;
}

ROUTINE u64 *flatten(Heap *h, u64 *lists, u64 stride) {
  u64 count = 0;
  for (u64 i = 1; i <= *lists; i++) {
    if (__builtin_add_overflow(count, *(u64 *)lists[i], &count)) failed();
  }
  u64 *list = array(h, count, stride);
  u8 *to = (u8 *)(list + 1);
  for (u64 i = 1; i <= *lists; i++) {
    u64 *from = (u64 *)lists[i], bytes = *from * stride;
    copy(to, from + 1, bytes);
    to += bytes;
  }
  return list;
}

// Mark each item as shared. A byte this far from an item says whether it is.
ROUTINE void share_items(Heap *h, u64 *list, i64 offset) {
  for (u64 i = *list; i; i--) {
    u8 *item = (u8 *)list[i];
    if ((i64)item > 0 && !(item[offset] & SHARED)) item[offset] |= SHARED;
  }
}

// Mark the items of a shared list, before another list gets them too.
ROUTINE void share_copied(Heap *h, u64 *list, i64 offset) {
  if (is_shared(list)) share_items(h, list, offset);
}

// The low bit forces a copy. The other bits locate each item's sharing bit.
static int must_copy(Heap *h, u64 *list, i64 mode) {
  if (!(mode & 1) && !is_shared(list)) return 0;
  if (mode & ~1LL) share_items(h, list, mode & ~1LL);
  return 1;
}

ROUTINE u64 *set_word(Heap *h, u64 *list, u64 at, u64 value, i64 mode, u64 stride) {
  if (must_copy(h, list, mode)) list = copy_list(h, list, stride);
  if (at < *list) put_item(item(list, at, stride), value, stride);
  return list;
}

ROUTINE u64 *swap(Heap *h, u64 *list, u64 i, u64 j, i64 mode, u64 stride) {
  if (must_copy(h, list, mode)) list = copy_list(h, list, stride);
  if (i < *list && j < *list) {
    u8 *a = item(list, i, stride), *b = item(list, j, stride);
    u64 first = *(u64 *)a, second = *(u64 *)b;
    put_item(a, second, stride);
    put_item(b, first, stride);
  }
  return list;
}

// Make room for more items at the end. A list that can change grows in place.
static inline u64 *grow(Heap *h, u64 *list, u64 more, int shared, u64 stride) {
  u64 count = *list, *result = list;
  if (shared) {
    result = array(h, count + more, stride);
  } else {
    u64 *base = base_of(list), end = item(list, count + more, stride) - (u8 *)(base + 1);
    if (end + LIST_HEADER > *size_of(base)) {
      result = array(h, 2 * (count + more), stride);
    } else {
      *base = end / 8;  // The collector reads this far.
    }
  }
  if (result != list) copy(result + 1, list + 1, count * stride);
  *result = count + more;
  return result;
}

ROUTINE u64 *append(Heap *h, u64 *list, u64 value, i64 mode, u64 stride) {
  u64 at = *list;
  list = grow(h, list, 1, must_copy(h, list, mode), stride);
  put_item(item(list, at, stride), value, stride);
  return list;
}

ROUTINE u64 *concat(Heap *h, u64 *a, u64 *b, u64 stride) {
  u64 *list = array(h, *a + *b, stride);
  copy(list + 1, a + 1, *a * stride);
  copy(item(list, *a, stride), b + 1, *b * stride);
  return list;
}

ROUTINE u64 *extend(Heap *h, u64 *a, u64 *b, u64 stride) {
  u64 count = *a, *list = grow(h, a, *b, a == b || is_shared(a), stride);
  copy(item(list, count, stride), b + 1, *b * stride);
  return list;
}

ROUTINE u64 *cons(Heap *h, u64 value, u64 *list, u64 stride) {
  u64 *result = array(h, *list + 1, stride);
  put_item(item(result, 0, stride), value, stride);
  copy(item(result, 1, stride), list + 1, *list * stride);
  return result;
}

// Both stable sorts move indices between two buffers, then gather the original
// values once.
static u64 *gather(u64 *list, const u64 *order, u64 *result, u64 stride) {
  for (u64 i = 0; i < *list; i++) {
    put_item(item(result, i, stride), *(u64 *)item(list, order[i + 1], stride), stride);
  }
  return result;
}

// Bytewise radix sort for keys that are words. It skips a byte that is the same
// in every key.
ROUTINE u64 *sort(Heap *h, u64 *list, u64 *keys, u64 stride) {
  u64 n = *list;
  if (n <= 1) return copy_list(h, list, stride);
  u64 *from = array(h, n, 8), *to = array(h, n, 8), all = -1, any = 0;
  for (u64 i = 0; i < n; i++) {
    from[i + 1] = i;
    all &= keys[i + 1];
    any |= keys[i + 1];
  }
  for (int shift = 0; shift < 64; shift += 8) {
    if (!((all ^ any) >> shift & 255)) continue;
    u64 next[256];
    fill(next, 0, 256);
    for (u64 i = 1; i <= n; i++) next[keys[i] >> shift & 255]++;
    u64 sum = 1;
    for (int i = 0; i < 256; i++) {
      u64 size = next[i];
      next[i] = sum;
      sum += size;
    }
    for (u64 i = 1; i <= n; i++) to[next[keys[from[i] + 1] >> shift & 255]++] = from[i];
    u64 *other = from;
    from = to;
    to = other;
  }
  return gather(list, from, to, stride);
}

static u64 *merge_sort(Heap *h, u64 *list, u64 *keys, u64 stride) {
  u64 n = *list, *from = array(h, n, 8), *to = array(h, n, 8);
  for (u64 i = 0; i < n; i++) from[i + 1] = i;
  for (u64 run = 1; run < n; run *= 2) {
    for (u64 start = 1; start <= n; start += 2 * run) {
      u64 i = start, middle = start + run, j = middle, end = middle + run;
      if (middle > n + 1) j = middle = n + 1;
      if (end > n + 1) end = n + 1;
      for (u64 at = start; at < end; at++) {
        int left =
            i < middle && (j == end || exact_compare(h, keys[from[i] + 1], keys[from[j] + 1]) < 2);
        to[at] = from[left ? i++ : j++];
      }
    }
    u64 *other = from;
    from = to;
    to = other;
  }
  return gather(list, from, to, stride);
}

// Sort by keys that are numbers of any size. Small ones become sortable words
// when their sign bit flips.
ROUTINE u64 *sort_numbers(Heap *h, u64 *list, u64 *keys, u64 stride) {
  u64 n = *list;
  if (n <= 1) return copy_list(h, list, stride);
  for (u64 i = 1; i <= n; i++) {
    if (!SMALL_NUMBER(keys[i])) return merge_sort(h, list, keys, stride);
  }
  for (u64 i = 1; i <= n; i++) keys[i] ^= 1ULL << 63;
  return sort(h, list, keys, stride);
}
