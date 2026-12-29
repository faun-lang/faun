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
  const u8 *p = (u8 *)(a + 1), *q = (u8 *)(b + 1);
  while (n--) if (*p++ != *q++) return 0;
  return 1;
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

// A non-consuming operation copied pointers into a new list.
QUICK void share_items(Heap *h, u64 *list) {
  manage(h, list);
  for (u64 i = *list; i; i--) hold(h, (u64 *)list[i]);
}

// A prefix of a private list keeps the buffer and the claims it needs.
ROUTINE u64 *sublist(Heap *h, u64 *list, u64 start, u64 count, u64 stride) {
  if (start > *list) start = *list;
  if (count > *list - start) count = *list - start;
  if (!start && !is_shared(list)) {
    if (managed(list)) {
      for (u64 i = *list; i > count; i--) drop(h, (u64 *)list[i]);
    }
    *list = count;
    return list;
  }
  u64 *result = copy_range(h, item(list, start, stride), count, stride);
  if (managed(list)) share_items(h, result);
  drop(h, list);
  return result;
}

// Only the allocation size at base[-2] must survive a private drop. A copy
// leaves room for that word so even dropping one byte at a time copies once.
ROUTINE u64 *suffix(Heap *h, u64 *list, u64 start, u64 stride) {
  if (!start) return list;
  u64 count = *list - start, *rest = (u64 *)item(list, start, stride) - 1;
  u64 *base = is_shared(list) ? NULL : base_of(list);
  if (!base || (base == list && start * stride < 8)) {
    base = array_bytes(h, 0, count * stride + 8);
    copy(base + 2, rest + 1, count * stride);
    rest = base + 1;
    rest[-1] = 1;
    *rest = count;
    if (managed(list)) share_items(h, rest);
    drop(h, list);
  } else {
    if (managed(list)) {
      for (u64 i = start; i; i--) drop(h, (u64 *)list[i]);
    }
    rest[-1] = list[-1];
    *rest = count;
  }
  rest[-2] = (u64)base | 1;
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

// A private list or record gives up its own claim at a known position.
QUICK u64 *take_item(Heap *h, u64 *list, u64 i) {
  u64 *value = (u64 *)list[i + 1];
  if (is_shared(list)) hold(h, value);
  else list[i + 1] = 0;
  return value;
}

// Consume a list and return a private buffer with room for more items.
// Resizing a private buffer transfers its claims without visiting the items.
static u64 *grow(Heap *h, u64 *list, u64 more, u64 mode, u64 stride) {
  u64 count = *list, *result = list;
  if (is_shared(list)) {
    result = array(h, count + more, stride);
    copy(result + 1, list + 1, count * stride);
    *result = count;
    if (mode) share_items(h, result);
    drop(h, list);
  } else {
    u64 *base = base_of(list);
    u64 end = item(list, count + more, stride) - (u8 *)(base - HEADER);
    if (end > base[-2]) {
      result = array(h, 2 * (count + more), stride);
      copy(result + 1, list + 1, count * stride);
      discard(h, list);
    }
    if (mode) manage(h, result);
  }
  *result = count + more;
  return result;
}

ROUTINE u64 *set_word(Heap *h, u64 *list, u64 at, u64 value, u64 mode, u64 stride) {
  if (at < *list) {
    list = grow(h, list, 0, mode, stride);
    if (mode) drop(h, (u64 *)list[at + 1]);
    put_item(item(list, at, stride), value, stride);
  } else if (mode) drop(h, (u64 *)value);
  return list;
}

ROUTINE u64 *private(Heap *h, u64 *list, u64 stride) { return grow(h, list, 0, 0, stride); }

ROUTINE u64 *swap(Heap *h, u64 *list, u64 i, u64 j, u64 mode, u64 stride) {
  if (i != j && i < *list && j < *list) {
    list = grow(h, list, 0, mode, stride);
    u8 *a = item(list, i, stride), *b = item(list, j, stride);
    u64 first[14];
    copy(first, a, stride);
    copy(a, b, stride);
    copy(b, first, stride);
  }
  return list;
}

ROUTINE u64 *append(Heap *h, u64 *list, u64 value, u64 mode, u64 stride) {
  u64 at = *list;
  list = grow(h, list, 1, mode, stride);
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
  if (a == b) {
    u64 *result = concat(h, a, b, stride);
    drop(h, a);
    return result;
  }
  u64 count = *a, *list = grow(h, a, *b, 0, stride);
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
static u64 *gather(Heap *h, u64 *list, u64 *order, u64 *other, u64 stride) {
  discard(h, other);
  u64 *result = array(h, *list, stride);
  for (u64 i = 0; i < *list; i++) {
    copy(item(result, i, stride), item(list, order[i + 1], stride), stride);
  }
  discard(h, order);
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
  return gather(h, list, from, to, stride);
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
  return gather(h, list, from, to, stride);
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
