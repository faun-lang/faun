static inline int is_constant(u64 *list) { return *link_of(list) == CONSTANT; }
// This includes constants.
static inline int is_shared(u64 *list) { return *link_of(list) & SHARED; }

ROUTINE u64 equal_words(Heap *h, u64 *a, u64 *b) {
  u64 n = *a;
  for (u64 i = 0; i <= n; i++) {
    if (a[i] != b[i]) return 0;
  }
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

static u64 *copy_range(Heap *h, const u64 *items, u64 count) {
  u64 *list = array(h, count);
  copy(list + 1, items, count);
  return list;
}

ROUTINE u64 *copy_list(Heap *h, u64 *list) { return copy_range(h, list + 1, *list); }

ROUTINE u64 *sublist(Heap *h, u64 *list, u64 start, u64 count) {
  if (start > *list) start = *list;
  if (count > *list - start) count = *list - start;
  return copy_range(h, list + 1 + start, count);
}

// A prefix of a private list can keep its storage.
ROUTINE u64 *trim(Heap *h, u64 *list, u64 start, u64 count) {
  if (start || is_shared(list)) return sublist(h, list, start, count);
  if (count < *list) *list = count;
  return list;
}

// Without 0 items it's the same list. The rest of a private list becomes a view.
// A copy leaves room for the header of one, to drop more items from it later.
ROUTINE u64 *suffix(Heap *h, u64 *list, u64 start) {
  if (!start) return list;
  u64 *rest = list + start, count = *list - start, *base = NULL;
  if (!h->views) return copy_range(h, rest + 1, count);
  if (!is_shared(list)) base = base_of(list);
  if (!base || (base == list && start < 3)) {
    base = array(h, count + 3);
    copy(base + 4, rest + 1, count);
    rest = base + 3;
  }
  *size_of(rest) = (u64)base | 1;
  *link_of(rest) = 0;
  *rest = count;
  return rest;
}

ROUTINE u64 *repeat_word(Heap *h, u64 word, u64 count) {
  u64 *list = array(h, count);
  fill(list + 1, word, count);
  return list;
}

ROUTINE u64 *flatten(Heap *h, u64 *lists) {
  u64 count = 0;
  for (u64 i = 1; i <= *lists; i++) {
    if (__builtin_add_overflow(count, *(u64 *)lists[i], &count)) failed();
  }
  u64 *list = array(h, count), *to = list + 1;
  for (u64 i = 1; i <= *lists; i++) {
    u64 *from = (u64 *)lists[i];
    copy(to, from + 1, *from);
    to += *from;
  }
  return list;
}

// Another function can return a constant list for one that this may change.
static inline u64 *writable(Heap *h, u64 *list) {
  return is_constant(list) ? copy_list(h, list) : list;
}

ROUTINE u64 *set_word(Heap *h, u64 *list, u64 at, u64 item) {
  list = writable(h, list);
  if (at < *list) list[at + 1] = item;
  return list;
}

ROUTINE u64 *swap(Heap *h, u64 *list, u64 i, u64 j) {
  list = writable(h, list);
  if (i < *list && j < *list) {
    u64 item = list[i + 1];
    list[i + 1] = list[j + 1];
    list[j + 1] = item;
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

ROUTINE u64 *copy_items(Heap *h, u64 *list, i64 offset) {
  list = copy_list(h, list);
  if (offset) share_items(h, list, offset);
  return list;
}

// Only a private list can be changed.
ROUTINE u64 *own_list(Heap *h, u64 *list, i64 offset) {
  return is_shared(list) ? copy_items(h, list, offset) : list;
}

// Make room for more items at the end. A list that can change grows in place.
static inline u64 *grow(Heap *h, u64 *list, u64 more) {
  u64 count = *list, *result = list;
  if (is_constant(list)) {
    result = array(h, count + more);
  } else {
    u64 *base = base_of(list), end = list - base + count + more;
    if (end * 8 + LIST_HEADER > *size_of(base)) {
      result = array(h, 2 * (count + more));
    } else {
      *base = end;  // The collector reads this far.
    }
  }
  if (result != list) copy(result + 1, list + 1, count);
  *result = count + more;
  return result;
}

ROUTINE u64 *append(Heap *h, u64 *list, u64 item) {
  u64 at = *list + 1;
  list = grow(h, list, 1);
  list[at] = item;
  return list;
}

ROUTINE u64 *concat(Heap *h, u64 *a, u64 *b) {
  u64 *list = array(h, *a + *b);
  copy(list + 1, a + 1, *a);
  copy(list + 1 + *a, b + 1, *b);
  return list;
}

ROUTINE u64 *extend(Heap *h, u64 *a, u64 *b) {
  if (a == b || is_shared(a)) return concat(h, a, b);
  u64 count = *a, *list = grow(h, a, *b);
  copy(list + 1 + count, b + 1, *b);
  return list;
}

ROUTINE u64 *cons(Heap *h, u64 item, u64 *list) {
  u64 *result = array(h, *list + 1);
  result[1] = item;
  copy(result + 2, list + 1, *list);
  return result;
}

// Both stable sorts move indices between two buffers, then gather the original
// values once.
static u64 *gather(const u64 *list, const u64 *order, u64 *result) {
  for (u64 i = 1; i <= *list; i++) result[i] = list[order[i] + 1];
  return result;
}

// Bytewise radix sort for keys that are words. It skips a byte that is the same
// in every key.
ROUTINE u64 *sort(Heap *h, u64 *list, u64 *keys) {
  u64 n = *list;
  if (n <= 1) return copy_list(h, list);
  u64 *from = array(h, n), *to = array(h, n), all = -1, any = 0;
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
  return gather(list, from, to);
}

static u64 *merge_sort(Heap *h, u64 *list, u64 *keys) {
  u64 n = *list, *from = array(h, n), *to = array(h, n);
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
  return gather(list, from, to);
}

// Sort by keys that are numbers of any size. Small ones become sortable words
// when their sign bit flips.
ROUTINE u64 *sort_numbers(Heap *h, u64 *list, u64 *keys) {
  u64 n = *list;
  if (n <= 1) return copy_list(h, list);
  for (u64 i = 1; i <= n; i++) {
    if (!SMALL_NUMBER(keys[i])) return merge_sort(h, list, keys);
  }
  for (u64 i = 1; i <= n; i++) keys[i] ^= 1ULL << 63;
  return sort(h, list, keys);
}
