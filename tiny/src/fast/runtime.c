// The runtime of compiled programs: memory, lists, large naturals and the host.
// Built once with general registers only, so a call from compiled code never
// touches a floating-point register.
typedef unsigned long u64;
typedef unsigned int u32;
typedef unsigned short u16;
typedef unsigned char u8;
typedef unsigned __int128 u128;

#define BIG (1ul << 63)
#define FIXED 0x40000000u // the count of an object in the image
#define BUF 0xffff
#define NATURAL 0xfffe
#define HEAP 0x40000000ul
#define hot __attribute__((visibility("default")))

// Every object starts with this. `words` is the size of a cell, or a kind.
// `desc` has two bits for each word of a cell: 1 for a pointer, 2 for a Nat.
typedef struct {
  u32 rc;
  u16 tag, words;
  u64 desc;
} Obj;
// A list's memory. Elements first..last are initialized and owned by it. A list
// is a buffer and a view: the start in the high half, the length in the low.
// `desc` packs the element: kinds in 32 bits, words in 8, width in 8.
typedef struct {
  Obj o;
  u32 cap, first, last, pad;
  u8 data[];
} Buf;
typedef struct {
  Obj o; // desc is the number of limbs
  u64 limb[];
} Big;

u64 *args; // argc, argv...
u64 spill[64];
static u8 *bump, *limit;
void *lists[96];

static long sys(long n, long a, long b, long c, long d, long e, long f) {
  register long r10 __asm__("r10") = d, r8 __asm__("r8") = e, r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "+a"(n) : "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return n;
}

__attribute__((noreturn)) static void fail(const char *text) {
  long n = 0;
  while (text[n]) n++;
  sys(1, 2, (long)text, n, 0, 0, 0);
  for (;;) sys(231, 1, 0, 0, 0, 0, 0);
}

void copy(void *to, const void *from, u64 n) {
  __asm__ volatile("rep movsb" : "+D"(to), "+S"(from), "+c"(n) : : "memory");
}
// Buffers lie apart and their sizes are whole elements.
static void move(void *to, const void *from, u64 n) {
  if (n > 256) return copy(to, from, n);
  u8 *t = to;
  const u8 *f = from;
  for (; n >= 8; n -= 8, t += 8, f += 8) *(u64 *)t = *(const u64 *)f;
  for (; n; n--) *t++ = *f++;
}

u64 *setup(void) {
  // Ignore SIGPIPE, so that writing to a closed pipe returns an error.
  u64 ignore[4] = {1};
  sys(13, 13, (long)ignore, 0, 8, 0, 0);
  // Reserve address space only. Pages become real when they are first used.
  u64 size = 1ul << 42;
  long at = -1;
  while (size >= 1ul << 28) {
    at = sys(9, HEAP, size, 3, 0x4022 | 0x100000, -1, 0);
    if (at > 0) break;
    size >>= 1;
  }
  if (at < 0) fail("error: the system has no memory left\n");
  u64 stack = size >> 3;
  bump = (u8 *)at + stack;
  limit = (u8 *)at + size;
  return (u64 *)((u8 *)at + stack - 64);
}

static u32 class_of(u64 n) {
  if (n <= 512) return (n + 15) >> 4;
  return 32 + (64 - __builtin_clzl(n - 1)) - 9;
}
static u64 class_size(u32 c) { return c <= 32 ? c << 4 : 1ul << (c - 32 + 9); }

static void *take(u64 n) {
  u32 c = class_of(n);
  void *p = lists[c];
  if (p) {
    lists[c] = *(void **)p;
    return p;
  }
  u64 size = class_size(c);
  if (bump + size > limit) fail("error: out of memory\n");
  p = bump;
  bump += size;
  return p;
}
static void give(void *p, u64 n) {
  u32 c = class_of(n);
  *(void **)p = lists[c];
  lists[c] = p;
}

#define KINDS(e) ((u32)(e))
#define WORDS(e) ((e) >> 32 & 255)
#define WIDTH(e) ((e) >> 40 & 255)
#define STRIDE(e) (WORDS(e) * WIDTH(e))
#define LEN(v) ((u32)(v))
#define START(v) ((v) >> 32)
#define VIEW(s, n) ((u64)(s) << 32 | (n))
#define AT(b, i) ((b)->data + (u64)(i) * STRIDE((b)->o.desc))

static void drop(Obj *p);
static void drop_word(u64 w, u32 kind) {
  if (kind == 1 || (kind == 2 && w >> 63)) drop((Obj *)(w & ~BIG));
}
static void keep_word(u64 w, u32 kind) {
  if (kind == 1 || (kind == 2 && w >> 63)) ((Obj *)(w & ~BIG))->rc++;
}
static void drop_items(Buf *b, u32 from, u32 to) {
  u64 e = b->o.desc;
  if (!KINDS(e)) return;
  u64 *w = (u64 *)AT(b, from);
  for (; from < to; from++)
    for (u32 k = KINDS(e), i = 0; i < WORDS(e); i++, k >>= 2) drop_word(*w++, k & 3);
}
static void keep_items(Buf *b, u32 from, u32 to) {
  u64 e = b->o.desc;
  if (!KINDS(e)) return;
  u64 *w = (u64 *)AT(b, from);
  for (; from < to; from++)
    for (u32 k = KINDS(e), i = 0; i < WORDS(e); i++, k >>= 2) keep_word(*w++, k & 3);
}
static void give_buf(Buf *b) { give(b, sizeof(Buf) + b->cap * STRIDE(b->o.desc)); }

// The last use of an object is over, and its count is zero.
hot void destroy(Obj *p) {
  if ((u64)p < HEAP) {
    p->rc = FIXED;
    return;
  }
  if (p->words == BUF) {
    Buf *b = (Buf *)p;
    drop_items(b, b->first, b->last);
    return give_buf(b);
  }
  if (p->words == NATURAL) return give(p, 16 + 8 * p->desc);
  u64 *w = (u64 *)(p + 1);
  for (u64 d = p->desc; d; d >>= 2) drop_word(*w++, d & 3);
  give(p, 16 + 8ul * p->words);
}
static void drop(Obj *p) {
  if (!--p->rc) destroy(p);
}
hot void *cell(u64 bytes) { return take(bytes); }

// Lists.

static Buf *new_buf(u64 e, u64 cap) {
  if (cap > 0xffffffff) fail("error: a list is too long\n");
  u64 stride = STRIDE(e);
  // Use the whole size class.
  if (stride) cap = (class_size(class_of(sizeof(Buf) + cap * stride)) - sizeof(Buf)) / stride;
  if (cap > 0xffffffff) cap = 0xffffffff;
  Buf *b = take(sizeof(Buf) + cap * stride);
  b->o = (Obj){1, 0, BUF, e};
  b->cap = cap;
  return b;
}
static int unique(Buf *b) { return b->o.rc == 1; }
// Leave only the elements of the view in a buffer with one owner.
static void trim(Buf *b, u64 v) {
  drop_items(b, b->first, START(v));
  drop_items(b, START(v) + LEN(v), b->last);
  b->first = START(v);
  b->last = START(v) + LEN(v);
}
// Move the elements of a view that the caller owns to position `to`.
static void fill(Buf *n, u32 to, Buf *b, u64 v) {
  u64 stride = STRIDE(n->o.desc);
  move(AT(n, to), AT(b, START(v)), LEN(v) * stride);
  if (unique(b)) {
    trim(b, v);
    give_buf(b);
  } else {
    keep_items(b, START(v), START(v) + LEN(v));
    drop(&b->o);
  }
}
static u64 more(u64 n) { return n < 4 ? 8 : 2 * n; }

static void put(Buf *b, u32 i, const u64 *x) {
  u8 *p = AT(b, i);
  u64 e = b->o.desc;
  switch (WIDTH(e)) {
  case 1: *p = *x; break;
  case 2: *(u16 *)p = *x; break;
  case 4: *(u32 *)p = *x; break;
  default:
    for (u32 k = 0; k < WORDS(e); k++) ((u64 *)p)[k] = x[k];
  }
}

// Arguments: buffer, view, element, words. Results: buffer, view.
hot void push(u64 *a) {
  Buf *b = (Buf *)a[0];
  u64 v = a[1], n = LEN(v);
  if (unique(b)) trim(b, v);
  if (b->first != START(v) || !b->first) {
    Buf *to = new_buf(a[2], more(n));
    to->last = to->cap;
    to->first = to->cap - n;
    fill(to, to->first, b, v);
    b = to;
  }
  put(b, --b->first, a + 3);
  a[0] = (u64)b;
  a[1] = VIEW(b->first, n + 1);
}
hot void append(u64 *a) {
  Buf *b = (Buf *)a[0];
  u64 v = a[1], n = LEN(v);
  if (unique(b)) trim(b, v);
  if (b->last != START(v) + n || b->last == b->cap) {
    Buf *to = new_buf(a[2], more(n));
    to->first = 0;
    to->last = n;
    fill(to, 0, b, v);
    b = to;
    v = n;
  }
  put(b, b->last++, a + 3);
  a[0] = (u64)b;
  a[1] = v + 1;
}
// Arguments: buffer, view, element, index, words.
hot void replace(u64 *a) {
  Buf *b = (Buf *)a[0];
  u64 v = a[1], e = a[2], i = a[3];
  if (i >= LEN(v)) {
    for (u32 k = KINDS(e), j = 0; j < WORDS(e); j++, k >>= 2) drop_word(a[4 + j], k & 3);
    return;
  }
  if (!unique(b)) {
    Buf *to = new_buf(e, LEN(v));
    to->first = 0;
    to->last = LEN(v);
    fill(to, 0, b, v);
    b = to;
    v = LEN(v);
  }
  drop_items(b, START(v) + i, START(v) + i + 1);
  put(b, START(v) + i, a + 4);
  a[0] = (u64)b;
  a[1] = v;
}

static void reverse(Buf *to, u32 at, Buf *from, u64 v) {
  u64 stride = STRIDE(to->o.desc);
  u8 *t = AT(to, at), *f = AT(from, START(v) + LEN(v));
  for (u64 n = LEN(v); n; n--) {
    f -= stride;
    if (stride == 1) *t = *f;
    else if (stride == 2) *(u16 *)t = *(u16 *)f;
    else if (stride == 4) *(u32 *)t = *(u32 *)f;
    else
      for (u64 i = 0; i < stride; i += 8) *(u64 *)(t + i) = *(u64 *)(f + i);
    t += stride;
  }
}
// Arguments: two lists and the element. The first can be reversed.
static void join(u64 *a, int reversed) {
  Buf *x = (Buf *)a[0], *y = (Buf *)a[2];
  u64 v = a[1], w = a[3], n = LEN(v), m = LEN(w), e = a[4];
  if (!n) {
    drop(&x->o);
    a[0] = a[2];
    a[1] = w;
    return;
  }
  if (!m && !reversed) return drop(&y->o);
  if (n + m > 0xffffffff) fail("error: a list is too long\n");
  if (unique(x)) trim(x, v);
  if (unique(y)) trim(y, w);
  if (!reversed && x->last == START(v) + n && x->cap - x->last >= m) {
    move(AT(x, x->last), AT(y, START(w)), m * STRIDE(e));
    keep_items(x, x->last, x->last + m);
    x->last += m;
    a[1] = v + m;
    return drop(&y->o);
  }
  u32 at;
  Buf *to = y;
  if (y->first == START(w) && y->first >= n) {
    at = y->first -= n;
  } else {
    to = new_buf(e, n + m < 8 ? 16 : n + m + (n + m) / 2);
    at = n > m ? 0 : to->cap - n - m;
    to->first = at;
    to->last = at + n + m;
    fill(to, at + n, y, w);
  }
  if (reversed) reverse(to, at, x, v);
  else move(AT(to, at), AT(x, START(v)), n * STRIDE(e));
  keep_items(to, at, at + n);
  drop(&x->o);
  a[0] = (u64)to;
  a[1] = VIEW(at, n + m);
}
hot void concat(u64 *a) { join(a, 0); }
hot void reverse_onto(u64 *a) { join(a, 1); }

// Naturals. A word below 2^63 is its value. Otherwise its low bits point to
// limbs, and the value is at least 2^63.

typedef struct {
  const u64 *p;
  u64 n;
} Limbs;
static Limbs limbs(const u64 *w) {
  if (*w >> 63) {
    Big *b = (Big *)(*w & ~BIG);
    return (Limbs){b->limb, b->o.desc};
  }
  return (Limbs){w, *w != 0};
}
static Big *new_big(u64 n) {
  Big *b = take(16 + 8 * n);
  b->o = (Obj){1, 0, NATURAL, n};
  return b;
}
static u64 finish(Big *b) {
  u64 size = b->o.desc, n = size;
  while (n && !b->limb[n - 1]) n--;
  if (n < 2 && (!n || b->limb[0] < BIG)) {
    u64 w = n ? b->limb[0] : 0;
    give(b, 16 + 8 * size);
    return w;
  }
  if (class_of(16 + 8 * n) != class_of(16 + 8 * size)) {
    Big *s = new_big(n);
    move(s->limb, b->limb, 8 * n);
    give(b, 16 + 8 * size);
    b = s;
  }
  b->o.desc = n;
  return (u64)b | BIG;
}
hot u64 nat_of(u64 w) {
  if (!(w >> 63)) return w;
  Big *b = new_big(1);
  b->limb[0] = w;
  return (u64)b | BIG;
}
hot u64 nat_low(u64 w) { return w >> 63 ? ((Big *)(w & ~BIG))->limb[0] : w; }

static int order(Limbs a, Limbs b) {
  if (a.n != b.n) return a.n < b.n ? 0 : 2;
  for (u64 i = a.n; i--;)
    if (a.p[i] != b.p[i]) return a.p[i] < b.p[i] ? 0 : 2;
  return 1;
}
hot u64 nat_order(u64 x, u64 y) { return order(limbs(&x), limbs(&y)); }
hot u64 nat_add(u64 x, u64 y) {
  Limbs a = limbs(&x), b = limbs(&y);
  u64 n = a.n > b.n ? a.n : b.n, carry = 0;
  Big *r = new_big(n + 1);
  for (u64 i = 0; i < n; i++) {
    u128 s = (u128)(i < a.n ? a.p[i] : 0) + (i < b.n ? b.p[i] : 0) + carry;
    r->limb[i] = s;
    carry = s >> 64;
  }
  r->limb[n] = carry;
  return finish(r);
}
hot u64 nat_sub(u64 x, u64 y) {
  Limbs a = limbs(&x), b = limbs(&y);
  if (order(a, b) != 2) return 0;
  Big *r = new_big(a.n);
  u64 borrow = 0;
  for (u64 i = 0; i < a.n; i++) {
    u128 s = (u128)a.p[i] - (i < b.n ? b.p[i] : 0) - borrow;
    r->limb[i] = s;
    borrow = s >> 64 != 0;
  }
  return finish(r);
}
hot u64 nat_mul(u64 x, u64 y) {
  Limbs a = limbs(&x), b = limbs(&y);
  if (!a.n || !b.n) return 0;
  Big *r = new_big(a.n + b.n);
  for (u64 i = 0; i < a.n + b.n; i++) r->limb[i] = 0;
  for (u64 i = 0; i < a.n; i++) {
    u64 carry = 0;
    for (u64 j = 0; j < b.n; j++) {
      u128 s = (u128)a.p[i] * b.p[j] + r->limb[i + j] + carry;
      r->limb[i + j] = s;
      carry = s >> 64;
    }
    r->limb[i + b.n] = carry;
  }
  return finish(r);
}
static u64 narrow(u64 hi, u64 lo, u64 d, u64 *rem) {
  u64 q, r;
  __asm__("divq %4" : "=a"(q), "=d"(r) : "0"(lo), "1"(hi), "r"(d));
  *rem = r;
  return q;
}
// Knuth's algorithm D. `quotient` selects the result.
static u64 divide(u64 x, u64 y, int quotient) {
  Limbs a = limbs(&x), b = limbs(&y);
  if (!b.n) return quotient ? 0 : nat_add(x, 0);
  if (order(a, b) == 0) return quotient ? 0 : nat_add(x, 0);
  if (b.n == 1) {
    Big *q = new_big(a.n);
    u64 rem = 0;
    for (u64 i = a.n; i--;) q->limb[i] = narrow(rem, a.p[i], b.p[0], &rem);
    if (quotient) return finish(q);
    give(q, 16 + 8 * a.n);
    return nat_of(rem);
  }
  int s = __builtin_clzl(b.p[b.n - 1]);
  u64 n = b.n, m = a.n - n;
  Big *u = new_big(a.n + 1), *v = new_big(n), *q = new_big(m + 1);
#define HIGH(p, i) (s && (i) ? (p)[(i)-1] >> (64 - s) : 0)
  u->limb[a.n] = HIGH(a.p, a.n);
  for (u64 i = 0; i < a.n; i++) u->limb[i] = a.p[i] << s | HIGH(a.p, i);
  for (u64 i = 0; i < n; i++) v->limb[i] = b.p[i] << s | HIGH(b.p, i);
  for (u64 j = m + 1; j--;) {
    u64 *w = u->limb + j, d = v->limb[n - 1], guess = ~0ul, rem;
    if (w[n] < d) {
      guess = narrow(w[n], w[n - 1], d, &rem);
      while ((u128)guess * v->limb[n - 2] > ((u128)rem << 64 | w[n - 2])) {
        guess--;
        rem += d;
        if (rem < d) break;
      }
    }
    u64 carry = 0, borrow = 0;
    for (u64 i = 0; i < n; i++) {
      u128 p = (u128)guess * v->limb[i] + carry;
      carry = p >> 64;
      u128 t = (u128)w[i] - (u64)p - borrow;
      w[i] = t;
      borrow = t >> 64 != 0;
    }
    u128 t = (u128)w[n] - carry - borrow;
    w[n] = t;
    borrow = t >> 64 != 0;
    while (borrow) {
      guess--;
      u64 c = 0;
      for (u64 i = 0; i < n; i++) {
        u128 z = (u128)w[i] + v->limb[i] + c;
        w[i] = z;
        c = z >> 64;
      }
      w[n] += c;
      borrow = !c;
    }
    q->limb[j] = guess;
  }
  for (u64 i = 0; s && i < n; i++) u->limb[i] = u->limb[i] >> s | u->limb[i + 1] << (64 - s);
  give(v, 16 + 8 * n);
  for (u64 i = n; i <= a.n; i++) u->limb[i] = 0;
  if (quotient) {
    give(u, 16 + 8 * (a.n + 1));
    return finish(q);
  }
  give(q, 16 + 8 * (m + 1));
  return finish(u);
}
hot u64 nat_div(u64 x, u64 y) { return divide(x, y, 1); }
hot u64 nat_rem(u64 x, u64 y) { return divide(x, y, 0); }

static u64 bitwise(u64 x, u64 y, int op) {
  Limbs a = limbs(&x), b = limbs(&y);
  u64 n = a.n > b.n ? a.n : b.n;
  Big *r = new_big(n ? n : 1);
  r->limb[0] = 0;
  for (u64 i = 0; i < n; i++) {
    u64 p = i < a.n ? a.p[i] : 0, q = i < b.n ? b.p[i] : 0;
    r->limb[i] = op == 0 ? (p & q) : op == 1 ? (p | q) : (p ^ q);
  }
  return finish(r);
}
hot u64 nat_and(u64 x, u64 y) { return bitwise(x, y, 0); }
hot u64 nat_or(u64 x, u64 y) { return bitwise(x, y, 1); }
hot u64 nat_xor(u64 x, u64 y) { return bitwise(x, y, 2); }

static void drop_nat(u64 w) { drop_word(w, 2); }
hot u64 nat_pow(u64 x, u64 y) {
  if (y >> 63) {
    if (x < 2) return x;
    fail("error: a number is too large\n");
  }
  if (x == 2) {
    if (y < 63) return 1ul << y;
    Big *r = new_big(y / 64 + 1);
    for (u64 i = 0; i <= y / 64; i++) r->limb[i] = 0;
    r->limb[y / 64] = 1ul << y % 64;
    return finish(r);
  }
  u64 result = 1, base = nat_add(x, 0);
  for (;;) {
    if (y & 1) {
      u64 next = nat_mul(result, base);
      drop_nat(result);
      result = next;
    }
    if (!(y >>= 1)) break;
    u64 next = nat_mul(base, base);
    drop_nat(base);
    base = next;
  }
  drop_nat(base);
  return result;
}

// The host.

hot void argument_count(u64 *a) { a[0] = args[0]; }
hot void argument_byte(u64 *a) {
  const u8 *text = a[0] < args[0] ? (const u8 *)args[1 + a[0]] : (const u8 *)"";
  u64 i = 0;
  while (i < a[1] && text[i]) i++;
  a[0] = text[i];
}
hot void host_exit(u64 *a) {
  for (;;) sys(231, a[0], 0, 0, 0, 0, 0);
}
hot void host_write(u64 *a) {
  Buf *b = (Buf *)a[1];
  a[0] = nat_of(sys(1, a[0], (long)(b->data + START(a[2])), LEN(a[2]), 0, 0, 0));
}
hot void host_poll(u64 *a) {
  struct {
    int fd;
    short events, got;
  } p = {a[0], a[1], 0};
  a[0] = nat_of(sys(7, (long)&p, 1, a[2], 0, 0, 0));
}
// Arguments: descriptor, buffer, view, room, element. Results: list, count.
hot void host_read(u64 *a) {
  Buf *b = (Buf *)a[1];
  u64 v = a[2], n = LEN(v), room = a[3];
  if (unique(b)) trim(b, v);
  if (b->last != START(v) + n || b->cap - b->last < room) {
    Buf *to = new_buf(a[4], n + room > 2 * n ? n + room : 2 * n);
    to->first = 0;
    to->last = n;
    fill(to, 0, b, v);
    b = to;
    v = n;
  }
  long got = sys(0, a[0], (long)(b->data + b->last), room, 0, 0, 0);
  if (got > 0) {
    b->last += got;
    v += got;
  }
  a[0] = (u64)b;
  a[1] = v;
  a[2] = nat_of(got);
}
hot void host_size(u64 *a) {
  u64 stat[18];
  long r = sys(5, a[0], (long)stat, 0, 0, 0, 0);
  a[0] = nat_of(r < 0 ? r : stat[6]);
}
hot void host_open(u64 *a) {
  Buf *b = (Buf *)a[0];
  u8 path[4096];
  u64 n = LEN(a[1]);
  if (n >= sizeof path) {
    a[0] = nat_of(-36l);
    return;
  }
  move(path, b->data + START(a[1]), n);
  path[n] = 0;
  // The flags, the mode, and RESOLVE_BENEATH: a program can't leave the folder
  // that it runs in.
  u64 how[3] = {a[2], a[3], 8};
  a[0] = nat_of(sys(437, -100, (long)path, (long)how, sizeof how, 0, 0));
}
hot void host_control(u64 *a) { a[0] = nat_of(sys(72, a[0], a[1], a[2], 0, 0, 0)); }
hot void host_close(u64 *a) { a[0] = nat_of(sys(3, a[0], 0, 0, 0, 0, 0)); }
// Fill the cell of a top-level value. Its first field says that it is there.
hot void keep(u64 *a) {
  u64 *cell = (u64 *)a[0];
  for (u64 i = 1; i < cell[0] >> 48; i++) cell[2 + i] = a[i];
  cell[2] = 1;
}
