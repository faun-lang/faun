// Integers of any size. A small number is a machine word in -2^61..2^61. Any
// other is the address of its digits plus a tag that holds the sign. The digits
// are a count and that many words, least significant first and with no leading
// zeros. They stay until the program ends.
#define POSITIVE (4ULL << 60)
#define NEGATIVE (9ULL << 60)
#define LIMIT (1ULL << 61)
#define SMALL_NUMBER(n) ((u64)(n) + LIMIT < 2 * LIMIT)

typedef struct {
  u64 *digits;  // with their count first
  u64 negative;
  u64 small[2];
} Number;

static inline u64 count(const Number *n) { return n->digits[0]; }

static inline void unpack(Number *n, u64 word) {
  n->negative = word >> 63;
  if (SMALL_NUMBER(word)) {
    n->small[1] = n->negative ? -word : word;
    n->small[0] = word != 0;
    n->digits = n->small;
  } else {
    n->digits = (u64 *)(word << 16 >> 16);
  }
}

static u64 seal(u64 *digits, u64 negative) {
  u64 n = *digits;
  while (n && !digits[n]) n--;
  *digits = n;
  if (!n) return 0;
  // The range includes -2^61 but not 2^61.
  if (n == 1 && digits[1] - (negative != 0) < LIMIT) return negative ? -digits[1] : digits[1];
  return (negative ? NEGATIVE : POSITIVE) + (u64)digits;
}

// Seal the last allocation and free what the number doesn't need.
static u64 finish(Heap *h, u64 *digits, u64 negative) {
  u64 result = seal(digits, negative);
  h->cursor = SMALL_NUMBER(result) ? digits : digits + *digits + 1;
  return result;
}

static u64 *zeros(Heap *h, u64 n) {
  u64 *digits = words(h, n);
  fill(digits + 1, 0, n);
  return digits;
}

static int compare_digits(const u64 *a, const u64 *b) {
  if (*a != *b) return *a < *b ? -1 : 1;
  for (u64 i = *a; i; i--) {
    if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
  }
  return 0;
}

// Digit `i` of the shorter operand, or 0 past its end.
static inline u64 digit(const u64 *digits, u64 i) { return i <= *digits ? digits[i] : 0; }

static u64 add(Heap *h, const Number *a, const Number *b, u64 negative_b) {
  const u64 *x = a->digits, *y = b->digits;
  u64 negative = a->negative;
  if (negative == negative_b) {
    if (*x < *y) x = b->digits, y = a->digits;
    u64 n = *x, *sum = words(h, n + 1);
    unsigned long long carry = 0;
    for (u64 i = 1; i <= n; i++) sum[i] = __builtin_addcll(x[i], digit(y, i), carry, &carry);
    sum[n + 1] = carry;
    return finish(h, sum, negative);
  }
  int order = compare_digits(x, y);
  if (!order) return 0;
  if (order < 0) x = b->digits, y = a->digits, negative = negative_b;
  u64 n = *x, *difference = words(h, n);
  unsigned long long borrow = 0;
  for (u64 i = 1; i <= n; i++) {
    difference[i] = __builtin_subcll(x[i], digit(y, i), borrow, &borrow);
  }
  return finish(h, difference, negative);
}

#define OPERANDS \
  Number a, b;   \
  unpack(&a, left), unpack(&b, right)

ROUTINE u64 exact_add(Heap *h, u64 left, u64 right) {
  OPERANDS;
  return add(h, &a, &b, b.negative);
}

ROUTINE u64 exact_sub(Heap *h, u64 left, u64 right) {
  OPERANDS;
  return add(h, &a, &b, !b.negative);
}

ROUTINE u64 natural_sub(Heap *h, u64 left, u64 right) {
  u64 result = exact_sub(h, left, right);
  return (i64)result < 0 ? 0 : result;
}

// Returns an order plus 1: 0, 1 or 2.
ROUTINE u64 exact_compare(Heap *h, u64 left, u64 right) {
  OPERANDS;
  if (a.negative != b.negative) return a.negative ? 0 : 2;
  int order = compare_digits(a.digits, b.digits);
  return (a.negative ? -order : order) + 1;
}

ROUTINE u64 exact_mul(Heap *h, u64 left, u64 right) {
  OPERANDS;
  u64 n = count(&a), m = count(&b);
  if (!n || !m) return 0;
  u64 *product = zeros(h, n + m);
  for (u64 i = 1; i <= n; i++) {
    u64 x = a.digits[i], carry = 0;
    for (u64 j = 1; j <= m; j++) {
      u128 sum = (u128)x * b.digits[j] + product[i + j - 1] + carry;
      product[i + j - 1] = sum;
      carry = sum >> 64;
    }
    product[i + m] = carry;
  }
  return finish(h, product, a.negative ^ b.negative);
}

// 128 bits by 64, where the quotient fits. A 32-bit digit at a time, with the
// highest bit of the divisor set.
static u64 divide_two(u64 high, u64 low, u64 by, u64 *rest) {
  u64 result = 0, top = by >> 32, bottom = (u32)by;
  for (int part = 1; part >= 0; part--) {
    u64 next = part ? low >> 32 : (u32)low;
    u64 q = high / top, r = high % top;
    while (q >> 32 || q * bottom > (r << 32 | next)) {
      q--;
      r += top;
      if (r >> 32) break;
    }
    high = (high << 32 | next) - q * by;
    result = result << 32 | q;
  }
  *rest = high;
  return result;
}

// Write the digits shifted up by less than 64 bits, and one more digit.
static void shift_digits(u64 *to, const u64 *from, u64 n, u64 bits) {
  u64 below = 0;
  for (u64 i = 1; i <= n; i++) {
    to[i] = from[i] << bits | below;
    below = bits ? from[i] >> (64 - bits) : 0;
  }
  to[n + 1] = below;
}

static void unshift_digits(u64 *to, const u64 *from, u64 n, u64 bits) {
  for (u64 i = 1; i <= n; i++) {
    u64 above = bits && i < n ? from[i + 1] << (64 - bits) : 0;
    to[i] = from[i] >> bits | above;
  }
}

// Divide the first n + 1 digits of `rest` by the n of `by`, which leaves the
// remainder in `rest`. Knuth's algorithm D: with the highest bit of the divisor
// set, an estimate from its two highest digits is at most one too large.
static void long_division(u64 *quotient, u64 *rest, u64 length, const u64 *by) {
  u64 n = *by, top = by[n];
  for (u64 i = length - n + 1; i; i--) {
    u64 *at = rest + i - 1, high = at[n + 1], q, r;
    if (high >= top) {
      q = -1;
      r = at[n] + top;
      if (r < top) goto subtract;
    } else {
      q = divide_two(high, at[n], top, &r);
    }
    while (n > 1 && (u128)q * by[n - 1] > ((u128)r << 64 | at[n - 1])) {
      q--;
      r += top;
      if (r < top) break;
    }
  subtract:;
    u64 carry = 0;
    unsigned long long borrow = 0;
    for (u64 j = 1; j <= n; j++) {
      u128 product = (u128)q * by[j] + carry;
      carry = product >> 64;
      at[j] = __builtin_subcll(at[j], product, borrow, &borrow);
    }
    at[n + 1] = __builtin_subcll(at[n + 1], carry, borrow, &borrow);
    if (borrow) {
      q--;
      unsigned long long carried = 0;
      for (u64 j = 1; j <= n; j++) at[j] = __builtin_addcll(at[j], by[j], carried, &carried);
      at[n + 1] += carried;
    }
    quotient[i] = q;
  }
}

typedef struct {
  u64 quotient, rest;
} Division;

// The remainder is never negative. Dividing by zero gives zero and leaves the
// dividend.
ROUTINE Division exact_div(Heap *h, u64 left, u64 right) {
  OPERANDS;
  u64 n = count(&a), m = count(&b);
  if (!m) return (Division){0, left};
  reserve(h, 2 * (n + m + 4));  // Keep all of these in one block.
  // Rounding the quotient away from zero can add a digit.
  u64 length = n < m ? 1 : n - m + 2;
  u64 *quotient = zeros(h, length), *rest = zeros(h, n + m + 1);
  if (n < m) {
    copy(rest + 1, a.digits + 1, 8 * n);
  } else {
    u64 *by = words(h, m + 1), bits = __builtin_clzll(b.digits[m]);
    shift_digits(by, b.digits, m, bits);
    *by = m;
    shift_digits(rest, a.digits, n, bits);
    long_division(quotient, rest, n, by);
    unshift_digits(rest, rest, m, bits);
    fill(rest + m + 1, 0, n + 1);
  }
  if (a.negative) {
    u64 any = 0;
    for (u64 i = 1; i <= m; i++) any |= rest[i];
    if (any) {
      for (u64 i = 1; !++quotient[i]; i++) {
      }
      unsigned long long borrow = 0;
      for (u64 i = 1; i <= m; i++) {
        rest[i] = __builtin_subcll(b.digits[i], rest[i], borrow, &borrow);
      }
    }
  }
  Division result = {seal(quotient, a.negative ^ b.negative), finish(h, rest, 0)};
  // With a small quotient and remainder, nothing is left to keep.
  if (SMALL_NUMBER(result.quotient) && SMALL_NUMBER(result.rest)) h->cursor = quotient;
  return result;
}

ROUTINE u64 exact_rem(Heap *h, u64 left, u64 right) { return exact_div(h, left, right).rest; }

// Naturals. Unlike above, one of the operands isn't small.
#define BITWISE(name, operator)                                   \
  ROUTINE u64 name(Heap *h, u64 left, u64 right) {                \
    OPERANDS;                                                     \
    u64 n = count(&a) > count(&b) ? count(&a) : count(&b);        \
    u64 *result = words(h, n);                                    \
    for (u64 i = 1; i <= n; i++) {                                \
      result[i] = digit(a.digits, i) operator digit(b.digits, i); \
    }                                                             \
    return finish(h, result, 0);                                  \
  }
BITWISE(exact_and, &)
BITWISE(exact_or, |)
BITWISE(exact_xor, ^)

ROUTINE u64 exact_shl(Heap *h, u64 left, u64 amount) {
  if (!left) return 0;
  if (amount >> 45) failed();
  if (SMALL_NUMBER(left) && amount < 61) {
    u64 result = left << amount;
    if (SMALL_NUMBER(result) && (i64)result >> amount == (i64)left) return result;
  }
  Number a;
  unpack(&a, left);
  u64 n = count(&a), skip = amount / 64, *result = words(h, n + skip + 1);
  fill(result + 1, 0, skip);
  shift_digits(result + skip, a.digits, n, amount % 64);
  *result = n + skip + 1;
  return finish(h, result, a.negative);
}

ROUTINE u64 exact_shr(Heap *h, u64 left, u64 amount) {
  if (SMALL_NUMBER(left)) return amount < 64 ? left >> amount : 0;
  Number a;
  unpack(&a, left);
  u64 n = count(&a), skip = amount / 64;
  if (n <= skip) return 0;
  u64 *result = words(h, n - skip);
  unshift_digits(result, a.digits + skip, n - skip, amount % 64);
  return finish(h, result, 0);
}

ROUTINE u64 low_word(Heap *h, u64 number) {
  Number a;
  unpack(&a, number);
  return a.negative ? -a.digits[1] : a.digits[1];
}

static u64 natural(Heap *h, u64 word) {
  if (word < LIMIT) return word;
  u64 *digits = words(h, 1);
  digits[1] = word;
  return POSITIVE + (u64)digits;
}
ROUTINE u64 word_natural(Heap *h, u64 word) { return natural(h, word); }

static inline u64 bits_of(double value) {
  union {
    double value;
    u64 bits;
  } u = {value};
  return u.bits;
}

static inline double double_of(u64 bits) {
  union {
    u64 bits;
    double value;
  } u = {bits};
  return u.value;
}

ROUTINE u64 round_word(Heap *h, u64 word) {
#ifdef __x86_64__
  // SSE2 converts a signed word. Halve a larger one with a sticky bit
  // to keep rounding exact and avoid a separate table of constants.
  if ((i64)word < 0) return bits_of(2.0 * (i64)((word >> 1) | (word & 1)));
  return bits_of((i64)word);
#else
  return bits_of(word);
#endif
}

// Clear the fraction, counting a partial unit for negative values.
ROUTINE u64 floor(Heap *h, u64 bits) {
  u64 exponent = (bits >> 52) & 2047;
  if (exponent >= 1075 || !(bits << 1)) return bits;
  if (exponent < 1023) return bits >> 63 ? 0xbff0000000000000ULL : 0;
  u64 unit = 1ULL << (1075 - exponent);
  if (bits >> 63) bits += unit - 1;
  return bits & -unit;
}

// Round the highest 64 bits with a sticky low bit, then adjust the exponent.
ROUTINE u64 exact_double(Heap *h, u64 number) {
  Number a;
  unpack(&a, number);
  u64 n = count(&a);
  if (!n) return 0;
  u64 sign = a.negative << 63, bits = __builtin_clzll(a.digits[n]);
  if (n == 1) return sign | round_word(h, a.digits[1]);
  u64 high = a.digits[n] << bits | (bits ? a.digits[n - 1] >> (64 - bits) : 0);
  u64 below = a.digits[n - 1] << bits;
  for (u64 i = n - 2; i; i--) below |= a.digits[i];
  u64 result = round_word(h, high | (below != 0)), exponent = 64 * (n - 1) - bits;
  if ((result >> 52) + exponent >= 2047) return sign | 2047ULL << 52;
  return sign | (result + (exponent << 52));
}

// Decimal digits, most significant first.
static u64 parse_digits(Heap *h, const u8 *text, u64 length) {
  u64 *digits = words(h, length / 16 + 1), n = 0;
  for (u64 i = 0; i < length; i++) {
    u64 carry = text[i] - '0';
    for (u64 j = 1; j <= n; j++) {
      u128 sum = (u128)digits[j] * 10 + carry;
      digits[j] = sum;
      carry = sum >> 64;
    }
    if (carry) digits[++n] = carry;
  }
  *digits = n;
  return finish(h, digits, 0);
}

static u8 *write_word(u8 *end, u64 word) {
  do *--end = '0' + word % 10;
  while (word /= 10);
  return end;
}

// Big numbers need room for the quotient and up to 20 bytes per word.
// Keep that buffer until the caller has copied or printed the digits.
static u8 *write_number(Heap *h, u64 number, u8 **end, u64 **scratch) {
  Number a;
  unpack(&a, number);
  if (count(&a) <= 1) {
    u8 *at = write_word(*end, a.digits[1]);
    if (a.negative) *--at = '-';
    return at;
  }
  const u64 chunk = 10000000000000000000ULL;  // 10^19, whose highest bit is set
  u64 n = count(&a);
  u64 *digits = *scratch = array(h, 4 * n, 8);
  copy(digits + 1, a.digits + 1, 8 * n);
  u8 *at = *end = (u8 *)(digits + 4 * n + 1);
  while (1) {
    u64 rest = 0;
    for (u64 i = n; i; i--) digits[i] = divide_two(rest, digits[i], chunk, &rest);
    if (!digits[n]) n--;
    if (!n) {
      at = write_word(at, rest);
      break;
    }
    for (int i = 0; i < 19; i++, rest /= 10) *--at = '0' + rest % 10;
  }
  if (a.negative) *--at = '-';
  return at;
}
