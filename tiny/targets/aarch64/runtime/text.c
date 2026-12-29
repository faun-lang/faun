ROUTINE u64 *number_text(Heap *h, u64 number, u64 exact) {
  u8 buffer[24], *end = buffer + sizeof buffer, *at;
  u64 *scratch = NULL;
  at = exact ? write_number(h, number, &end, &scratch) : write_word(end, number);
  u64 *text = copy_range(h, at, end - at, 1);
  if (scratch) discard(h, scratch);
  return text;
}

ROUTINE u64 print_word(Heap *h, u64 word) {
  u8 buffer[24], *end = buffer + sizeof buffer, *at = write_word(end, word);
  return write_all(h, at, end - at);
}

ROUTINE u64 print_int(Heap *h, u64 number) {
  u64 *scratch = NULL;
  u8 buffer[24], *end = buffer + sizeof buffer, *at = write_number(h, number, &end, &scratch);
  u64 status = write_all(h, at, end - at);
  if (scratch) discard(h, scratch);
  return status;
}

ROUTINE u64 write_bytes(Heap *h, u64 *text) { return write_all(h, (u8 *)(text + 1), *text); }

// Write to standard error, and return the status for the program to exit with.
ROUTINE u64 report_error(Heap *h, u64 *text) { return 1 + write_to(2, (u8 *)(text + 1), *text); }

// Write a double with this many digits after the decimal point, and return where
// it starts. Multiply the significand by 2^e, or by 5^-e and move the decimal
// point.
static u8 *write_fixed(u8 *at, u64 bits, i64 places) {
  u64 significand = bits << 12 >> 12;
  i64 exponent = bits << 1 >> 53, point = places;
  if (exponent == 2047) {
    u64 infinity = 0x7974696e69666e49;  // "Infinity"
    if (significand) {
      *--at = 'N', *--at = 'a', *--at = 'N';
      return at;
    }
    for (int i = 56; i >= 0; i -= 8) *--at = infinity >> i;
  } else {
    // Decimal digits, least significant first
    u8 digits[2048];
    i64 n = 0;
    if (exponent) {
      significand |= 1ULL << 52;
    } else {
      exponent = 1;
    }
    exponent -= 1075;
    do digits[n++] = significand % 10;
    while (significand /= 10);
    u32 factor = exponent < 0 ? 5 : 2;
    if (exponent < 0) exponent = -exponent, point -= exponent;
    for (; exponent; exponent--) {
      u32 carry = 0;
      for (i64 i = 0; i < n; i++) {
        carry += digits[i] * factor;
        digits[i] = carry % 10;
        carry /= 10;
      }
      if (carry) digits[n++] = carry;
    }
    // Drop the digits before `first`. A tie rounds to an even digit.
    i64 first = -point;
    if (first > 0 && first <= n) {
      int up = digits[first - 1] > 5;
      if (digits[first - 1] == 5) {
        up = first < n && digits[first] & 1;
        for (i64 i = 0; i < first - 1; i++) up |= digits[i] != 0;
      }
      for (i64 i = first; up; i++) {
        if (i == n) digits[n++] = 0;
        up = ++digits[i] == 10;
        if (up) digits[i] = 0;
      }
    }
    for (i64 i = 0; first + i < n || i <= places; i++) {
      if (i == places && i) *--at = '.';
      i64 digit = first + i;
      *--at = '0' + (digit >= 0 && digit < n ? digits[digit] : 0);
    }
  }
  if (bits >> 63) *--at = '-';
  return at;
}

ROUTINE u64 print_fixed(Heap *h, u64 bits, i64 places) {
  u8 buffer[2048], *end = buffer + sizeof buffer, *at = write_fixed(end, bits, places);
  return write_all(h, at, end - at);
}

ROUTINE u64 *fixed_text(Heap *h, u64 bits, i64 places) {
  u8 buffer[2048], *end = buffer + sizeof buffer, *at = write_fixed(end, bits, places);
  return copy_range(h, at, end - at, 1);
}

// -0 is below +0, and every NaN is equal and above the rest. Compiled code has
// already compared other numbers. Returns an order plus 1.
ROUTINE u64 compare_f64(Heap *h, u64 a, u64 b) {
  int nan_a = a << 1 > 2047ULL << 53, nan_b = b << 1 > 2047ULL << 53;
  if (nan_a || nan_b) return nan_a - nan_b + 1;
  return a == b ? 1 : (i64)a < 0 ? 0 : 2;
}

// Truncate a double. NaN, infinities and what isn't a natural give the default.
ROUTINE u64 integer_part(Heap *h, u64 bits, u64 fallback, u64 is_natural) {
  i64 exponent = (i64)(bits << 1 >> 53) - 1023;
  if (exponent == 1024) return fallback;
  if (exponent < 0) return 0;
  if ((i64)bits < 0 && is_natural) return fallback;
  if (exponent < 61) return (i64)double_of(bits);
  i64 significand = (bits << 12 >> 12) | 1ULL << 52;
  return exact_shl(h, (i64)bits < 0 ? -significand : significand, exponent - 52);
}

// An argument of the process, which can start with a plus.
ROUTINE u64 arg_nat(Heap *h, u64 index, u64 fallback) {
  if (index >= h->argc) return fallback;
  const u8 *text = (const u8 *)h->argv[index];
  if (*text == '+') text++;
  u64 length = 0, number = 0;
  do {
    u64 digit = (u64)text[length] - '0';
    if (digit > 9) return fallback;
    number = number * 10 + digit;
  } while (text[++length]);
  return length > 18 ? parse_digits(h, text, length) : number;
}

static inline u8 *bytes_of(u64 *text) { return (u8 *)(text + 1); }

ROUTINE u64 *from_ascii(Heap *h, u64 *text, u64 *fallback) {
  for (u64 i = 0; i < *text; i++) {
    if (bytes_of(text)[i] >= 128) { text = fallback; break; }
  }
  hold(h, text);
  return text;
}

ROUTINE u64 *hex_text(Heap *h, u64 *bytes) {
  u64 *text = array(h, 2 * *bytes, 1);
  for (u64 i = 0; i < *text; i++) {
    u8 digit = bytes_of(bytes)[i / 2] >> (i & 1 ? 0 : 4) & 15;
    bytes_of(text)[i] = digit + (digit < 10 ? '0' : 'a' - 10);
  }
  return text;
}

// Split from left to right. Keep empty parts, including the last.
ROUTINE u64 *split_text(Heap *h, u64 *text, u64 *separator) {
  u64 n = *text, m = *separator, *parts = array(h, n + 1, 8);
  *parts = 0;
  for (u64 start = 0, at = 0;; at++) {
    int more = m && at + m <= n;
    if (more) {
      u64 i = 0;
      while (i < m && bytes_of(text)[at + i] == bytes_of(separator)[i]) i++;
      if (i < m) continue;
    } else {
      at = n;
    }
    u64 *part = copy_range(h, bytes_of(text) + start, at - start, 1);
    parts[++*parts] = (u64)part;
    if (!more) return parts;
    start = at + m;
    at = start - 1;
  }
}

// What a program keeps while it reads its input. This is a list that is large
// enough. `read_all` replaces its length, which is above these, with BYTES,
// TRY_BYTES to return -1 instead of exiting on an error, or TEXT for UTF-8.
enum { BYTES, TRY_BYTES, TEXT };
typedef struct {
  u64 mode, next, end;
  u8 bytes[8192];
  u64 file;  // zero for standard input
} Input;

ROUTINE u64 open_read(Heap *h, u64 *path, Input *input) {
  if (*path >= sizeof input->bytes) return 0;
  for (u64 i = 0; i < *path; i++) {
    if (!bytes_of(path)[i]) return 0;
    input->bytes[i] = bytes_of(path)[i];
  }
  input->bytes[*path] = 0;
  input->file = open_input(input->bytes);
  return (i64)input->file >= 0;
}

ROUTINE u64 close_read(Heap *h, Input *input) {
  u64 file = input->file;
  input->file = -1;
  return !call(CLOSE, file, 0, 0, 0);
}

// The number of bytes in the UTF-8 character at the start, or 0.
static inline u64 character(const u8 *text, u64 left) {
  u64 first = text[0], second = left > 1 ? text[1] : 0;
  if (first < 0x80) return 1;
  if (first < 0xc2 || first > 0xf4) return 0;
  if (first == 0xe0 && second < 0xa0) return 0;   // also written with 2 bytes
  if (first == 0xed && second >= 0xa0) return 0;  // half of a pair
  if (first == 0xf0 && second < 0x90) return 0;   // also written with 3 bytes
  if (first == 0xf4 && second >= 0x90) return 0;  // above U+10FFFF
  u64 size = first < 0xe0 ? 2 : first < 0xf0 ? 3 : 4;
  if (size > left) return 0;
  for (u64 i = 1; i < size; i++) {
    if (text[i] >> 6 != 2) return 0;
  }
  return size;
}

static u64 utf8(Heap *h, u64 *text) {
  for (u64 i = 0; i < *text;) {
    u64 size = character(bytes_of(text) + i, *text - i);
    if (!size) {
      discard(h, text);
      return -1;
    }
    i += size;
  }
  return (u64)text;
}

ROUTINE u64 arg_text(Heap *h, u64 index) {
  if (index >= h->argc) return -1;
  const char *text = h->argv[index];
  u64 length = 0;
  while (text[length]) length++;
  return utf8(h, copy_range(h, text, length, 1));
}

// Returns 0 at the end of the input and -1 for a line that isn't UTF-8.
ROUTINE u64 read_line(Heap *h, Input *input) {
  u64 *line = array(h, 0, 1);
  while (1) {
    if (input->next == input->end) {
      flush(h);  // Reading can wait, so the output so far has to be there.
      i64 n = read_input(input->file, input->bytes, sizeof input->bytes);
      if (n < 0 && input->mode == BYTES) failed();
      if (n < 0) goto error;
      if (n == 0) {
        if (input->mode < TEXT) return (u64)line;
        if (input->mode > TEXT && !*line) {
          discard(h, line);
          return 0;
        }
        break;
      }
      input->next = 0;
      input->end = n;
    }
    // Add the bytes before the end of the line, or all of them.
    u64 start = input->next, end = input->end, size = *line;
    if (input->mode > TEXT) {
      for (end = start; end < input->end && input->bytes[end] != '\n';) end++;
    }
    line = grow(h, line, end - start, 0, 1);
    copy(bytes_of(line) + size, input->bytes + start, end - start);
    input->next = end;
    if (end < input->end) {
      input->next++;
      if (*line && bytes_of(line)[*line - 1] == '\r') --*line;
      break;
    }
  }
  return utf8(h, line);
error:
  discard(h, line);
  return -1;
}

ROUTINE u64 read_all(Heap *h, Input *input, u64 mode) {
  input->mode = mode;
  return read_line(h, input);
}
