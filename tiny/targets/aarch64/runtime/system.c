// System calls. A failed one returns a negative number.
#ifdef MACOS
#define EXIT 1
#define READ 3
#define WRITE 4
#define MUNMAP 73
#define MPROTECT 74
#define MMAP 197
#define NUMBER "x16"
#define CALL "svc #0x80\n csneg x0, x0, x0, cc"
#define ANONYMOUS 0x1002
#define NORESERVE 0x40
#define PAGE 16384
#else
#define EXIT 94
#define READ 63
#define WRITE 64
#define MUNMAP 215
#define MPROTECT 226
#define MMAP 222
#define MADVISE 233
#define NUMBER "x8"
#define CALL "svc #0"
#define ANONYMOUS 0x22
#define NORESERVE 0x4000
#define PAGE 4096
#endif
#define INTERRUPTED -4

static inline i64 call(u64 number, u64 a, u64 b, u64 c, u64 d) {
  register u64 n __asm__(NUMBER) = number;
  register u64 x0 __asm__("x0") = a;
  register u64 x1 __asm__("x1") = b;
  register u64 x2 __asm__("x2") = c;
  register u64 x3 __asm__("x3") = d;
  register u64 x4 __asm__("x4") = -1;  // the file and the offset of a mapping
  register u64 x5 __asm__("x5") = 0;
  __asm__ volatile(CALL
                   : "+r"(x0), "+r"(x1)
                   : "r"(n), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
                   : "x17", "cc", "memory");
  return x0;
}

ROUTINE void exit_program(Heap *h, u64 status) {
  call(EXIT, status, 0, 0, 0);
  __builtin_trap();
}

// Fresh pages of zeros. The size is a multiple of PAGE.
static void *map(u64 size, u64 flags) {
  i64 at = call(MMAP, 0, size, 3, ANONYMOUS | flags);
  if (at < 0) failed();
  return (void *)at;
}

static inline void unmap(void *at, u64 size) { call(MUNMAP, (u64)at, size, 0, 0); }

// Get the memory behind some pages at once instead of at their first use.
static inline void populate(void *at, u64 size) {
#ifdef MADVISE
  call(MADVISE, (u64)at, size, 23, 0);  // MADV_POPULATE_WRITE, optional
#endif
}

COLD u64 write_all(const u8 *bytes, u64 size) {
  while (size) {
    i64 n = call(WRITE, 1, (u64)bytes, size, 0);
    if (n == INTERRUPTED) continue;
    if (n <= 0) failed();
    bytes += n;
    size -= n;
  }
  return 0;
}

static i64 read_input(void *to, u64 size) {
  i64 n;
  do n = call(READ, 0, (u64)to, size, 0);
  while (n == INTERRUPTED);
  return n;
}
