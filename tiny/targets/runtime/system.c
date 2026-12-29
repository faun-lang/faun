// System calls. A failed one returns a negative number.
#ifdef MACOS
#define EXIT 1
#define READ 3
#define WRITE 4
#define CLOSE 6
#define AGAIN -35
#define MUNMAP 73
#define MPROTECT 74
#define MMAP 197
#define NUMBER "x16"
#define CALL "svc #0x80\n csneg x0, x0, x0, cc"
#define ANONYMOUS 0x1002
#define NORESERVE 0x40
#define PAGE 16384
#else
#ifdef __x86_64__
#define EXIT 231
#define READ 0
#define WRITE 1
#define CLOSE 3
#define MMAP 9
#define MPROTECT 10
#define MUNMAP 11
#else
#define EXIT 94
#define CLOSE 57
#define READ 63
#define WRITE 64
#define MUNMAP 215
#define MPROTECT 226
#define MMAP 222
#define NUMBER "x8"
#define CALL "svc #0"
#endif
#define AGAIN -11
#define ANONYMOUS 0x22
#define NORESERVE 0x4000
#define PAGE 4096
#endif
#define INTERRUPTED -4

static inline i64 call(u64 number, u64 a, u64 b, u64 c, u64 d) {
#ifdef __x86_64__
  register u64 fourth __asm__("r10") = d;
  register u64 file __asm__("r8") = -1;
  register u64 offset __asm__("r9") = 0;
  __asm__ volatile("syscall"
                   : "+a"(number)
                   : "D"(a), "S"(b), "d"(c), "r"(fourth), "r"(file), "r"(offset)
                   : "rcx", "r11", "cc", "memory");
  return number;
#else
  register u64 n __asm__(NUMBER) = number;
  register u64 x0 __asm__("x0") = a;
  register u64 x1 __asm__("x1") = b;
  register u64 x2 __asm__("x2") = c;
  register u64 x3 __asm__("x3") = d;
  register u64 x4 __asm__("x4") = number == MMAP ? -1 : 0;  // the file and the offset of a mapping
  register u64 x5 __asm__("x5") = 0;
  __asm__ volatile(CALL
                   : "+r"(x0), "+r"(x1)
                   : "r"(n), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
                   : "x17", "cc", "memory");
  return x0;
#endif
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

COLD u64 write_to(u64 file, const u8 *bytes, u64 size) {
  while (size) {
    i64 n = call(WRITE, file, (u64)bytes, size, 0);
    if (n == INTERRUPTED) continue;
    if (n <= 0) return 1;
    bytes += n;
    size -= n;
  }
  return 0;
}

ROUTINE u64 flush(Heap *h) {
  u64 size = h->printed;
  h->printed = 0;
  if (write_to(1, (u8 *)h + OUTPUT, size)) failed();
  return 0;
}

// Add bytes to the output.
COLD u64 write_all(Heap *h, const u8 *bytes, u64 size) {
  if (size > OUTPUT_MAX - h->printed) flush(h);
  if (size > OUTPUT_MAX) {
    if (write_to(1, bytes, size)) failed();
    return 0;
  }
  copy((u8 *)h + OUTPUT + h->printed, bytes, size);
  h->printed += size;
  return 0;
}

#ifdef MACOS
// Older kernels ignore O_RESOLVE_BENEATH. It first worked in Darwin 24.4.
static int resolves_beneath(void) {
  u32 name[2] = {1, 2};  // CTL_KERN, KERN_OSRELEASE
  u8 release[64];
  u64 size = sizeof release;
  if (call(202, (u64)name, 2, (u64)release, (u64)&size)) return 0;
  if (size < 5 || release[2] != '.') return 0;
  u64 major = (release[0] - '0') * 10 + release[1] - '0';
  return major > 24 || (major == 24 && (release[3] >= '4' || (release[4] >= '0' && release[4] <= '9')));
}
#endif

static i64 open_input(u8 *path) {
  i64 file;
#ifdef MACOS
  if (*path == '/' || !resolves_beneath()) return -1;
  // Like path in calls.fn, count the components before following links.
  u64 depth = 0;
  for (u8 *start = path; *start;) {
    u8 *end = start;
    while (*end && *end != '/') end++;
    if (end - start == 2 && start[0] == '.' && start[1] == '.') {
      if (!depth) return -1;
      depth--;
    } else if (end != start && (end - start != 1 || *start != '.')) depth++;
    start = end + (*end != 0);
  }
#else
  // Write the three words directly to avoid a separate constant section.
  volatile u64 how[3];
  how[0] = 0x80000;  // O_CLOEXEC
  how[1] = 0;
  how[2] = 8;        // RESOLVE_BENEATH
#endif
  for (u64 i = 0; i < 9; i++) {
#ifdef MACOS
    file = call(5, (u64)path, 0x1001000, 0, 0);  // O_CLOEXEC | O_RESOLVE_BENEATH
#else
    file = call(437, -100, (u64)path, (u64)how, sizeof how);  // openat2(AT_FDCWD, ...)
#endif
    if (file != INTERRUPTED && file != AGAIN) break;
  }
  return file;
}

static i64 read_input(u64 file, void *to, u64 size) {
  i64 n;
  do n = call(READ, file, (u64)to, size, 0);
  while (n == INTERRUPTED);
  return n;
}
