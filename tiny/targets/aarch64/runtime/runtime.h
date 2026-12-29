// Shared by the parts of the runtime, which runtime.c puts together. It's plain
// C without a library, built once for each system.
//
// The first argument of each routine is the heap, which compiled code keeps in
// x28. The program's stack ends where it starts. Everything else is a 64-bit
// word. A list points to its length, and its items follow. The word before holds
// the previous allocation, and the one before that the size in bytes. Routines
// for lists of any type take the bytes per item as their last argument.
typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef long long i64;
typedef unsigned __int128 u128;

// Without this, code that rarely runs goes elsewhere.
#pragma clang section text = ".text"

#define NULL ((void *)0)
#define HEADER 2        // words before the length of a list
#define SMALL_MAX 4096  // larger allocations have their own pages

// Compiled code calls these, through the table in runtime.c. Those that return
// nothing useful are void.
#define ROUTINE static __attribute__((used))
// These also keep x9 to x15, like Host::Cell and the others in emit.rs.
#define QUICK static __attribute__((used, preserve_most))
#define COLD static __attribute__((noinline))

typedef struct Heap {
  // The next free cell of each size in words, and the end of those that
  // follow it. Compiled code takes cells from here.
  struct {
    u64 next, end;
  } cells[512];
  // Compiled code reads the next two, and sets the third.
  u64 argc;
  u64 live;  // counted nodes in use
  u64 views;  // whether a list can lose its start in place
  char **argv;
  u64 *free;                       // counted nodes to reuse
  u64 *slots[SMALL_MAX / 32 + 1];  // free records and lists by size in words
  u64 *recent;                     // the last list or record allocated
  u64 *large;                      // free large allocations, all of one size
  u64 *frozen;                     // the last allocation that a constant has
  u64 *cursor, *limit;             // room for nodes and large numbers
  u64 *pages;                      // the next free page for small allocations
  i64 budget;                      // pages to allocate before the next collection
  u64 chunks;                      // how many chunks of cells are in use
  u64 empty;                       // no chunk before this one is empty
  u64 constants;                   // how many have a result
  u64 total;                       // bytes of lists and records allocated so far
  u64 traced;                      // a previous loop can have left allocations behind
} Heap;

#define GLOBALS (1 << 14)  // the results of constants
_Static_assert(__builtin_offsetof(Heap, argc) == 1 << 13, "ARGC in runtime.rs");
_Static_assert(sizeof(Heap) <= GLOBALS, "the heap's state fits");

ROUTINE __attribute__((noreturn)) void exit_program(Heap *h, u64 status);
COLD __attribute__((noreturn)) void failed(void) { exit_program(NULL, 1); }

// The compiler doesn't use vectors by itself, because it could need constants
// for them outside the code.
typedef u64 Words4 __attribute__((vector_size(32), aligned(1)));

// Copy a number of bytes. The two ranges can't overlap.
static inline void copy(void *to, const void *from, u64 n) {
  u8 *a = to;
  const u8 *b = from;
  for (; n >= 32; n -= 32, a += 32, b += 32) *(Words4 *)a = *(const Words4 *)b;
  for (; n >= 8; n -= 8, a += 8, b += 8) *(u64 *)a = *(const u64 *)b;
  while (n--) *a++ = *b++;
}
static inline void fill(u64 *to, u64 value, u64 n) {
  Words4 values = {value, value, value, value};
  for (; n >= 4; n -= 4, to += 4) *(Words4 *)to = values;
  while (n--) *to++ = value;
}
