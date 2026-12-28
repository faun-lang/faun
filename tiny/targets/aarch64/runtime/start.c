// Compiled code calls this first. It returns the heap, and the program then
// moves to a stack that can grow to 128 MB.
#define STACK (1ULL << 27)

#ifdef MACOS
ROUTINE Heap *start(u64 argc, char **argv) {
#else
ROUTINE Heap *start(u64 *arguments) {
  u64 argc = arguments[0];
  char **argv = (char **)(arguments + 1);
#endif
  u8 *stack = map(STACK + END, NORESERVE);
  call(MPROTECT, (u64)stack, PAGE, 0, 0);
  Heap *h = (Heap *)(stack + STACK);
  h->argc = argc;
  h->argv = argv;
  h->pages = at(h, SMALL);
  h->budget = LEAST + UNTIL_CELLS;
  return h;
}
