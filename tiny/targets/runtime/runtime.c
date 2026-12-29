#include "runtime.h"
// Each part can use those before it.
#include "system.c"
#include "heap.c"
#include "big.c"
#include "lists.c"
#include "text.c"
#include "start.c"

// Where each routine starts, first those of `Host` in ssa.rs and then those of
// `Own` in runtime.rs. Compiled code doesn't call the ones that are 0. This
// comes before all the code.
#define ENTRY(name) ".4byte " #name " - table\n"
#define NONE(name) ".4byte 0\n"
__asm__(
  ".text\ntable:\n"
  ENTRY(equal_words)
  ENTRY(arg_nat) ENTRY(print_word) ENTRY(print_int)
  ENTRY(print_fixed) NONE(unsigned_div) ENTRY(repeat_word)
  ENTRY(flatten) ENTRY(write_bytes) ENTRY(flush)
  ENTRY(new_array) ENTRY(cons) ENTRY(concat) ENTRY(suffix) ENTRY(swap)
  ENTRY(append) ENTRY(round_word) ENTRY(integer_part) ENTRY(record)
  ENTRY(set_word) ENTRY(from_ascii) ENTRY(number_text) ENTRY(fixed_text)
  ENTRY(split_text) ENTRY(read_line) ENTRY(read_all) ENTRY(hex_text) NONE(rotate_right)
  ENTRY(sublist) ENTRY(freeze) ENTRY(compare_f64) ENTRY(floor) ENTRY(sort)
  ENTRY(extend)
  ENTRY(equal_numbers)
  ENTRY(share_items)
  ENTRY(sort_numbers) ENTRY(hold) ENTRY(drop) ENTRY(manage) ENTRY(take_item)
  ENTRY(private) ENTRY(arg_text) ENTRY(open_read) ENTRY(close_read) ENTRY(report_error)

  ENTRY(exact_add) ENTRY(exact_sub) ENTRY(natural_sub) ENTRY(exact_mul)
  ENTRY(exact_div) ENTRY(exact_rem) ENTRY(exact_and) ENTRY(exact_or)
  ENTRY(exact_xor) ENTRY(exact_shl) ENTRY(exact_shr) ENTRY(exact_compare)
  ENTRY(low_word) ENTRY(word_natural) ENTRY(exact_double) ENTRY(start)
  ENTRY(exit_program));
