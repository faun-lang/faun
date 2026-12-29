# Linux x86-64. Ordinary calls save live registers. r15 points to argc.
.intel_syntax noprefix
.text
# Allocator state below argc.
.set mapped, -8
.set slots, -16
.set cursor, -24
.set limit, -32
.set output, -40
# The room for printed text, which is on the stack after its length.
.set OUTPUT, 65536
# Where the free lists of larger mappings start in the table.
.set LARGE, 1024
# Each entry gives the routine and the start of the code it needs.
# host.s uses the files after it. Big integers need only the heap.
.macro entries first, names:vararg
  .irp name, \names
    .short \name-table, \first-table
  .endr
.endm
table:
  entries host_start, equal_words
  entries host_start, arg_nat, print_word, print_int
  entries host_start, print_fixed, unsigned_div
  entries host_start, repeat_word, flatten, write_bytes, flush, array
  entries host_start, cons, concat, suffix
  entries host_start, swap, append
  entries host_start, round_word, integer_part
  entries host_start, record, set_word
  entries host_start, from_ascii, number_text, fixed_text, split_text, read_line, read_all
  entries host_start, hex_text, rotate_right, sublist, freeze, compare_f64
  entries host_start, floor, sort
  entries host_start, extend, equal_numbers
  entries host_start, share_items
  entries host_start, sort_numbers
  entries host_start, hold, drop, manage, take_item
  entries host_start, private
  entries files_start, arg_text, open_read, close_read
  entries host_start, report_error
  # Operations on numbers of any size, in big.s
  entries big_start, exact_add, exact_sub, natural_sub, exact_mul
  entries big_start, signed_exact, unsigned_exact, remainder_big, remainder_big
  entries big_start, exact_and, exact_or, exact_xor, exact_shl, exact_shr
  entries big_start, exact_compare, low_word, word_natural, exact_double

# A list that lost its start is a view. It has the address of its allocation
# plus one in place of the size.
# Find the allocation of the list in rdi.
.macro base_of to
  mov \to, [rdi-16]
  test \to, 1
  lea \to, [\to-1]
  cmovz \to, rdi
.endm

files_start:
arg_text:
  mov rax, -1
  cmp rdi, [r15]
  jae 1f
  push rdi  # validate_line pops the input on return
  mov r12, [r15+8+rdi*8]
  xor esi, esi
2:
  cmp byte ptr [r12+rsi], 0
  je 3f
  inc rsi
  jmp 2b
3:
  mov r8d, 1
  call copy_range
  mov r14, rax
  jmp validate_line
1:
  ret

# Use the input buffer for the path. Its last word holds the file descriptor.
.set file, 24+8192
open_read:
  mov rcx, [rdi]
  test rcx, rcx
  jz zero
  cmp rcx, 8192
  jae zero
  mov rbx, rsi
  lea rsi, [rdi+8]
  lea rdi, [rbx+24]
1:
  lodsb
  test al, al
  jz zero
  stosb
  loop 1b
  mov byte ptr [rdi], 0
  mov rdi, -100  # AT_FDCWD
  lea rsi, [rbx+24]
  lea rdx, [rip+how]
  mov r10d, 24
  mov r8d, 9
2:
  mov eax, 437  # openat2
  syscall
  cmp rax, -4
  je 3f
  cmp rax, -11
  jne 4f
3:
  dec r8d
  jnz 2b
4:
  mov [rbx+file], rax
  test rax, rax
  setns al
  movzx eax, al
  ret

how:
  .quad 0x80000, 0, 8  # O_CLOEXEC, no mode, RESOLVE_BENEATH

close_read:
  mov rax, rdi
  mov edi, [rax+file]
  mov qword ptr [rax+file], -1
  mov eax, 3
  syscall
  test rax, rax
  sete al
  movzx eax, al
  ret

# Routines for lists of any type take the size of an item in r8, and keep it.
host_start:
# Compare words from the end. Up to seven bytes are left at the start.
equal_words:
  mov rcx, [rdi]
  cmp rcx, [rsi]
  jne 3f
  imul rcx, r8
1:
  sub rcx, 8
  jb 2f
  mov rax, [rdi+rcx+8]
  cmp rax, [rsi+rcx+8]
  je 1b
  jmp 3f
2:
  neg ecx
  shl ecx, 3
  cmp ecx, 64
  je 4f
  mov rax, [rdi+8]
  xor rax, [rsi+8]
  shl rax, cl
  jz 4f
3:
  xor eax, eax
  ret
4:
  mov eax, 1
  ret

# Write the item in rdx at rdi.
put_item:
  cmp r8d, 4
  jbe 1f
  mov [rdi], rdx
  ret
1:
  je 1f
  cmp r8d, 2
  je 2f
  mov [rdi], dl
  ret
2:
  mov [rdi], dx
  ret
1:
  mov [rdi], edx
  ret

# Copy rcx items from rsi to rdi. This also changes rdx.
copy_items:
  imul rcx, r8
  cmp rcx, 256
  ja 3f
  # rep takes longer to start than a short copy takes.
  sub rcx, 16
  jb 2f
1:
  movups xmm0, [rsi]
  movups [rdi], xmm0
  add rsi, 16
  add rdi, 16
  sub rcx, 16
  jae 1b
2:
  test cl, 8
  jz 1f
  movsq
1:
  and ecx, 7
  jz 1f
  rep movsb
1:
  ret
3:
  mov edx, ecx
  shr rcx, 3
  rep movsq
  mov ecx, edx
  and ecx, 7
  jz 1f
  rep movsb
1:
  ret

# Large numbers can be equal at different addresses.
equal_numbers:
  mov rcx, [rdi]
  cmp rcx, [rsi]
  jne 2f
equal_digits:
1:
  jrcxz 3f
  mov rax, [rdi+rcx*8]
  mov r14, [rsi+rcx*8]
  dec rcx
  cmp rax, r14
  je 1b
  call exact_compare
  je 1b
2:
  xor eax, eax
  ret
3:
  mov eax, 1
  ret

# Round down and restore the caller's x87 rounding mode.
floor:
  mov [rsp-16], rdi
  fnstcw [rsp-2]
  mov ax, [rsp-2]
  and ax, 0xf3ff
  or ax, 0x400
  mov [rsp-4], ax
  fldcw [rsp-4]
  fld qword ptr [rsp-16]
  frndint
  fstp qword ptr [rsp-16]
  fldcw [rsp-2]
  mov rax, [rsp-16]
  ret

# Both stable sorts move indices between two buffers, then gather the
# original values once. r12 points to the callback's keys.
sort_indices:
  mov r8d, 8
  mov rbx, rdi
  lea r12, [rsi+8]
  mov rsi, [rdi]
  call array
  lea r14, [rax+8]
  mov rsi, r13
  call array
  mov r10, r14
  lea r11, [rax+8]
  mov rcx, r13
1:
  dec rcx
  mov [r10+rcx*8], rcx
  jnz 1b
  ret

# Sort by keys that are numbers of any size. Small ones become sortable words
# when their sign bit flips.
sort_numbers:
  cmp qword ptr [rdi], 1
  jbe copy_list  # The key of a single element isn't known.
  mov rcx, [rdi]
1:
  imul rax, [rsi+rcx*8], 4
  jo merge_sort
  dec rcx
  jnz 1b
  mov rcx, [rdi]
2:
  btc qword ptr [rsi+rcx*8], 63
  dec rcx
  jnz 2b

# Bytewise radix sort for word keys.
sort:
  cmp qword ptr [rdi], 1
  jbe copy_list
  push r8
  call sort_indices
  sub rsp, 2048
  mov r8d, 8
2:
  mov rdi, rsp
  xor eax, eax
  mov ecx, 256
  rep stosq
  mov rcx, r13
3:
  dec rcx
  movzx edx, byte ptr [r12+rcx*8]
  inc qword ptr [rsp+rdx*8]
  test rcx, rcx
  jnz 3b
  # Skip a byte that is the same in every key.
  movzx edx, byte ptr [r12]
  cmp [rsp+rdx*8], r13
  je 6f
  # Prefix sums give the next free slot in each bucket.
4:
  mov rdx, [rsp+rcx*8]
  mov [rsp+rcx*8], rax
  add rax, rdx
  inc ecx
  cmp ecx, 256
  jb 4b
  xor ecx, ecx
5:
  mov rdi, [r10+rcx*8]
  movzx edx, byte ptr [r12+rdi*8]
  mov rax, [rsp+rdx*8]
  inc qword ptr [rsp+rdx*8]
  mov [r11+rax*8], rdi
  inc rcx
  cmp rcx, r13
  jb 5b
  xchg r10, r11
6:
  inc r12
  dec r8d
  jnz 2b
  add rsp, 2048
  mov rcx, r13
gather:
  # An item can take more space than an index.
  mov r12, r10
  lea rax, [r11-8]
  call drop
  pop r8
  mov rsi, rcx
  call array
  lea r11, [rax+8]
  mov rcx, r13
1:
  dec rcx
  mov rdx, [r12+rcx*8]
  imul rdx, r8
  lea rsi, [rbx+rdx+8]
  mov rdi, rcx
  imul rdi, r8
  add rdi, r11
  mov r9, r8
2:
  mov rdx, [rsi]
  call put_item
  add rsi, 8
  add rdi, 8
  sub r9, 8
  ja 2b
  test rcx, rcx
  jnz 1b
  lea rax, [r12-8]
  call drop
  lea rax, [r11-8]
  ret

# Merge ever longer runs when some keys have more than one word.
merge_sort:
  push r8
  call sort_indices
  mov r8d, 1
2:
  # The runs start at rdi and rdx and end before rcx and r9.
  xor esi, esi
3:
  mov rdi, rsi
  lea rcx, [rsi+r8]
  cmp rcx, r13
  cmova rcx, r13
  mov rdx, rcx
  lea r9, [rcx+r8]
  cmp r9, r13
  cmova r9, r13
4:
  cmp rdi, rcx
  jae 7f
  cmp rdx, r9
  jae 5f
  mov rax, [r10+rdi*8]
  mov rax, [r12+rax*8]
  mov r14, [r10+rdx*8]
  mov r14, [r12+r14*8]
  call exact_compare
  jg 8f
5:
  mov rax, [r10+rdi*8]
  inc rdi
6:
  mov [r11+rsi*8], rax
  inc rsi
  jmp 4b
7:
  cmp rdx, r9
  jae 9f
8:
  mov rax, [r10+rdx*8]
  inc rdx
  jmp 6b
9:
  cmp rsi, r13
  jb 3b
  xchg r10, r11
  add r8, r8
  cmp r8, r13
  jb 2b
  mov rcx, r13
  jmp gather

# Return unsigned comparison flags. Faun orders -0 below +0 and all NaNs last.
compare_f64:
  ucomisd xmm0, xmm1
  jp 1f
  jne 2f
  movq rax, xmm0
  movq r14, xmm1
  cmp r14, rax
  ret
1:
  ucomisd xmm0, xmm0
  setp al
  ucomisd xmm1, xmm1
  setp r14b
  cmp al, r14b
2:
  ret

# Only arm64 calls a routine to save constants.
freeze:
  ud2

# A private prefix needs only a shorter length. Give up all claims
# beyond the new end before returning the original allocation.
sublist:
  mov rcx, [rdi]
  test rsi, rsi
  jnz 3f
  cmp dword ptr [rdi-8], 1
  jne 3f
  cmp rdx, rcx
  jae 2f
  mov [rdi], rdx
  cmp byte ptr [rdi-4], 1
  jne 2f
1:
  mov rax, [rdi+rcx*8]
  call drop
  dec rcx
  cmp rcx, rdx
  jne 1b
2:
  mov rax, rdi
  ret
3:
  push rdi
  cmp rsi, rcx
  cmova rsi, rcx
  sub rcx, rsi
  imul rsi, r8
  lea r12, [rdi+rsi+8]
  mov rsi, rdx
  cmp rsi, rcx
  cmova rsi, rcx
  call copy_range
  jmp copied_range
copy_range:
  call array
  add rdi, 8
  mov rsi, r12
  mov rcx, r13
  jmp copy_items

rotate_right:
  mov eax, edi
  mov ecx, esi
  ror eax, cl
  ret
hex_text:
  mov r8d, 1
  mov r12, rdi
  mov rsi, [rdi]
  add rsi, rsi
  call array
  lea rbx, [rip+hex_digits]
  xor ecx, ecx
1:
  cmp rcx, [r12]
  jae 2f
  movzx edx, byte ptr [r12+rcx+8]
  mov esi, edx
  shr edx, 4
  and esi, 15
  mov dl, [rbx+rdx]
  mov dh, [rbx+rsi]
  mov [rax+rcx*2+8], dx
  inc rcx
  jmp 1b
2:
  ret
hex_digits:
  .ascii "0123456789abcdef"

# Truncate a double to an integer. rdx requests a Nat result.
integer_part:
  mov r14, rdi
  shl r14, 1
  shr r14, 53
  cmp r14d, 2047
  je fallback
  sub r14d, 1023
  js zero
  test rdi, rdi
  jns 1f
  test rdx, rdx
  jnz fallback
1:
  cmp r14d, 61
  jae 2f
  movq xmm0, rdi
  cvttsd2si rax, xmm0
  ret
2:
  # Shift the signed 53-bit significand as an exact integer.
  sub r14d, 52
  mov rax, rdi
  shl rax, 12
  shr rax, 12
  bts rax, 52
  test rdi, rdi
  jns exact_shl
  neg rax
  jmp exact_shl

# A leading plus is allowed. An absent or malformed argument uses the default.
arg_nat:
  cmp rdi, [r15]
  jae fallback
  mov rdi, [r15+8+rdi*8]
  cmp byte ptr [rdi], '+'
  jne digits
  inc rdi
digits:
  xor eax, eax
  xor r8d, r8d
1:
  movzx edx, byte ptr [rdi+r8]
  sub edx, '0'
  cmp edx, 9
  ja fallback
  imul rax, rax, 10
  add rax, rdx
  inc r8
  cmp byte ptr [rdi+r8], 0
  jne 1b
  cmp r8, 18
  ja parse_digits
  ret
fallback:
  mov rax, rsi
  ret

number_text:
  mov r9d, 1
  test rsi, rsi
  jnz signed_decimal
  jmp unsigned_decimal
print_word:
  xor r9d, r9d
unsigned_decimal:
  xor r8d, r8d
  jmp decimal
print_int:
  xor r9d, r9d
signed_decimal:
  imul rax, rdi, 4
  jo large_decimal
  mov r8, rdi
  test rdi, rdi
  jns decimal
  neg rdi
  jmp decimal
large_decimal:
  mov r8, rdi
  shl rdi, 16
  shr rdi, 16
  test r9d, r9d
  jz 1f
  # Allocate before borrowing the arena for digits. Each limb needs at
  # most 20 digits, plus one sign for the whole number.
  push r8
  push rdi
  imul rsi, [rdi], 20
  inc rsi
  mov r8d, 1
  call array
  mov r9, rax
  pop rdi
  pop r8
1:
  call big_decimal
  jmp leading_digits
decimal:
  mov rax, rdi
  mov rsi, rsp
  mov r13, rsp
leading_digits:
  mov ecx, 10
1:
  xor edx, edx
  div rcx
  add dl, '0'
  dec rsi
  mov [rsi], dl
  test rax, rax
  jnz 1b
sign:
  test r8, r8
  jns 2f
  dec rsi
  mov byte ptr [rsi], '-'
2:
  mov rdx, r13
  sub rdx, rsi
  test r9, r9
  jz write_all
  mov r12, rsi
  sub rsp, 2048  # above the longest text
  mov rax, r9
  cmp r9, 1
  jne 1f
  mov rsi, rdx
  mov r8d, 1
  call array
  mov rdx, r13
1:
  mov [rax], rdx
  mov rcx, rdx
  mov rsi, r12
  lea rdi, [rax+8]
  rep movsb
  add rsp, 2048
  ret

write_bytes:
  mov rdx, [rdi]
  lea rsi, [rdi+8]
  test rdx, rdx
  jnz write_all
  xor eax, eax
  ret

# Add rdx bytes at rsi to the output. The digits of a number are below the
# stack, so keep them.
write_all:
  sub rsp, 2048
  mov r12, rdx
  mov rbx, [r15+output]
1:
  mov rdi, [rbx]
  lea rcx, [rdi+r12]
  cmp rcx, OUTPUT
  ja 2f
  mov [rbx], rcx
  lea rdi, [rbx+rdi+8]
  mov rcx, r12
  mov r8d, 1
  call copy_items
  jmp 3f
2:
  push rsi
  call flush
  pop rsi
  cmp r12, OUTPUT
  jbe 1b
  mov rdx, r12
  call write_now
3:
  add rsp, 2048
  xor eax, eax
  ret

flush:
  xor eax, eax
  mov rsi, [r15+output]
  mov rdx, [rsi]
  test rdx, rdx
  jz 1f
  mov [rsi], rax
  add rsi, 8
write_now:
  mov eax, 1
  mov edi, 1
  syscall
  cmp rax, -4
  je write_now
  test rax, rax
  jle failed
  add rsi, rax
  sub rdx, rax
  jnz write_now
  xor eax, eax
1:
  ret

# Write to standard error, and return the status for the program to exit with.
report_error:
  mov rdx, [rdi]
  test rdx, rdx
  jz 3f
  lea rsi, [rdi+8]
1:
  mov eax, 1
  mov edi, 2
  syscall
  cmp rax, -4
  je 1b
  test rax, rax
  jle 2f
  add rsi, rax
  sub rdx, rax
  jnz 1b
3:
  mov eax, 1
  ret
2:
  mov eax, 2
  ret

# Print a binary64 value with rsi digits after the decimal point.
# Multiply the significand by 2^e, or by 5^(-e) and shift the decimal point.
fixed_text:
  mov r12d, 1
  jmp 1f
print_fixed:
  xor r12d, r12d
1:
  mov r8, rdi
  mov r9, rsi
  mov rax, rdi
  btr rdi, 63
  shr rdi, 52
  cmp edi, 2047
  je nonfinite
  sub rsp, 2048
  shl rax, 12
  shr rax, 12
  test edi, edi
  jz 1f
  bts rax, 52
  jmp 2f
1:
  inc edi
2:
  sub edi, 1075
  test edi, edi
  mov r10d, 2
  jns 3f
  neg edi
  mov r10d, 5
  sub rsi, rdi
3:
  # Decimal digits, least significant first. rcx counts the digits.
  xor ecx, ecx
  mov r11d, 10
1:
  xor edx, edx
  div r11
  mov [rsp+rcx], dl
  inc ecx
  test rax, rax
  jnz 1b
  test edi, edi
  jz rounded
scale_digits:
  xor ebx, ebx
  xor edx, edx
1:
  movzx eax, byte ptr [rsp+rbx]
  imul eax, r10d
  add eax, edx
  xor edx, edx
  div r11d
  mov [rsp+rbx], dl
  mov edx, eax
  inc ebx
  cmp ebx, ecx
  jb 1b
  test edx, edx
  jz 2f
  mov [rsp+rcx], dl
  inc ecx
2:
  dec edi
  jnz scale_digits
rounded:
  # The kept digits begin at -rsi. Resolve exact ties towards even.
  neg rsi
  cmp rsi, rcx
  jg print_digits
  test rsi, rsi
  jle print_digits
  mov rdi, rsi
  cmp byte ptr [rsp+rsi-1], 5
  jb print_digits
  ja increment
  mov byte ptr [rsp+rcx], 0
  test byte ptr [rsp+rsi], 1
  jnz increment
  dec rdi
1:
  test rdi, rdi
  jz print_digits
  dec rdi
  cmp byte ptr [rsp+rdi], 0
  je 1b
  mov rdi, rsi
increment:
  cmp rdi, rcx
  jne 1f
  mov byte ptr [rsp+rcx], 0
  inc ecx
1:
  inc byte ptr [rsp+rdi]
  cmp byte ptr [rsp+rdi], 10
  jb print_digits
  mov byte ptr [rsp+rdi], 0
  inc rdi
  jmp increment
print_digits:
  lea rdi, [rsp+2048]
  xor ebx, ebx
1:
  cmp rbx, r9
  jne 2f
  test ebx, ebx
  jz 2f
  dec rdi
  mov byte ptr [rdi], '.'
2:
  mov al, '0'
  cmp rsi, rcx
  jae 3f
  add al, [rsp+rsi]
3:
  dec rdi
  mov [rdi], al
  inc rsi
  inc ebx
  cmp rsi, rcx
  jl 1b
  cmp rbx, r9
  jbe 1b
  add rsp, 2048
  jmp sign_fixed
nonfinite:
  lea rdi, [rsp-8]
  movabs rcx, 0x7974696e69666e49  # "Infinity"
  mov [rdi], rcx
  shl rax, 12
  jz sign_fixed
  mov dword ptr [rsp-4], 0x4e614e00  # "NaN" after a zero, without a sign
  lea rdi, [rsp-3]
  xor r8d, r8d
sign_fixed:
  mov r13, rsp
  mov rsi, rdi
  mov r9, r12
  jmp sign

# Fill a word with copies of a small item first.
repeat_word:
  mov r12, rdi
  call array
  push rax
  mov rax, r12
  mov ecx, r8d
1:
  shl ecx, 3
  cmp ecx, 64
  jae 2f
  mov rdx, rax
  shl rdx, cl
  or rax, rdx
  shr ecx, 2
  jmp 1b
2:
  add rdi, 8
  mov rcx, r13
  imul rcx, r8
  add rcx, 7
  shr rcx, 3
  rep stosq
  pop rax
  ret

# Set rdi to the table of free lists.
.macro find_slots
  mov rdi, [r15+slots]
  test rdi, rdi
  jnz 1f
  call slot_table
1:
.endm

# A list starts with its length. The two words before the length
# hold the allocation size and reference count. A record has a bitmap
# of pointer fields in place of the length.
array:
  mov rdi, rsi
  imul rsi, r8
  jo failed
# The same for rsi bytes of items, with the length in rdi.
array_bytes:
  cmp rsi, 1000
  ja 1f
  lea rcx, [rsi+23]
  bsr rcx, rcx
  mov esi, 2
  shl esi, cl
  jmp take_slot
1:
  # A larger one has a mapping of its own. A power of two lets a later list
  # of a similar size use it.
  mov r13, rdi
  mov rax, rsi
  shr rax, 61
  jnz failed
  find_slots
  # An item at the end can be read as a word.
  lea rcx, [rsi+31]
  or ecx, 2048
  bsr rcx, rcx
  mov esi, 2
  shl rsi, cl
  lea rdi, [rdi+rcx*8+LARGE]
  mov rcx, [rdi]
  test rcx, rcx
  jnz reuse_slot
  call allocate
  mov [rdi], rsi
new_slot:
  mov qword ptr [rdi+8], 1
  add rdi, 16
  mov [rdi], r13
  mov rax, rdi
  ret

# One free list for each size up to 1024 bytes, then for each power of two.
# Each slot holds its size and the next free slot.
# This changes only rax, rcx, rsi, rdi and r13.
record:
  call take_slot
  mov byte ptr [rax-4], 2
  ret
take_slot:
  mov r13, rdi
  find_slots
  add rdi, rsi
  mov rcx, [rdi]
  jrcxz 2f
reuse_slot:
  mov rax, [rcx+8]
  mov [rdi], rax
  mov rdi, rcx
  jmp new_slot
2:
  push rdx
  push rdi
  mov ecx, 511
  call allocate_words
  lea rcx, [rdi+4096]
  xor edx, edx
3:
  sub rcx, rsi
  mov [rcx], rsi
  mov [rcx+8], rdx
  mov rdx, rcx
  lea rax, [rsi+rdi]
  cmp rcx, rax
  jae 3b
  pop rdi
  mov [rdi], rdx
  pop rdx
  mov rcx, [rdi]
  jmp reuse_slot
slot_table:
  mov ecx, 192
  call zero_words
  mov [r15+slots], rdi
  ret

# Counts occupy the low half of the word. The high half is 0 for a
# flat list, 1 for a list of pointers and 2 for a record.
manage:
  mov byte ptr [rax-4], 1
  ret
hold:
  test rax, rax
  jle 1f
  cmp dword ptr [rax-8], -1
  je 1f
  add dword ptr [rax-8], 1
  js invalid
1:
  ret

# A dead object's count can hold a link to the next one. This lets
# drop release even a deep tree on a fixed amount of stack.
.macro decrement done
  test rax, rax
  jle \done
  cmp dword ptr [rax-8], -1
  je \done
  sub dword ptr [rax-8], 1
  jb invalid
  jnz \done
.endm

give_up:
  decrement 1f
  movzx ecx, byte ptr [rax-4]
  lea rcx, [rcx+r14*4]
  mov [rax-8], rcx
  mov r14, rax
1:
  ret

drop:
  decrement 6f
  push rcx
  push rdi
  push rsi
  push r11
  mov rdi, rax
  xor r14d, r14d
  movzx eax, byte ptr [rax-4]
  test eax, eax
  jmp 8f
1:
  mov rdi, r14
  mov r14, [rdi-8]
  mov eax, r14d
  shr r14, 2
  and eax, 3
8:
  jz 4f
  mov rsi, [rdi]
  cmp eax, 2
  je 3f
2:
  test rsi, rsi
  jz 4f
  mov rax, [rdi+rsi*8]
  call give_up
  dec rsi
  jmp 2b
3:
  bsf rcx, rsi
  jz 4f
  btr rsi, rcx
  mov rax, [rdi+rcx*8+8]
  call give_up
  jmp 3b
4:
  base_of rax
  lea rdi, [rax-16]
  mov rsi, [rdi]
  mov rcx, [r15+slots]
  cmp rsi, 1024
  ja 7f
  add rcx, rsi
9:
  mov rax, [rcx]
  mov [rdi+8], rax
  mov [rcx], rdi
5:
  test r14, r14
  jnz 1b
  pop r11
  pop rsi
  pop rdi
  pop rcx
6:
  ret
7:
  # Return a long mapping to Linux.
  cmp rsi, 1<<25
  ja 8f
  bsr rsi, rsi
  lea rcx, [rcx+rsi*8+LARGE-8]
  jmp 9b
8:
  mov eax, 11
  syscall
  jmp 5b

flatten:
  lea rbx, [rdi+8]
  xor esi, esi
  mov rcx, [rdi]
  lea r14, [rbx+rcx*8]
  jrcxz 2f
1:
  mov rax, [rbx+rcx*8-8]
  add rsi, [rax]
  jc failed
  dec rcx
  jnz 1b
2:
  call array
  lea rdi, [rax+8]
3:
  cmp rbx, r14
  je 4f
  mov rsi, [rbx]
  mov rcx, [rsi]
  add rsi, 8
  call copy_items
  add rbx, 8
  jmp 3b
4:
  ret

copy_list:
  lea r12, [rdi+8]
  mov rsi, [rdi]
  jmp copy_range

# A copy owns each of the original list's items too.
share_items:
  call manage
  push rax
  push rcx
  mov rcx, [rax]
  jrcxz 2f
1:
  mov rax, [rsp+8]
  mov rax, [rax+rcx*8]
  call hold
  dec rcx
  jnz 1b
2:
  pop rcx
  pop rax
  ret

# Move a field or item out of a private object. Its slot is now empty.
take_item:
  mov rax, [rdi+rsi*8+8]
  cmp dword ptr [rdi-8], 1
  jne hold
  mov qword ptr [rdi+rsi*8+8], 0
  ret

# A write takes one reference to the input list. On the copying path
# it owns every item in the copy and gives the input reference up.
writable:
  mov rax, rdi
  cmp dword ptr [rdi-8], 1
  je 2f
  push rdi
  push rsi
  push rdx
  push rcx
  call copy_list
  pop rcx
  pop rdx
  pop rsi
  test ecx, ecx
  jz 1f
  call share_items
1:
  pop r12
  call drop_old
2:
  cmp rsi, [rax]
  ret
set_word:
  call writable
  jae 2f
  imul rsi, r8
  lea rdi, [rax+rsi+8]
  test ecx, ecx
  jz put_item
  mov r12, [rdi]
  mov [rdi], rdx
# Release the old value while keeping the new result.
drop_old:
  push rax
  mov rax, r12
  call drop
  pop rax
  ret
2:
  mov r12, rdx
  test ecx, ecx
  jnz drop_old
  ret
swap:
  call writable
  jae 1f
  cmp rdx, [rax]
  jae 1f
  imul rsi, r8
  imul rdx, r8
  lea rsi, [rax+rsi+8]
  lea r9, [rax+rdx+8]
  mov r10, r8
2:
  mov rcx, [rsi]
  mov rdx, [r9]
  mov rdi, rsi
  call put_item
  mov rdi, r9
  mov rdx, rcx
  call put_item
  add rsi, 8
  add r9, 8
  sub r10, 8
  ja 2b
1:
  ret
private:
  xor ecx, ecx
  jmp writable

# Reserve space at the end of a private list. Return its header in rax
# and the first free byte in rdi.
grow:
  mov rcx, [rdi]
  add rsi, rcx
  base_of r12
  mov rax, rsi
  imul rax, r8
  lea rax, [rdi+rax+24]
  sub rax, r12
  cmp rax, [r12-16]
  ja 1f
  mov [rdi], rsi
  mov rax, rdi
  imul rcx, r8
  lea rdi, [rdi+rcx+8]
  ret
1:
  mov r14, rsi
  add rsi, rsi
  call copy_prefix
  mov [rax], r14
  # The items moved. Release the old allocation alone.
  mov ecx, [r12-4]
  mov [rax-4], ecx
  mov dword ptr [r12-4], 0
  jmp drop_old
copy_prefix:
  mov r12, rdi
  call array
  add rdi, 8
  lea rsi, [r12+8]
  mov rcx, [r12]
  jmp copy_items

append:
  mov rbx, rsi
  cmp dword ptr [rdi-8], 1
  je 1f
  push rdx
  mov rsi, [rdi]
  inc rsi
  call copy_prefix
  pop rdx
  test edx, edx
  jz 2f
  dec qword ptr [rax]
  call share_items
  inc qword ptr [rax]
2:
  call drop_old
  jmp 3f
1:
  # Appending can give an empty list its item type.
  test edx, edx
  setne byte ptr [rdi-4]
  mov esi, 1
  call grow
3:
  mov rdx, rbx
  jmp put_item
cons:
  push rdi
  push 1
  mov rdi, rsp
  call concat
  add rsp, 16
  ret
extend:
  cmp dword ptr [rdi-8], 1
  jne 1f
  cmp rdi, rsi
  je 1f
  mov rbx, rsi
  mov rsi, [rbx]
  call grow
  jmp copy_right
1:
  call concat
  jmp drop_old
concat:
  mov rbx, rsi
  mov rsi, [rbx]
  add rsi, [rdi]
  call copy_prefix
copy_right:
  mov rcx, [rbx]
  lea rsi, [rbx+8]
  jmp copy_items

# Dropping a prefix consumes one reference. If this is the last,
# release the dropped elements and move the header into their space.
# Only the allocation size at base-16 must stay intact. A prefix of
# eight bytes is enough, so dropping one word needs no copy.
suffix:
  mov rax, rdi
  test rsi, rsi
  jz 5f
  mov rbx, [rdi]
  sub rbx, rsi
  mov rcx, rsi
  imul rsi, r8
  lea r12, [rdi+rsi]
  cmp dword ptr [rdi-8], 1
  jne 6f
  base_of rdx
  cmp rdx, rdi
  jne 1f
  cmp rsi, 8
  jb 6f
1:
  cmp byte ptr [rdi-4], 1
  jne 3f
2:
  mov rax, [rdi+rcx*8]
  call drop
  dec rcx
  jnz 2b
3:
  mov rax, [rdi-8]
  mov [r12-8], rax
  inc rdx
  mov [r12-16], rdx
  mov [r12], rbx
  mov rax, r12
5:
  ret
6:
  push rdi
  mov rsi, rbx
  imul rsi, r8
  add rsi, 8
  xor edi, edi
  call array_bytes
  lea rdi, [rax+16]
  lea rsi, [r12+8]
  mov rcx, rbx
  call copy_items
  lea rcx, [rax+1]
  mov [rax-8], rcx
  mov qword ptr [rax], 1
  add rax, 8
  mov [rax], rbx
copied_range:
  pop r12
  cmp byte ptr [r12-4], 1
  jne drop_old
  call share_items
  jmp drop_old

from_ascii:
  mov rax, rdi
  mov rcx, [rdi]
  jrcxz 2f
1:
  test byte ptr [rdi+rcx+7], 128
  jnz 3f
  dec rcx
  jnz 1b
2:
  jmp hold
3:
  mov rax, rsi
  jmp hold

# Split left to right without overlap. Keep empty fields, including the last.
split_text:
  mov r8d, 8
  mov rbx, rsi
  mov rsi, [rdi]
  lea r12, [rdi+8]
  lea r14, [r12+rsi]
  inc rsi
  call array
  mov r8d, 1
  mov qword ptr [rax], 0
  push rax
1:
  mov rdx, r12
  cmp qword ptr [rbx], 0
  je 4f
2:
  mov rcx, [rbx]
  lea rdi, [rdx+rcx]
  cmp rdi, r14
  ja 4f
  # Compare from the end. A match leaves rdi after it.
3:
  movzx eax, byte ptr [rdx+rcx-1]
  cmp al, [rbx+rcx+7]
  jne 6f
  dec rcx
  jnz 3b
  jmp 5f
6:
  inc rdx
  jmp 2b
4:
  mov rdx, r14
  xor edi, edi
5:
  push rdi
  mov rsi, rdx
  sub rsi, r12
  call copy_range
  pop r12
  mov rdi, [rsp]
  inc qword ptr [rdi]
  mov rcx, [rdi]
  mov [rdi+rcx*8], rax
  test r12, r12
  jnz 1b
  pop rax
  ret

# Read from the caller’s 8 KiB input buffer.
# The mode is 0 for bytes, 1 for bytes or -1 on an error, and 2 for text.
read_all:
  mov [rdi], rsi
read_line:
  mov r8d, 1
  push rdi
  xor esi, esi
  call array
  mov r14, rax
1:
  mov rbx, [rsp]
  mov rcx, [rbx+8]
  cmp rcx, [rbx+16]
  jb 3f
  # Reading can wait, so the output so far has to be there.
  call flush
2:
  xor eax, eax
  mov edi, [rbx+file]
  lea rsi, [rbx+24]
  mov edx, 8192
  syscall
  cmp rax, -4
  je 2b
  test rax, rax
  js read_error
  jz last_line
  mov [rbx+16], rax
  xor ecx, ecx
3:
  # Add the bytes before the end of the line, or all of them.
  mov rdx, [rbx+16]
  mov rax, rdx
  cmp qword ptr [rbx], 2
  jbe 5f
  mov rax, rcx
4:
  cmp byte ptr [rbx+rax+24], 10
  je 5f
  inc rax
  cmp rax, rdx
  jb 4b
5:
  mov [rbx+8], rax
  push rcx
  sub rax, rcx
  mov rsi, rax
  mov rdi, r14
  call grow
  mov r14, rax
  pop rcx
  lea rsi, [rbx+rcx+24]
  neg rcx
  add rcx, [rbx+8]
  call copy_items
  mov rcx, [rbx+8]
  cmp rcx, [rbx+16]
  je 1b
  inc rcx
  mov [rbx+8], rcx
  jmp line_end
last_line:
  cmp qword ptr [rbx], 2
  jb return_line
  je validate_line
  cmp qword ptr [r14], 0
  jne validate_line
  mov rax, r14
  call drop
  xor eax, eax
  pop rdi
  ret
line_end:
  mov rcx, [r14]
  cmp byte ptr [r14+rcx+7], 13
  jne validate_line
  dec qword ptr [r14]
validate_line:
  mov rcx, [r14]
  lea rsi, [r14+8]
  lea rdi, [rsi+rcx]
  mov r12, 0x8080808080808080
1:
  # Most text is ASCII, so test eight bytes at once.
  lea rax, [rsi+8]
  cmp rax, rdi
  ja 2f
  test [rsi], r12
  jnz 2f
  mov rsi, rax
  jmp 1b
2:
  cmp rsi, rdi
  je 5f
  lodsb
  movzx eax, al
  cmp eax, 128
  jb 1b
  cmp eax, 0xc2
  jb bad_line
  cmp eax, 0xf4
  ja bad_line
  cmp rsi, rdi
  je bad_line
  mov dl, [rsi]
  mov ecx, 1
  cmp eax, 0xe0
  jb 3f
  jne 2f
  cmp dl, 0xa0
  jb bad_line
2:
  inc ecx
  cmp eax, 0xed
  jne 4f
  cmp dl, 0xa0
  jae bad_line
4:
  cmp eax, 0xf0
  jb 3f
  inc ecx
  cmp eax, 0xf0
  jne 6f
  cmp dl, 0x90
  jb bad_line
6:
  cmp eax, 0xf4
  jne 3f
  cmp dl, 0x90
  jae bad_line
3:
  cmp rsi, rdi
  je bad_line
  lodsb
  and al, 0xc0
  cmp al, 0x80
  jne bad_line
  loop 3b
  jmp 1b
5:
return_line:
  mov rax, r14
  pop rdi
  ret
read_error:
  cmp qword ptr [rbx], 0
  je failed
bad_line:
  mov rax, r14
  call drop
  mov rax, -1
  pop rdi
  ret
