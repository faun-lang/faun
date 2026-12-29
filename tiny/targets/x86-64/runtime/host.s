# Linux x86-64. Ordinary calls save live registers. r15 points to argc.
.intel_syntax noprefix
.text
# Allocator state below argc. The words from region on are for collect.s.
.set free, -8
.set live, -16
.set recent, -24
.set large, -32
.set slots, -40
.set cursor, -48
.set limit, -56
.set region, -64
.set pages, -72  # the next free page
.set budget, -80  # pages to allocate before the next collection
.set chunks, -88  # how many are in use
.set empty, -96  # no chunk before this one is empty
.set frozen, -104  # the last allocation that a constant has
.set total, -112  # bytes of lists and records allocated so far
.set views, -120  # whether a list can lose its start in place
.set traced, -119  # a previous loop can have left allocations behind
# Each entry gives the routine and the start of the code it needs.
# host.s uses the files after it. Big integers need only the heap.
.macro entries first, names:vararg
  .irp name, \names
    .short \name-table, \first-table
  .endr
.endm
table:
  entries host_start, equal_words
  entries heap_start, alloc, retain, release, recycle
  entries host_start, arg_nat, print_word, print_int, print_text
  entries host_start, print_fixed, unsigned_div
  entries host_start, repeat_word, checkpoint, restore, flatten, write_bytes, array
  entries host_start, cons, concat, suffix
  entries host_start, swap, append
  entries host_start, round_word, integer_part
  entries host_start, record, keep, set_word
  entries host_start, from_ascii, number_text, fixed_text, split_text, read_line, read_all
  entries host_start, hex_text, rotate_right, sublist, freeze, compare_f64
  entries host_start, floor, sort, trim
  entries host_start, extend, equal_numbers
  entries collect_start, cell
  entries collect_start, collects, mark, reclaim
  entries host_start, share_items, share_copied
  entries host_start, sort_numbers
  # Operations on numbers of any size, in big.s
  entries big_start, exact_add, exact_sub, natural_sub, exact_mul
  entries big_start, signed_exact, unsigned_exact, remainder_big, remainder_big
  entries big_start, exact_and, exact_or, exact_xor, exact_shl, exact_shr
  entries big_start, exact_compare, low_word, word_natural, exact_double

# A list that lost its start is a view. It has the address of its allocation
# plus one in place of the size, and only the sharing bit in place of the link.
# Find the allocation of the list in rdi.
.macro base_of to
  mov \to, [rdi-16]
  test \to, 1
  lea \to, [\to-1]
  cmovz \to, rdi
.endm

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
  inc r12
  dec r8d
  jnz 2b
  add rsp, 2048
gather:
  pop r8
1:
  dec rcx
  mov rdx, [r10+rcx*8]
  imul rdx, r8
  mov rdx, [rbx+rdx+8]
  mov rdi, rcx
  imul rdi, r8
  add rdi, r11
  call put_item
  test rcx, rcx
  jnz 1b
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

# Detach all allocations of this initializer, including lists inside records.
# Like image literals they must be copied before any destructive update.
# The collector finds them through their links, which have all three low bits.
freeze:
  mov rcx, [r15+recent]
  mov qword ptr [r15+recent], 0
1:
  jrcxz 2f
  mov rdx, [rcx-8]
  mov rdi, [r15+frozen]
  or rdi, 7
  mov [rcx-8], rdi
  mov [r15+frozen], rcx
  mov rcx, rdx
  and rcx, -8
  jmp 1b
2:
  ret

# A prefix of a dead private list can keep its storage.
trim:
  test rsi, rsi
  jnz sublist
  test byte ptr [rdi-8], 4
  jnz sublist
  mov rax, rdi
  cmp rdx, [rax]
  jae 1f
  mov [rax], rdx
1:
  ret

sublist:
  cmp rsi, [rdi]
  cmova rsi, [rdi]
  mov rax, [rdi]
  sub rax, rsi
  imul rsi, r8
  lea r12, [rdi+rsi+8]
  cmp rdx, rax
  cmovb rax, rdx
  mov rsi, rax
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
  mov r8d, 8
  mov r12, rdi
  mov rsi, [rdi]
  add rsi, rsi
  call array
  lea rbx, [rip+hex_digits]
  xor ecx, ecx
1:
  cmp rcx, r13
  jae 2f
  movzx edx, byte ptr [r12+rcx*4+8]
  mov esi, edx
  shr edx, 4
  and esi, 15
  movzx edx, byte ptr [rbx+rdx]
  movzx esi, byte ptr [rbx+rsi]
  mov [rax+rcx*8+8], rdx
  mov [rax+rcx*8+16], rsi
  add rcx, 2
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
  mov r8d, 8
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
  mov r8d, 8
  call array
  mov rdx, r13
1:
  mov [rax], rdx
  mov rcx, rdx
3:
  movzx edx, byte ptr [r12+rcx-1]
  mov [rax+rcx*8], rdx
  loop 3b
  add rsp, 2048
  ret

# Skip the literal's word count. The second argument counts UTF-8 bytes.
print_text:
  mov rdx, rsi
  lea rsi, [rdi+8]
  test rdx, rdx
  jnz write_all
  xor eax, eax
  ret

write_all:
  mov eax, 1
  mov edi, 1
  syscall
  cmp rax, -4
  je write_all
  test rax, rax
  jle failed
  add rsi, rax
  sub rdx, rax
  jnz write_all
  xor eax, eax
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
  mov rax, [r15+recent]
  ret

# A list has the size of its allocation, the previous allocation, its length
# and the items. Allocate one for rsi items.
array:
  mov rdi, rsi
  imul rsi, r8
  jo failed
# The same for rsi bytes of items, with the length in rdi.
array_bytes:
  cmp rsi, 1000
  ja 1f
  # Round the 24-byte header and payload up to a power of two.
  lea rcx, [rsi+23]
  bsr rcx, rcx
  mov esi, 2
  shl esi, cl
  jmp record
1:
  mov r13, rdi
  mov rax, rsi
  shr rax, 62
  jnz failed
  # An item at the end can be read as a word.
  lea rsi, [24+8+4095+rsi]
  and rsi, -4096
  mov rdi, [r15+large]
  test rdi, rdi
  jz 1f
  cmp [rdi], rsi
  jne 1f
  mov rax, [rdi+8]
  mov [r15+large], rax
  jmp 2f
1:
  mov rax, rsi
  shr rax, 12
  sub [r15+budget], rax
  jns 1f
  cmp qword ptr [r15+region], 0
  je 1f
  call collect
1:
  call allocate
  mov [rdi], rsi
2:
link_array:
  add [r15+total], rsi
  mov rax, [r15+recent]
  mov [rdi+8], rax
  add rdi, 16
  mov [r15+recent], rdi
  mov [rdi], r13
  mov rax, rdi
  ret

# At each fold step only the next accumulator can refer to new arrays.
checkpoint:
  mov rax, [r15+recent]
  ret
restore:
  mov r8, [r15+recent]
  mov [r15+recent], rdi
  mov r9, rdi
  mov r10, rsi
  xor r11d, r11d
1:
  cmp r8, r9
  je 4f
  mov rax, r8
  mov r8, [rax-8]
  mov ecx, r8d
  and r8, -8
  and ecx, 5
  btr ecx, 0
  jc 2f
  # The address of a view is inside its allocation.
  .irp reg, r10,rdx
    mov rsi, \reg
    sub rsi, rax
    add rsi, 16
    cmp rsi, [rax-16]
    jb 2f
  .endr
  jmp 3f
2:
  add r11, [rax-16]
  add rcx, [r15+recent]
  mov [rax-8], rcx
  mov [r15+recent], rax
  jmp 1b
3:
  lea rdi, [rax-16]
  mov rsi, [rdi]
  cmp rsi, 4096
  jae 7f
  mov rcx, [r15+slots]
  mov rax, [rcx+rsi]
  mov [rdi+8], rax
  mov [rcx+rsi], rdi
  jmp 1b
7:
  # Recycle mappings of a single size. Other sizes go back to Linux.
  mov rcx, [r15+large]
  jrcxz 5f
  cmp [rcx], rsi
  jne 6f
5:
  mov [rdi+8], rcx
  mov [r15+large], rdi
  jmp 1b
6:
  mov rax, rsi
  shr rax, 12
  add [r15+budget], rax
  mov eax, 11
  syscall
  jmp 1b
4:
  ret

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

# The low bit of the last argument forces a copy. Otherwise only a
# shared list needs one. Its other bits locate each item's sharing bit.
writable:
  mov rax, rdi
  test cl, 1
  jnz 1f
  test byte ptr [rdi-8], 4
  jz 2f
1:
  push rsi
  push rdx
  mov rsi, rcx
  and rsi, -2
  jz 1f
  call share_items
1:
  call copy_list
  pop rdx
  pop rsi
2:
  cmp rsi, [rax]
  ret

set_word:
  call writable
  jae 1f
  imul rsi, r8
  lea rdi, [rax+rsi+8]
  jmp put_item
1:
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
  mov rcx, [rsi]
  mov rdx, [r9]
  mov rdi, rsi
  call put_item
  mov rdi, r9
  mov rdx, rcx
  jmp put_item
1:
  ret

# Mark the items of a shared list, before another list gets them too.
share_copied:
  test byte ptr [rdi-8], 4
  jz 3f
share_items:
  mov rcx, [rdi]
  jrcxz 3f
1:
  mov rdx, [rdi+rcx*8]
  test rdx, rdx
  jle 2f
  test byte ptr [rdx+rsi], 4
  jnz 2f
  or byte ptr [rdx+rsi], 4
2:
  dec rcx
  jnz 1b
3:
  ret

# Pack one byte from each word. A shared list must survive the write.
write_bytes:
  mov r8, [rdi]
  lea r9, [rdi+8]
  sub rsp, 4096
1:
  xor edx, edx
  test r8, r8
  jz 3f
2:
  mov al, [r9]
  add r9, 8
  mov [rsp+rdx], al
  inc edx
  dec r8
  jz 4f
  cmp edx, 4096
  jb 2b
4:
  mov rsi, rsp
  call write_all
  jmp 1b
3:
  add rsp, 4096
  xor eax, eax
  ret

# Reserve space at the end of a list. Return its header in rax and the
# first free word in rdi. Only private, mutable lists may grow in place.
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
  shr rax, 3
  sub rax, 3
  mov [r12], rax  # The collector reads this far.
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
  ret
copy_prefix:
  mov r12, rdi
  call array
  add rdi, 8
  lea rsi, [r12+8]
  mov rcx, [r12]
  jmp copy_items

append:
  mov rbx, rsi
  test dl, 1
  jnz 1f
  test byte ptr [rdi-8], 4
  jz 2f
1:
  mov rsi, rdx
  and rsi, -2
  jz 1f
  call share_items
1:
  mov rsi, [rdi]
  inc rsi
  call copy_prefix
  jmp 3f
2:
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
  test byte ptr [rdi-8], 4
  jnz concat
  cmp rdi, rsi
  je concat
  mov rbx, rsi
  mov rsi, [rbx]
  call grow
  jmp copy_right
concat:
  mov rbx, rsi
  mov rsi, [rbx]
  add rsi, [rdi]
  call copy_prefix
copy_right:
  mov rcx, [rbx]
  lea rsi, [rbx+8]
  jmp copy_items
# A list without its first rsi items. Without 0 items it's the same list.
# The rest of a private list becomes a view. A copy leaves room for the header
# of one, to drop more items from it later.
suffix:
  mov rax, rdi
  test rsi, rsi
  jz 5f
  mov rbx, [rdi]
  sub rbx, rsi
  imul rsi, r8
  lea r12, [rdi+rsi+8]
  cmp byte ptr [r15+views], 0
  je 4f
  test byte ptr [rdi-8], 4
  jnz 2f
  base_of rcx
  lea rax, [r12-8]
  cmp rcx, rdi
  jne 3f
  cmp rsi, 24
  jae 3f
2:
  mov rsi, rbx
  imul rsi, r8
  add rsi, 24
  mov rdi, rsi
  shr rdi, 3  # The collector reads this far.
  call array_bytes
  lea rdi, [rax+32]
  mov rsi, r12
  mov rcx, rbx
  call copy_items
  mov rcx, rax
  add rax, 24
3:
  inc rcx
  mov [rax-16], rcx
  mov qword ptr [rax-8], 0
  mov [rax], rbx
  ret
4:
  mov rsi, rbx
  jmp copy_range
5:
  ret

# One free list per size. Each slot holds its size and the next free slot.
# This changes only rax, rcx, rsi, rdi and r13.
record:
  mov r13, rdi
  mov rdi, [r15+slots]
  test rdi, rdi
  jnz 1f
  mov ecx, 128
  call zero_words
  mov [r15+slots], rdi
1:
  add rdi, rsi
.ifdef STRESS
  cmp qword ptr [r15+region], 0
  je 4f
  call collect
4:
.endif
  mov rcx, [rdi]
  jrcxz 2f
  mov rax, [rcx+8]
  mov [rdi], rax
  mov rdi, rcx
  jmp link_array
2:
  .irp reg, rdx,r8,r9,r10,r11
    push \reg
  .endr
  dec qword ptr [r15+budget]
  jns 4f
  cmp qword ptr [r15+region], 0
  je 4f
  call collect
  cmp qword ptr [rdi], 0
  jne 7f
4:
  push rdi
  call page
  lea rcx, [rdi+4096]
  xor edx, edx
5:
  sub rcx, rsi
  mov [rcx], rsi
  mov rax, rcx
  sub rax, rsi
  cmp rax, rdi
  mov [rcx+8], rdx
  mov rdx, rcx
  jae 5b
  pop rdi
  mov [rdi], rdx
7:
  .irp reg, r11,r10,r9,r8,rdx
    pop \reg
  .endr
  sub rdi, rsi
  jmp 1b

# Mark the low bit of each allocation link until restore visits it.
# Static and frozen data can only refer to other permanent allocations.
keep:
  cmp rdi, -1
  je 4f
  mov al, [rdi-8]
  not al
  test al, 7
  jz 4f
  base_of rcx
  or byte ptr [rcx-8], 1
  cmp esi, 1
  je 4f
  mov rcx, [rdi]
  cmp esi, 8
  je 2f
  dec esi
1:
  jrcxz 4f
  push rcx
  push rdi
  push rsi
  mov rdi, [rdi+rcx*8]
  call keep
  pop rsi
  pop rdi
  pop rcx
  loop 1b
  ret
2:
  jrcxz 4f
  add rdi, 8
  mov esi, ecx
  and esi, 15
  jz 3f
  push rcx
  push rdi
  mov rdi, [rdi]
  call keep
  pop rdi
  pop rcx
3:
  shr rcx, 4
  jmp 2b
4:
  ret

from_ascii:
  mov rax, rdi
  mov rcx, [rdi]
  jrcxz 2f
1:
  cmp qword ptr [rdi+rcx*8], 128
  jae fallback
  dec rcx
  jnz 1b
2:
  ret

# Split left to right without overlap. Keep empty fields, including the last.
split_text:
  mov r8d, 8
  mov rbx, rsi
  mov rsi, [rdi]
  lea r12, [rdi+8]
  lea r14, [r12+rsi*8]
  inc rsi
  call array
  mov qword ptr [rax], 0
  push rax
1:
  mov rdx, r12
  cmp qword ptr [rbx], 0
  je 4f
2:
  mov rcx, [rbx]
  lea rdi, [rdx+rcx*8]
  cmp rdi, r14
  ja 4f
  mov rdi, rdx
  lea rsi, [rbx+8]
  repe cmpsq
  je 5f
  add rdx, 8
  jmp 2b
4:
  mov rdx, r14
  xor edi, edi
5:
  push rdi
  mov rsi, rdx
  sub rsi, r12
  shr rsi, 3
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

# The two cursors and the 8 KiB input buffer survive the line checkpoint.
# The mode is 0 for bytes, 1 for bytes or -1 on an error, and 2 for text.
read_all:
  mov [rdi], rsi
read_line:
  mov r8d, 8
  push rdi
  xor esi, esi
  call array
  mov r14, rax
1:
  mov rbx, [rsp]
  mov rcx, [rbx+8]
  cmp rcx, [rbx+16]
  jb 3f
2:
  xor eax, eax
  xor edi, edi
  lea rsi, [rbx+24]
  mov edx, 8192
  syscall
  cmp rax, -4
  je 2b
  test rax, rax
  js bad_line
  jz last_line
  mov [rbx+16], rax
  xor ecx, ecx
3:
  movzx esi, byte ptr [rbx+rcx+24]
  inc rcx
  mov [rbx+8], rcx
  cmp qword ptr [rbx], 2
  jbe 4f
  cmp esi, 10
  je line_end
4:
  mov rdi, r14
  xor edx, edx
  call append
  mov r14, rax
  jmp 1b
last_line:
  cmp qword ptr [rbx], 2
  jb return_line
  je validate_line
  cmp qword ptr [r14], 0
  jne validate_line
  pop rdi
  ret
line_end:
  mov rcx, [r14]
  cmp qword ptr [r14+rcx*8], 13
  jne validate_line
  dec qword ptr [r14]
validate_line:
  mov rcx, [r14]
  lea rsi, [r14+8]
  lea rdi, [rsi+rcx*8]
1:
  cmp rsi, rdi
  je 5f
  lodsq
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
  lodsq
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
bad_line:
  cmp qword ptr [rbx], 0
  je failed
  mov rax, -1
  pop rdi
  ret
