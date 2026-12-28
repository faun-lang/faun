# Linux x86-64. Ordinary calls save live registers. r15 points to argc.
.intel_syntax noprefix
.text
table:
  .long arg_nat-table, print_word-table, print_int-table, print_text-table
  .long repeat_bool-table, set_bool-table, get_bool-table, count_true-table, copy_list-table
  .long print_fixed-table, unsigned_div-table
  .long repeat_word-table, checkpoint-table, restore-table, flatten-table, write_bytes-table, array-table
  .long cons-table, concat-table, slice-table
  .long swap-table, append-table
  .long round_word-table, integer_part-table
  .long record-table, keep_record-table, keep_records-table, set_word-table
  .long from_ascii-table, number_text-table, split_text-table, read_line-table, read_all-table
  .long hex_text-table, rotate_right-table, sublist-table, freeze-table, compare_f64-table
  # Operations on numbers of any size, in big.s
  .long exact_add-table, exact_sub-table, natural_sub-table, exact_mul-table
  .long signed_exact-table, unsigned_exact-table, remainder_big-table, remainder_big-table
  .long exact_and-table, exact_or-table, exact_xor-table, exact_shl-table, exact_shr-table
  .long exact_compare-table, low_word-table, word_natural-table, exact_double-table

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
freeze:
  mov rcx, [r15-40]
  mov qword ptr [r15-40], 0
1:
  jrcxz 2f
  mov rdx, [rcx-8]
  mov qword ptr [rcx-8], -1
  mov rcx, rdx
  and rcx, -2
  jmp 1b
2:
  ret

sublist:
  cmp rsi, [rdi]
  cmova rsi, [rdi]
  lea r12, [rdi+rsi*8+8]
  mov rax, [rdi]
  sub rax, rsi
  cmp rdx, rax
  cmovb rax, rdx
  mov rsi, rax
  call array
  add rdi, 8
  mov rsi, r12
  mov rcx, r13
  rep movsq
  ret

rotate_right:
  mov eax, edi
  mov ecx, esi
  ror eax, cl
  ret
hex_text:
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

# Above 2^63, halve with a sticky low bit so ties still round to even.
round_word:
  test rdi, rdi
  jns 1f
  mov rax, rdi
  shr rdi, 1
  and eax, 1
  or rdi, rax
  cvtsi2sd xmm0, rdi
  addsd xmm0, xmm0
  jmp 2f
1:
  cvtsi2sd xmm0, rdi
2:
  movq rax, xmm0
  ret

# Truncate a double to an integer. rdx requests a Nat result.
integer_part:
  xor eax, eax
  mov rcx, rdi
  shl rcx, 1
  shr rcx, 53
  cmp ecx, 2047
  je fallback
  sub ecx, 1023
  js 3f
  test rdi, rdi
  jns 1f
  test rdx, rdx
  jnz fallback
1:
  sub ecx, 52
  mov rax, rdi
  shl rax, 12
  shr rax, 12
  bts rax, 52
  test ecx, ecx
  jns 2f
  neg ecx
  shr rax, cl
  jmp 4f
2:
  cmp ecx, 8  # The significand has 53 bits.
  ja scaled_integer
  shl rax, cl
4:
  test rdi, rdi
  jns 3f
  neg rax
3:
  ret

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
decimal:
  mov rax, rdi
  mov rsi, rsp
  mov ecx, 10
1:
  xor edx, edx
  div rcx
  add dl, '0'
  dec rsi
  mov [rsi], dl
  test rax, rax
  jnz 1b
  test r8, r8
  jns 2f
  dec rsi
  mov byte ptr [rsi], '-'
2:
  mov rdx, rsp
  sub rdx, rsi
decimal_ready:
  test r9d, r9d
  jz write_all
  mov r12, rsi
  sub rsp, 32
  mov rsi, rdx
  call array
  mov rcx, r13
3:
  movzx edx, byte ptr [r12+rcx-1]
  mov [rax+rcx*8], rdx
  loop 3b
  add rsp, 32
  ret

large_decimal:
  call big_decimal
  jmp decimal_ready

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
failed:
  mov edi, 1
  mov eax, 60
  syscall

# Boolean lists keep their length in the first word and one byte per value.
repeat_bool:
  mov r12, rdi
  mov r13, rsi
  add rsi, 8
  jc failed
  call allocate
  mov [rdi], r13
  mov rax, r12
  mov r12, rdi
  add rdi, 8
  mov rcx, r13
  rep stosb
  mov rax, r12
  ret
set_bool:
  mov rax, rdi
  cmp rsi, [rdi]
  jae 1f
  mov [rdi+rsi+8], dl
1:
  ret
get_bool:
  mov rax, -1
  cmp rsi, [rdi]
  jae 1f
  movzx eax, byte ptr [rdi+rsi+8]
1:
  ret
count_true:
  mov rcx, [rdi]
  # Sum 16 flags at a time as distances from zero.
  pxor xmm0, xmm0
  pxor xmm2, xmm2
  cmp rcx, 16
  jb 2f
1:
  movdqu xmm1, [rdi+8]
  psadbw xmm1, xmm2
  paddq xmm0, xmm1
  add rdi, 16
  sub rcx, 16
  cmp rcx, 16
  jae 1b
2:
  movhlps xmm1, xmm0
  paddq xmm0, xmm1
  movq rax, xmm0
  jrcxz 2f
1:
  movzx edx, byte ptr [rdi+rcx+7]
  add rax, rdx
  dec rcx
  jnz 1b
2:
  ret

# rax / r14 returns the quotient in rax and the remainder in r14.
zero_divisor:
  xchg rax, r14
  ret
unsigned_div:
  test r14, r14
  jz zero_divisor
  push rdx
  xor edx, edx
  div r14
quotient_ready:
  mov r14, rdx
  pop rdx
  ret

# Print a binary64 value with rsi digits after the decimal point.
# Multiply the significand by 2^e, or by 5^(-e) and shift the decimal point.
print_fixed:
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
  jmp sign
nonfinite:
  lea rsi, [rip+nan_text]
  mov edx, 3
  shl rax, 12
  jnz write_all
  movabs rax, 0x7974696e69666e49
  mov [rsp-8], rax
  lea rdi, [rsp-8]
sign:
  mov rsi, rdi
  test r8, r8
  jns 2f
  dec rsi
  mov byte ptr [rsi], '-'
2:
  mov rdx, rsp
  sub rdx, rsi
  jmp write_all
nan_text:
  .ascii "NaN"

allocate:
  mov eax, 9
  xor edi, edi
  mov edx, 3
  mov r10d, 0x22
  mov r8, -1
  xor r9d, r9d
  syscall
  test rax, rax
  js failed
  # Large strided writes spend less time translating addresses on huge pages.
  mov rdi, rax
  mov eax, 28
  mov edx, 14  # madvise(MADV_HUGEPAGE), optional
  syscall
  ret

# Word arrays store the allocation size, previous array and element count.
repeat_word:
  mov r12, rdi
  call array
  mov rax, r12
  add rdi, 8
  mov rcx, r13
  rep stosq
  mov rax, [r15-40]
  ret

array:
  mov r13, rsi
  cmp rsi, 29
  ja 1f
  lea rdi, [r15-64]
  mov esi, 256
  jmp slab
1:
  mov rax, rsi
  shr rax, 59
  jnz failed
  lea rsi, [24+4095+rsi*8]
  and rsi, -4096  # Reuse all words in the last mapped page.
  mov rdi, [r15-48]
  test rdi, rdi
  jz 1f
  cmp [rdi], rsi
  jne 1f
  mov rax, [rdi+8]
  mov [r15-48], rax
  jmp 2f
1:
  call allocate
  mov [rdi], rsi
2:
link_array:
  mov rax, [r15-40]
  mov [rdi+8], rax
  add rdi, 16
  mov [r15-40], rdi
  mov [rdi], r13
  mov rax, rdi
  ret

# At each fold step only the next accumulator can refer to new arrays.
checkpoint:
  mov rax, [r15-40]
  ret
restore:
  mov r8, [r15-40]
  mov [r15-40], rdi
  mov r9, rdi
  mov r10, rsi
1:
  cmp r8, r9
  je 4f
  mov rax, r8
  mov r8, [rax-8]
  btr r8, 0
  jc 2f
  cmp rax, r10
  je 2f
  cmp rax, rdx
  jne 3f
2:
  mov rdi, [r15-40]
  mov [rax-8], rdi
  mov [r15-40], rax
  jmp 1b
3:
  lea rdi, [rax-16]
  mov rsi, [rdi]
  cmp rsi, 4096
  jae 7f
  mov rax, rdi
  and rax, -4096
  mov rcx, [rax+8]
  mov [rdi+8], rcx
  mov [rax+8], rdi
  test rcx, rcx
  jnz 1b
  mov rcx, [rax+16]
  mov rsi, [rcx]
  mov [rax], rsi
  mov [rcx], rax
  jmp 1b
7:
  # Recycle mappings of a single size. Other sizes go back to Linux.
  mov rcx, [r15-48]
  jrcxz 5f
  cmp [rcx], rsi
  jne 6f
5:
  mov [rdi+8], rcx
  mov [r15-48], rdi
  jmp 1b
6:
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
  rep movsq
  add rbx, 8
  jmp 3b
4:
  ret

# A list transformer can return a literal from the read-only image.
writable:
  cmp qword ptr [rdi-8], -1
  jne 1f
  push rsi
  push rdx
  call copy_list
  mov rdi, rax
  pop rdx
  pop rsi
1:
  ret

set_word:
  call writable
  mov rax, rdi
  cmp rsi, [rdi]
  jae 1f
  mov [rax+rsi*8+8], rdx
1:
  ret

swap:
  call writable
  mov rax, rdi
  cmp rsi, [rdi]
  jae 1f
  cmp rdx, [rdi]
  jae 1f
  mov rcx, [rax+rsi*8+8]
  mov rdi, [rax+rdx*8+8]
  mov [rax+rsi*8+8], rdi
  mov [rax+rdx*8+8], rcx
1:
  ret

append:
  call writable
  mov rbx, rsi
  mov rcx, [rdi]
  jrcxz 1f
  lea rsi, [rcx*8+24]
  cmp rsi, [rdi-16]
  mov rax, rdi
  jb 2f
1:
  lea rsi, [rcx*2+8]
  call copy_words
  mov rcx, [r12]
2:
  mov [rax+rcx*8+8], rbx
  inc rcx
  mov [rax], rcx
  ret

copy_list:
  mov rsi, [rdi]
copy_words:
  mov r12, rdi
  call array
  add rdi, 8
  lea rsi, [r12+8]
  mov rcx, [r12]
  rep movsq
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

# Immutable word lists. The shared copy loop leaves rax pointing to the result.
cons:
  mov r12, rdi
  mov rbx, rsi
  mov rsi, [rbx]
  inc rsi
  call array
  mov [rdi+8], r12
  add rdi, 16
  jmp copy_right
concat:
  mov r12, rdi
  mov rbx, rsi
  mov rsi, [rbx]
  add rsi, [r12]
  call array
  add rdi, 8
  mov rcx, [r12]
  lea rsi, [r12+8]
  rep movsq
copy_right:
  mov rcx, [rbx]
  lea rsi, [rbx+8]
  rep movsq
  ret
slice:
  mov r12, rdi
  mov rsi, [rdi]
  dec rsi
  call array
  add rdi, 8
  mov rcx, r13
  lea rsi, [r12+16]
  rep movsq
  ret

# Records and short arrays have separate slabs. The first three words
# of a page link to the next page, the first free slot and the pool.
record:
  mov r13, rdi
  lea rdi, [r15-56]
slab:
  push r12
  mov r12, rdi
  mov rdi, [r12]
  test rdi, rdi
  jnz 2f
  push rsi
  # Keep free slots on their own page so later traversals stay local.
  mov esi, 4096
  call allocate
  lea rax, [rdi+4096]
  pop rsi
  lea rcx, [rdi+24]
  xor edx, edx
1:
  sub rax, rsi
  cmp rax, rcx
  jb 3f
  mov [rax], rsi
  mov [rax+8], rdx
  mov rdx, rax
  jmp 1b
3:
  mov [rdi+8], rdx
  mov [rdi+16], r12
  mov [r12], rdi
2:
  mov rcx, rdi
  mov rdi, [rcx+8]
  mov rax, [rdi+8]
  mov [rcx+8], rax
  test rax, rax
  jnz 1f
  mov rax, [rcx]
  mov [r12], rax
1:
  pop r12
  jmp link_array

keep_records:
  mov rcx, [rdi]
  jrcxz 2f
1:
  push rdi
  mov rdi, [rdi+rcx*8]
  call keep_record
  pop rdi
  loop 1b
2:
  ret

# Mark the low bit of the link until restore visits the allocation.
keep_record:
  or byte ptr [rdi-8], 1
  mov rax, [rdi]
1:
  test rax, rax
  jz 3f
  bsf rdx, rax
  btr rax, rdx
  mov rdx, [rdi+rdx*8+8]
  cmp qword ptr [rdx-8], -1  # static list
  je 1b
  or byte ptr [rdx-8], 1
  jmp 1b
3:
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
  call array
  mov rsi, r12
  add rdi, 8
  mov rcx, r13
  rep movsq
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
read_all:
  mov qword ptr [rdi], 0  # No line or encoding boundaries in raw mode.
read_line:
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
  cmp qword ptr [rbx], 0
  je 4f
  cmp esi, 10
  je line_end
4:
  mov rdi, r14
  call append
  mov r14, rax
  jmp 1b
last_line:
  cmp qword ptr [rbx], 0
  je return_line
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
