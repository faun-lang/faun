# Integers of any size, assembled after host.s. A small number is a machine
# word in -2^61..2^61. Any other is the address of its digits plus a tag that
# holds the sign. The digits are a count and that many words, least
# significant first and with no leading zeros. They stay until process exit.
#
# Operands arrive in rax and r14 and the result leaves in rax. All other
# registers keep their values, so compiled code can call these from anywhere.
.set big_cursor, -64
.set big_limit, -72
.set positive, 4  # the four highest bits of a pointer
.set negative, 9

.macro operation name
\name:
  push rdi
  lea rdi, [rip+\name\()_body]
  jmp operate
.endm
operation exact_add
operation exact_sub
operation natural_sub
operation exact_mul
operation divide_big
operation remainder_big
operation exact_and
operation exact_or
operation exact_xor
operation exact_shl
operation exact_shr
operation exact_compare
operation low_word
operation exact_double

# Call a body with the digits of the operands in rsi and rbx and their signs
# in r8 and r9. It can use every register except rbp and r15. Here rbp points
# to 128 bytes. The first 32 can hold the digits of small operands.
.set left, 32     # the operands as they arrived
.set right, 40
.set quotient, 48
.set remainder, 56
.set shift, 64
.set divisor, 72
operate:
  push rsi
  push rdx
  push rcx
  push rbx
  push rbp
  push r8
  push r9
  push r10
  push r11
  push r12
  push r13
  sub rsp, 128
  mov rbp, rsp
  mov [rbp+left], rax
  mov [rbp+right], r14
  mov rcx, rbp
  call unpack
  mov rsi, rax
  mov r8, rdx
  mov rax, r14
  lea rcx, [rbp+16]
  call unpack
  mov rbx, rax
  mov r9, rdx
  call rdi
  lea rsp, [rsp+128]  # Keep the flags of a comparison.
  pop r13
  pop r12
  pop r11
  pop r10
  pop r9
  pop r8
  pop rbp
  pop rbx
  pop rcx
  pop rdx
  pop rsi
  pop rdi
  ret

# Return the digits of rax, stored at rcx if it's small, and its sign in rdx.
unpack:
  mov rdx, rax
  shr rdx, 63
  push rcx
  imul rcx, rax, 4
  pop rcx
  jno 1f
  shl rax, 16
  shr rax, 16
  ret
1:
  test rdx, rdx
  jz 2f
  neg rax
2:
  mov [rcx+8], rax
  neg rax  # Set the carry unless the number is zero.
  mov eax, 0
  adc eax, 0
  mov [rcx], rax
  mov rax, rcx
  ret

# Make room for rcx digits at rdi. Changes rax. The next allocation starts
# after them unless `finish` finds that they need less.
allocate_digits:
  call reserve_digits
  mov [r15+big_cursor], rax
  mov [rdi], rcx
  ret
reserve_digits:
  mov rdi, [r15+big_cursor]
  lea rax, [rdi+rcx*8+8]
  cmp rax, [r15+big_limit]
  ja 1f
  ret
1:
  push rsi
  push rdx
  push rcx
  push r8
  push r9
  push r10
  push r11
  mov rax, rcx
  shr rax, 40
  jnz failed
  lea rsi, [rcx*8+8+4095]
  and rsi, -4096
  mov eax, 1<<20
  cmp rsi, rax
  cmovb rsi, rax
  mov eax, 9
  xor edi, edi
  mov edx, 3
  mov r10d, 0x22
  mov r8, -1
  xor r9d, r9d
  syscall
  test rax, rax
  js failed
  mov [r15+big_cursor], rax
  add rax, rsi
  mov [r15+big_limit], rax
  pop r11
  pop r10
  pop r9
  pop r8
  pop rcx
  pop rdx
  pop rsi
  jmp reserve_digits

zero_digits:
  call allocate_digits
  push rdi
  push rcx
  add rdi, 8
  xor eax, eax
  rep stosq
  pop rcx
  pop rdi
  ret

# Return the number with the digits at rdi and the sign rdx. Changes rcx.
seal:
  mov rcx, [rdi]
1:
  jrcxz 5f
  cmp qword ptr [rdi+rcx*8], 0
  jne 2f
  dec rcx
  jmp 1b
2:
  mov [rdi], rcx
  dec rcx
  jnz 4f
  mov rax, [rdi+8]
  lea rcx, [rax-1]
  test rdx, rdx  # The range includes -2^61 but not 2^61.
  cmovz rcx, rax
  shr rcx, 61
  jnz 4f
  test rdx, rdx
  jz 3f
  neg rax
3:
  ret
4:
  mov ecx, negative
  mov eax, positive
  test rdx, rdx
  cmovz ecx, eax
  shl rcx, 60
  lea rax, [rcx+rdi]
  ret
5:
  xor eax, eax
  ret

# Seal the last allocation and free what the number doesn't need.
finish:
  call seal
  imul rcx, rax, 4
  mov rcx, rdi
  jno 1f
  mov rcx, [rdi]
  lea rcx, [rdi+rcx*8+8]
1:
  mov [r15+big_cursor], rcx
  ret

zero:
  xor eax, eax
  ret

natural_sub_body:
  call exact_sub_body
  test rax, rax
  js zero
  ret
exact_sub_body:
  xor r9d, 1
exact_add_body:
  cmp r8, r9
  je add_digits
  call compare_digits
  je zero
  ja 1f
  xchg rsi, rbx
  mov r8, r9
1:
  # The left number has the larger magnitude.
  mov rcx, [rsi]
  call allocate_digits
  mov r11, [rbx]
  sub rcx, r11
  xor edx, edx
  test r11, r11
  jz 3f
2:
  mov rax, [rsi+rdx*8+8]
  sbb rax, [rbx+rdx*8+8]
  mov [rdi+rdx*8+8], rax
  inc rdx
  dec r11
  jnz 2b
3:
  jrcxz 5f
4:
  mov rax, [rsi+rdx*8+8]
  sbb rax, 0
  mov [rdi+rdx*8+8], rax
  inc rdx
  dec rcx
  jnz 4b
5:
  mov rdx, r8
  jmp finish

add_digits:
  mov rcx, [rsi]
  cmp rcx, [rbx]
  jae 1f
  xchg rsi, rbx
  mov rcx, [rsi]
1:
  inc rcx
  call allocate_digits
  dec rcx
  mov r11, [rbx]
  sub rcx, r11
  xor edx, edx
  test r11, r11
  jz 3f
2:
  mov rax, [rsi+rdx*8+8]
  adc rax, [rbx+rdx*8+8]
  mov [rdi+rdx*8+8], rax
  inc rdx
  dec r11
  jnz 2b
3:
  jrcxz 5f
4:
  mov rax, [rsi+rdx*8+8]
  adc rax, 0
  mov [rdi+rdx*8+8], rax
  inc rdx
  dec rcx
  jnz 4b
5:
  mov eax, 0
  adc eax, 0
  mov [rdi+rdx*8+8], rax
  mov rdx, r8
  jmp finish

# Return the flags of an unsigned comparison.
compare_digits:
  mov rcx, [rsi]
  cmp rcx, [rbx]
  jne 2f
1:
  jrcxz 2f
  mov rax, [rsi+rcx*8]
  cmp rax, [rbx+rcx*8]
  jne 2f
  dec rcx
  jmp 1b
2:
  ret

# Return the flags of a signed comparison.
exact_compare_body:
  mov rax, r9
  sub rax, r8
  jnz 1f
  call compare_digits
  seta al
  setb cl
  movzx eax, al
  movzx ecx, cl
  sub rax, rcx
  test r8, r8
  jz 1f
  neg rax
1:
  cmp rax, 0
  ret

exact_mul_body:
  mov r10, [rsi]
  mov r11, [rbx]
  test r10, r10
  jz zero
  test r11, r11
  jz zero
  xor r8, r9
  lea rcx, [r10+r11]
  call zero_digits
  xor r12d, r12d
1:
  mov rcx, [rsi+r12*8+8]
  lea r9, [rdi+r12*8+8]
  xor r13d, r13d
  xor r14d, r14d
2:
  mov rax, [rbx+r14*8+8]
  mul rcx
  add rax, r13
  adc rdx, 0
  add [r9+r14*8], rax
  adc rdx, 0
  mov r13, rdx
  inc r14
  cmp r14, r11
  jb 2b
  mov [r9+r14*8], r13
  inc r12
  cmp r12, r10
  jb 1b
  mov rdx, r8
  jmp finish

# rax / r14 returns the quotient in rax and the remainder in r14. Dividing by
# zero gives zero and leaves the dividend.
unsigned_exact:
  push rcx
  mov rcx, rax
  or rcx, r14
  shr rcx, 61
  pop rcx
  jnz divide_big
  jmp unsigned_div
signed_exact:
  push rcx
  imul rcx, rax, 4
  jo 1f
  imul rcx, r14, 4
  jo 1f
  pop rcx
  cmp r14, 1  # -2^61 / -1 is out of range.
  jb zero_divisor
  cmp r14, -1
  je divide_big
  push rdx
  cqo
  idiv r14
  test rdx, rdx
  jns quotient_ready
  # The remainder is nonnegative for either sign of the divisor.
  test r14, r14
  js 2f
  add rdx, r14
  dec rax
  jmp quotient_ready
2:
  sub rdx, r14
  inc rax
  jmp quotient_ready
1:
  pop rcx
  jmp divide_big

remainder_big_body:
  call divide_big_body
  mov rax, r14
  ret
divide_big_body:
  mov r14, [rbp+left]
  mov r10, [rsi]
  mov r11, [rbx]
  test r11, r11
  jz zero
  lea rcx, [r10+r11+4]
  add rcx, rcx
  call reserve_digits  # Keep all of these in one block.
  lea rcx, [r10+1]
  call zero_digits
  mov [rbp+quotient], rdi
  lea rcx, [r10+r11+1]
  call zero_digits
  mov [rbp+remainder], rdi
  cmp r10, r11
  jb smaller
  cmp r11, 1
  ja long_division

  mov rcx, [rbx+8]
  mov r12, [rbp+quotient]
  xor edx, edx
1:
  mov rax, [rsi+r10*8]
  div rcx
  mov [r12+r10*8], rax
  dec r10
  jnz 1b
  mov [rdi+8], rdx
  jmp divided
smaller:
  test r10, r10
  jz divided
  mov rax, [rsi+r10*8]
  mov [rdi+r10*8], rax
  dec r10
  jmp smaller

# Knuth's algorithm D. The shift sets the highest bit of the divisor, so that
# an estimate from its two highest digits is at most one too large.
long_division:
  mov rax, [rbx+r11*8]
  bsr rcx, rax
  xor ecx, 63
  mov [rbp+shift], rcx
  mov r9, rsi
  mov r12, r10
  call shift_digits
  lea rcx, [r11+1]
  call allocate_digits
  mov rcx, [rbp+shift]
  mov r9, rbx
  mov r12, r11
  call shift_digits
  lea r13, [rdi+8]
  mov r8, [rdi+r11*8]
  mov rsi, [rbp+remainder]
  add rsi, 8
  mov r12, r10
  sub r12, r11
next_digit:
  lea r9, [rsi+r12*8]
  mov rdx, [r9+r11*8]
  mov rax, [r9+r11*8-8]
  cmp rdx, r8
  jb 1f
  mov rdi, -1
  mov r10, rax
  add r10, r8
  jc 4f
  jmp 2f
1:
  div r8
  mov rdi, rax
  mov r10, rdx
2:
  mov rax, rdi
  mul qword ptr [r13+r11*8-16]
  cmp rdx, r10
  jb 4f
  ja 3f
  cmp rax, [r9+r11*8-16]
  jbe 4f
3:
  dec rdi
  add r10, r8
  jnc 2b
4:
  xor ecx, ecx
  xor r10d, r10d
5:
  mov rax, [r13+rcx*8]
  mul rdi
  add rax, r10
  adc rdx, 0
  sub [r9+rcx*8], rax
  adc rdx, 0
  mov r10, rdx
  inc rcx
  cmp rcx, r11
  jb 5b
  sub [r9+r11*8], r10
  jnc 7f
  # The estimate was one too large. Add the divisor back.
  dec rdi
  mov r10, r11
  xor ecx, ecx
6:
  mov rax, [r13+rcx*8]
  adc [r9+rcx*8], rax
  inc rcx
  dec r10
  jnz 6b
  adc qword ptr [r9+r11*8], 0
7:
  mov rax, [rbp+quotient]
  mov [rax+r12*8+8], rdi
  dec r12
  jns next_digit
  mov rcx, [rbp+shift]
  xor r12d, r12d
8:
  mov rdx, [rsi+r12*8+8]
  shrd [rsi+r12*8], rdx, cl
  inc r12
  cmp r12, r11
  jb 8b

divided:
  mov r8, [rbp+left]
  mov r9, [rbp+right]
  mov rsi, [rbp+quotient]
  mov rdi, [rbp+remainder]
  test r8, r8
  jns 4f
  mov rcx, r11
1:
  cmp qword ptr [rdi+rcx*8], 0
  jne 2f
  loop 1b
  jmp 4f
2:
  # Round the quotient away from zero to get a nonnegative remainder.
  mov rcx, rsi
5:
  add rcx, 8
  add qword ptr [rcx], 1
  jc 5b
  mov rcx, r11
  xor edx, edx
3:
  mov rax, [rbx+rdx*8+8]
  sbb rax, [rdi+rdx*8+8]
  mov [rdi+rdx*8+8], rax
  inc rdx
  dec rcx
  jnz 3b
4:
  mov rdx, r8
  xor rdx, r9
  shr rdx, 63
  mov rdi, rsi
  call seal
  mov rbx, rax
  mov rdi, [rbp+remainder]
  xor edx, edx
  call finish
  mov r14, rax
  mov rax, rbx
  # With a small quotient and remainder, nothing is left to keep.
  imul rcx, rax, 4
  jo 6f
  imul rcx, r14, 4
  jo 6f
  mov [r15+big_cursor], rsi
6:
  ret

# Write r12 digits from r9 to rdi, shifted up by cl bits, and one more digit.
shift_digits:
  xor eax, eax
1:
  mov rdx, [r9+r12*8]
  shld rax, rdx, cl
  mov [rdi+r12*8+8], rax
  mov rax, rdx
  dec r12
  jnz 1b
  shl rax, cl
  mov [rdi+8], rax
  ret

.macro bitwise name, instruction
exact_\name\()_body:
  call align_digits
1:
  xor eax, eax
  cmp rdx, r11
  jae 2f
  mov rax, [rbx+rdx*8+8]
2:
  \instruction rax, [rsi+rdx*8+8]
  mov [rdi+rdx*8+8], rax
  inc rdx
  cmp rdx, rcx
  jb 1b
  xor edx, edx
  jmp finish
.endm
bitwise and, and
bitwise or, or
bitwise xor, xor

# Put the longer operand on the left and make room for a result as long.
# One of them isn't small, so there is a digit.
align_digits:
  mov rcx, [rsi]
  cmp rcx, [rbx]
  jae 1f
  xchg rsi, rbx
  mov rcx, [rsi]
1:
  mov r11, [rbx]
  xor edx, edx
  jmp allocate_digits

exact_shl_body:
  mov r10, [rsi]
  test r10, r10
  jz zero
  mov r11, [rbp+right]
  mov rax, r11
  shr rax, 45
  jnz failed
  shr r11, 6
  lea rcx, [r10+r11+1]
  call zero_digits
  mov rbx, rdi
  lea rdi, [rdi+r11*8]
  mov rcx, [rbp+right]
  mov r9, rsi
  mov r12, r10
  # A small operand has no digit below its first to read.
  call shift_digits
  mov rdi, rbx
  xor edx, edx
  jmp finish

exact_shr_body:
  mov r11, [rbp+right]
  shr r11, 6
  mov rcx, [rsi]
  sub rcx, r11
  jbe zero
  call allocate_digits
  lea rsi, [rsi+r11*8+8]
  mov r10, rcx
  mov rcx, [rbp+right]
  xor r12d, r12d
1:
  mov rax, [rsi+r12*8]
  inc r12
  xor edx, edx
  cmp r12, r10
  jae 2f
  mov rdx, [rsi+r12*8]
2:
  shrd rax, rdx, cl
  mov [rdi+r12*8], rax
  cmp r12, r10
  jb 1b
  xor edx, edx
  jmp finish

low_word_body:
  mov rax, [rsi+8]
  test r8, r8
  jz 1f
  neg rax
1:
  ret

# A machine word of at least 2^61 as a natural.
word_natural:
  push rdi
  push rcx
  mov r14, rax
  mov ecx, 1
  call allocate_digits
  mov [rdi+8], r14
  mov eax, positive
  shl rax, 60
  add rax, rdi
  pop rcx
  pop rdi
  ret

# Return the bits of the nearest double. Halve the highest 64 bits with a
# sticky low bit, as round_word does, then adjust the exponent.
exact_double_body:
  mov r10, [rsi]
  mov rax, [rsi+r10*8]
  bsr rcx, rax
  xor ecx, 63
  xor edx, edx
  cmp r10, 1
  je 1f
  mov rdx, [rsi+r10*8-8]
1:
  shld rax, rdx, cl
  shl rdx, cl
  mov r11, rdx
  mov r12, r10
2:
  sub r12, 2
  jle 3f
  inc r12
  or r11, [rsi+r12*8-8]
  jmp 2b
3:
  mov rdx, rax
  and edx, 1
  shr rax, 1
  or r11, rdx
  jz 4f
  or rax, 1
4:
  sub rsp, 16
  movdqu [rsp], xmm0
  cvtsi2sd xmm0, rax
  movq rax, xmm0
  movdqu xmm0, [rsp]
  add rsp, 16
  dec r10
  shl r10, 6
  sub r10, rcx
  inc r10
  mov rdx, rax
  shr rdx, 52
  add rdx, r10
  cmp rdx, 2047
  jl 5f
  mov eax, 2047
  shl rax, 52
  jmp 6f
5:
  shl r10, 52
  add rax, r10
6:
  shl r8, 63
  or rax, r8
  ret

# The routines below serve host.s and can change any register.

# A double's significand rax times 2^rcx, with the sign of rdi.
scaled_integer:
  mov r8, rax
  mov r9, rdi
  mov r10, rcx
  shr rcx, 6
  mov r11, rcx
  add rcx, 2
  call zero_digits
  mov rcx, r10
  xor eax, eax
  shld rax, r8, cl
  shl r8, cl
  mov [rdi+r11*8+8], r8
  mov [rdi+r11*8+16], rax
  mov rdx, r9
  shr rdx, 63
  jmp finish

# Parse r8 decimal digits at rdi.
parse_digits:
  mov r9, rdi
  mov rax, r8
  shr rax, 4
  lea rcx, [rax+1]
  call allocate_digits
  xor r10d, r10d
  mov r12d, 10
1:
  movzx r11d, byte ptr [r9]
  sub r11d, '0'
  inc r9
  xor ecx, ecx
2:
  cmp rcx, r10
  jae 3f
  mov rax, [rdi+rcx*8+8]
  mul r12
  add rax, r11
  adc rdx, 0
  mov [rdi+rcx*8+8], rax
  mov r11, rdx
  inc rcx
  jmp 2b
3:
  test r11, r11
  jz 4f
  mov [rdi+rcx*8+8], r11
  inc r10
4:
  dec r8
  jnz 1b
  mov [rdi], r10
  xor edx, edx
  jmp finish

# Write the decimal digits of rdi before rsi and return their start in rsi.
# Return their length in rdx and the sign bit of r8. Each division by 10^19
# gives 19 digits.
big_decimal:
  mov r8, rdi
  shl rdi, 16
  shr rdi, 16
  mov rsi, rdi
  mov r10, [rsi]
  lea rcx, [r10+r10*2+3]
  add rcx, r10
  call reserve_digits
  mov rbx, rdi  # Nothing is left to keep at the end.
  mov rcx, r10
  call allocate_digits
  push rdi
  add rdi, 8
  add rsi, 8
  rep movsq
  pop r12
  lea rcx, [r10+r10*2+1]
  call allocate_digits
  lea rsi, [rdi+rcx*8+8]
  mov r13, rsi
  movabs r11, 10000000000000000000
1:
  mov rcx, r10
  xor edx, edx
2:
  mov rax, [r12+rcx*8]
  div r11
  mov [r12+rcx*8], rax
  dec rcx
  jnz 2b
  cmp qword ptr [r12+r10*8], 1
  sbb r10, 0
  mov rax, rdx
  mov ecx, 19
  mov edi, 10
3:
  xor edx, edx
  div rdi
  add dl, '0'
  dec rsi
  mov [rsi], dl
  dec ecx
  test rax, rax
  jnz 3b
  test r10, r10
  jz 5f
  jrcxz 1b
4:
  dec rsi
  mov byte ptr [rsi], '0'
  loop 4b
  jmp 1b
5:
  mov [r15+big_cursor], rbx
  test r8, r8
  jns 6f
  dec rsi
  mov byte ptr [rsi], '-'
6:
  mov rdx, r13
  sub rdx, rsi
  ret
