# Small arrays, records and large integers share one arena.
# Allocate rcx words plus a header. Return its address in rdi. The caller
# may overwrite the count, or shorten the most recent allocation.
allocate_words:
  call reserve_words
  mov [r15+cursor], rax
  mov [rdi], rcx
  ret
reserve_words:
  mov rdi, [r15+cursor]
  lea rax, [rdi+rcx*8+8]
  cmp rax, [r15+limit]
  ja 1f
  ret
1:
  .irp reg, rsi,rdx,rcx,r8,r9,r10,r11
    push \reg
  .endr
  mov rax, rcx
  shr rax, 40
  jnz failed
  lea rsi, [rcx*8+8+4095]
  and rsi, -4096
  # Each mapping is at least as long as all before it, so that a large heap
  # gets huge pages.
  mov rax, [r15+mapped]
  cmp rax, 1<<20
  ja 1f
  mov eax, 1<<20
1:
  cmp rsi, rax
  cmovb rsi, rax
  add [r15+mapped], rsi
  call allocate
  mov [r15+cursor], rdi
  add rdi, rsi
  mov [r15+limit], rdi
  .irp reg, r11,r10,r9,r8,rcx,rdx,rsi
    pop \reg
  .endr
  jmp reserve_words

zero_words:
  call allocate_words
  push rdi
  push rcx
  add rdi, 8
  xor eax, eax
  rep stosq
  pop rcx
  pop rdi
  ret

# Only rax and r14 are scratch.
invalid:
  ud2

allocate:
  push r8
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
  pop r8
  ret

failed:
  mov edi, 1
  mov eax, 60
  syscall
