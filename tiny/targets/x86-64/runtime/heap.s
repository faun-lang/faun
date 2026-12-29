# Small arrays, records, recursive cells and large integers share one arena.
# Allocate rcx words plus a header. Return its address in rdi. The caller
# may overwrite the count, or shorten the most recent allocation.
heap_start:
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
  mov eax, 1<<20
  cmp rsi, rax
  cmovb rsi, rax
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
# A cell is a count, a child bitmap and up to three payload words.
# Freed cells link through the first field. The caller sets the header.
alloc:
  inc qword ptr [r15+live]
  mov rax, [r15+free]
  test rax, rax
  jz bump
  mov r14, [rax+8]
  mov [r15+free], r14
  ret
bump:
  push rdi
  push rcx
  mov ecx, 3
  call allocate_words
  mov rax, rdi
  pop rcx
  pop rdi
  ret

# Opening a unique node transfers its children. For a shared node,
# each extracted child needs another reference.
.macro copy_ref
  test rax, rax
  jz 1f
  cmp dword ptr [rax], 0
  je invalid
  add dword ptr [rax], 1
  jc invalid
1:
.endm
recycle:
  sub dword ptr [rax], 1
  jb invalid
  jz put
  mov r14, rax
  .irp i, 0,1,2
    test byte ptr [r14+4], (1<<\i)
    jz 1f
    mov rax, [r14+8+8*\i]
    copy_ref
  1:
  .endr
  ret
retain:
  copy_ref
  ret
invalid:
  ud2
put:
  dec qword ptr [r15+live]
  mov r14, [r15+free]
  mov [rax+8], r14
  mov [r15+free], rax
  ret

# Pending children live on the machine stack. A chain needs constant space.
release:
  test rax, rax
  jz 3f
  push rcx
  mov rcx, rsp
1:
  sub dword ptr [rax], 1
  jb invalid
  jnz next
  .irp i, 0,1,2
    test byte ptr [rax+4], (1<<\i)
    jz 2f
    push qword ptr [rax+8+8*\i]
  2:
  .endr
  call put
next:
  cmp rsp, rcx
  je done
  pop rax
  test rax, rax
  jz next
  jmp 1b
done:
  pop rcx
3:
  ret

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
