# Linux x86-64. Only rax and r14 are scratch. r15 points to argc on
# the initial stack. The four words below it start at zero.
.intel_syntax noprefix
.text
.set free, -8
.set cursor, -16
.set limit, -24
.set live, -32
table:
  .long alloc-table, retain-table, release-table, recycle-table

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
  mov rax, [r15+cursor]
  cmp rax, [r15+limit]
  je grow
advance:
  lea r14, [rax+32]
  mov [r15+cursor], r14
  ret
grow:
  push rdi
  push rsi
  push rdx
  push rcx
  push r8
  push r9
  push r10
  push r11
  mov eax, 9
  xor edi, edi
  mov esi, 65536
  mov edx, 3
  mov r10d, 0x8022  # MAP_PRIVATE | MAP_ANONYMOUS | MAP_POPULATE
  mov r8, -1
  xor r9d, r9d
  syscall
  pop r11
  pop r10
  pop r9
  pop r8
  pop rcx
  pop rdx
  pop rsi
  pop rdi
  test rax, rax
  js invalid
  lea r14, [rax+65536]
  mov [r15+limit], r14
  jmp advance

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
