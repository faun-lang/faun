# The entry of a program, and calls from compiled code into the runtime.
# Compiled code expects a call to change nothing but rax, r14 and the flags.
.intel_syntax noprefix
.section .start, "ax"
.globl _start
_start:
  mov [args], rsp
  call setup
  mov rsp, rax
  mov rax, 0x10000000
  call rax
  xor edi, edi
  mov eax, 231
  syscall

.macro save
  push rdi
  push rsi
  push rdx
  push rcx
  push r8
  push r9
  push r10
  push r11
.endm
.macro load
  pop r11
  pop r10
  pop r9
  pop r8
  pop rcx
  pop rdx
  pop rsi
  pop rdi
.endm
.macro restore
  load
  ret
.endm

# Two arguments in rax and r14, and one result in rax.
.macro value name
.globl at_\name
at_\name:
  save
  mov rdi, rax
  mov rsi, r14
  call \name
  restore
.endm
# Arguments and results in memory above the return address.
.macro block name
.globl at_\name
at_\name:
  save
  lea rdi, [rsp+72]
  call \name
  restore
.endm

.text
value nat_of
value nat_low
value nat_add
value nat_sub
value nat_mul
value nat_div
value nat_rem
value nat_and
value nat_or
value nat_xor
value nat_pow
block push
block append
block replace
block concat
block reverse_onto
block argument_count
block argument_byte
block host_exit
block host_write
block host_poll
block host_read
block host_size
block host_open
block host_control
block host_close
block keep

# Compare two naturals and set the flags as `cmp` does.
.globl at_nat_order
at_nat_order:
  save
  mov rdi, rax
  mov rsi, r14
  call nat_order
  load
  cmp al, 1
  ret

# Allocate a cell. r14 is half its size, which is a multiple of 16 up to 512.
.globl at_cell
at_cell:
  mov rax, [lists+r14]
  test rax, rax
  jz 1f
  push [rax]
  pop [lists+r14]
  ret
1:
  save
  lea rdi, [r14+r14]
  call cell
  restore

# Give back the object in rax. Its count is zero.
.globl at_destroy
at_destroy:
  cmp rax, 0x40000000
  jb 1f
  cmp qword ptr [rax+8], 0
  jne 1f
  movzx r14d, word ptr [rax+6]
  cmp r14d, 61
  ja 1f
  add r14d, 3
  shr r14d, 1
  push [lists+r14*8]
  pop [rax]
  mov [lists+r14*8], rax
  ret
1:
  save
  mov rdi, rax
  call destroy
  restore
.section .note.GNU-stack,"",@progbits
