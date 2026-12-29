# Free allocations that nothing can reach, once the heap has doubled since the
# last time. Any word on the stack, in a register or in a reachable allocation
# can be a pointer to one, and so can an address inside one.
#
# Values of data types are cells, which only this file frees. A cell contains a
# tag and its fields, and a pointer to it is 8 less than its address. Cells of
# one size share chunks of 64 KB, and the collector marks them in a table.
#
# Other small allocations share pages by size. Both are in one reserved region:
.set CHUNKS, 1 << 20  # each chunk's cell size and number of marked cells
.set PAGES, 1 << 23  # the size of the allocations in each page
.set LARGE, 1 << 27  # the large allocations in order of address
.set VISIT, 1 << 28  # a stack of the allocations to visit
.set MARKS, 1 << 33  # a byte for each word of the cells
.set SMALL, 1 << 34
.set CELLS, 1 << 35
.set END, 1 << 36
# It starts with 16 bytes per cell size, for the next free cell and the end of
# the free cells that follow it. A size is odd in CHUNKS once its free cells
# are in use.
.set LEAST, 512
.set UNTIL_CELLS, 1 << 30  # more pages than a program can allocate

collect_start:
reserve:
  mov eax, 9
  xor edi, edi
  movabs rsi, END
  mov edx, 3
  mov r10d, 0x4022  # MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
  mov r8, -1
  xor r9d, r9d
  syscall
  test rax, rax
  js failed
  mov qword ptr [r15+budget], LEAST + UNTIL_CELLS
  mov [r15+region], rax
  movabs rcx, SMALL
  add rax, rcx
  mov [r15+pages], rax
  ret

# Let the collector run. A program calls this before it leaves allocations to
# the collector, and the first cell does too.
collects:
  cmp qword ptr [r15+region], 0
  jne 1f
  call reserve
1:
  cmp qword ptr [r15+budget], UNTIL_CELLS / 2
  jl 1f
  sub qword ptr [r15+budget], UNTIL_CELLS
1:
  ret

# Start a loop that traces its state only after allocating as much as the state
# contained the last time. The checkpoint is a list with the total to wait for.
# Only a previous loop can have left garbage past its last trace.
mark:
  cmp byte ptr [r15+traced], 0
  je 1f
  call collects
1:
  mov byte ptr [r15+traced], 1
  mov esi, 1
  mov r8d, 8
  call array
  mov rcx, [r15+total]
  add rcx, 4096
  mov [rax+8], rcx
  ret
# The state is rsi and rdx, and their shapes are rcx and rbx.
reclaim:
  mov rax, [r15+total]
  cmp rax, [rdi+8]
  jb 3f
  push rdi
  push rdx
  push rsi
  push rbx
  cmp ecx, 1
  jb 1f
  mov rdi, rsi
  mov esi, ecx
  call keep
1:
  pop rsi
  mov rdi, [rsp+8]
  cmp esi, 1
  jb 1f
  call keep
1:
  pop rsi
  pop rdx
  mov rdi, [rsp]
  call restore
  pop rdi
  add r11, 4096
  add r11, [r15+total]
  mov [rdi+8], r11
3:
  ret

# Allocate a cell of rdi bytes. This changes only rax, rcx, rsi and rdi.
cell:
  mov rsi, rdi
.ifdef STRESS
  cmp qword ptr [r15+region], 0
  je 1f
  call collect
1:
.endif
2:
  mov rdi, [r15+region]
  test rdi, rdi
  jz 1f
  mov rax, [rdi+rsi*2]
  lea rcx, [rax+rsi]
  cmp rcx, [rdi+rsi*2+8]
  ja 1f
  mov [rdi+rsi*2], rcx
  sub rax, 8
  ret
1:
  .irp reg, rdx,rsi,r8,r9,r10,r11
    push \reg
  .endr
  call free_cells
  .irp reg, r11,r10,r9,r8,rsi,rdx
    pop \reg
  .endr
  jmp 2b

# Find the next free cells of rsi bytes, from rdx up to the end that follows.
free_cells:
  mov rdi, [r15+region]
  test rdi, rdi
  jnz 1f
  push rsi
  call reserve
  pop rsi
  mov rdi, [r15+region]
1:
  movabs r9, CELLS
  add r9, rdi
  movabs r10, MARKS
  add r10, rdi
  xor r11d, r11d
  mov rdx, [rdi+rsi*2+8]
  test rdx, rdx
  jz 5f
  mov r11, rdx
  sub r11, r9
  dec r11
  shr r11, 16
2:
  # The last place in this chunk where a cell can start
  lea r8, [r11+1]
  shl r8, 16
  add r8, r9
  sub r8, rsi
3:
  cmp rdx, r8
  ja 4f
  mov rax, rdx
  sub rax, r9
  shr rax, 3
  cmp byte ptr [r10+rax], 0
  je 1f
  add rdx, rsi
  jmp 3b
1:
  mov [rdi+rsi*2], rdx
1:
  add rdx, rsi
  cmp rdx, r8
  ja 1f
  mov rax, rdx
  sub rax, r9
  shr rax, 3
  cmp byte ptr [r10+rax], 0
  je 1b
1:
  mov [rdi+rsi*2+8], rdx
  ret
4:
  inc r11
5:
  mov rcx, [r15+chunks]
1:
  cmp r11, rcx
  jae 6f
  cmp word ptr [rdi+r11*4+CHUNKS], si
  je 1f
  inc r11
  jmp 1b
1:
  inc word ptr [rdi+r11*4+CHUNKS]
  mov rdx, r11
  shl rdx, 16
  add rdx, r9
  jmp 2b

  # No chunk of this size is left. Take an empty one.
6:
  mov r11, [r15+empty]
1:
  cmp r11, rcx
  jae 1f
  inc r11
  cmp word ptr [rdi+r11*4+CHUNKS-4], 0
  jne 1b
  mov [r15+empty], r11
  dec r11
  jmp 7f
1:
  mov [r15+empty], r11
  sub qword ptr [r15+budget], 16
  jns 1f
  call collect
  jmp free_cells
1:
  cmp rcx, (END - CELLS) >> 16
  jae failed
  inc qword ptr [r15+chunks]
  call collects
  push rdi
  push rsi
  mov rdi, r11
  shl rdi, 16
  add rdi, r9
  push r11
  mov eax, 28
  mov esi, 65536
  mov edx, 23  # madvise(MADV_POPULATE_WRITE), optional
  syscall
  pop r11
  pop rsi
  pop rdi
7:
  lea eax, [rsi+1]
  mov [rdi+r11*4+CHUNKS], eax
  shl r11, 16
  add r11, r9
  mov [rdi+rsi*2], r11
  add r11, 65536
  mov [rdi+rsi*2+8], r11
  ret

# A page for allocations of rsi bytes.
page:
  cmp qword ptr [r15+region], 0
  jne 1f
  push rsi
  call reserve
  pop rsi
1:
  mov rdi, [r15+pages]
  test edi, 0xffff
  jnz 1f
  mov rax, rdi
  sub rax, [r15+region]
  shr rax, 35
  jnz failed
  push rsi
  mov eax, 28
  mov esi, 65536
  mov edx, 23  # madvise(MADV_POPULATE_WRITE), optional
  syscall
  pop rsi
1:
  add qword ptr [r15+pages], 4096
  mov rax, rdi
  sub rax, [r15+region]
  shr rax, 12
  add rax, rax
  add rax, [r15+region]
  mov [rax+PAGES-(SMALL>>11)], si
  ret

# Every register keeps its value.
collect:
  .irp reg, rax,rcx,rdx,rbx,rbp,rsi,rdi,r8,r9,r10,r11,r12,r13,r14
    push \reg
  .endr
  mov rbx, [r15+region]

  # Bit 1 of a link marks an allocation in use and bit 0 one to keep. A loop
  # can leave bit 0 behind. Bit 2 marks one that is shared. List the
  # large ones from r12 to r13.
  lea r12, [rbx+LARGE]
  mov r13, r12
  mov rdi, [r15+recent]
  jmp 3f
1:
  mov rcx, [rdi-8]
  mov rax, rcx
  and rax, -8
  and rcx, -4
  or rcx, 2
  mov [rdi-8], rcx
  cmp qword ptr [rdi-16], 4096
  jb 2f
  mov rcx, r13
4:
  cmp rcx, r12
  je 5f
  mov rdx, [rcx-8]
  cmp rdx, rdi
  jb 5f
  mov [rcx], rdx
  sub rcx, 8
  jmp 4b
5:
  mov [rcx], rdi
  add r13, 8
2:
  mov rdi, rax
3:
  test rdi, rdi
  jnz 1b

  mov r9, [r15+chunks]
  shl r9, 16
  movabs r14, MARKS
  add r14, rbx
  mov rdi, r14
  mov rcx, r9
  shr rcx, 6
  xor eax, eax
  rep stosq
  mov rdi, rbx
  mov ecx, 1024
  rep stosq
  mov [r15+empty], rax
  movabs r8, CELLS
  add r8, rbx
  lea rbp, [rbx+VISIT]
  mov [rbp], rax
  add rbp, 8
  mov r11, [r15+pages]
  movabs rax, SMALL
  add rax, rbx
  sub r11, rax
  mov rsi, rsp
  mov r10, r15
  call visit
  # A constant's lists can contain the only pointer to a cell.
  mov rdi, [r15+frozen]
  jmp 2f
1:
  mov [rbp], rdi
  add rbp, 8
  mov rdi, [rdi-8]
  and rdi, -8
2:
  test rdi, rdi
  jnz 1b
1:
  sub rbp, 8
  mov rsi, [rbp]
  test rsi, rsi
  jz 2f
  mov rax, rsi
  sub rax, r8
  cmp rax, r9
  jae 3f
  shr rax, 16
  movzx r10d, word ptr [rbx+rax*4+CHUNKS]
  and r10d, -8
  add r10, rsi
  add rsi, 8  # the tag
  jmp 4f
3:
  mov r10, [rsi-16]
  cmp r10, 4096
  jb 3f
  # Skip the unused end of a list. One with more items than words has no
  # pointers.
  mov r10, [rsi]
  lea r10, [r10*8+24]
  cmp r10, [rsi-16]
  ja 1b
3:
  lea r10, [rsi+r10-16]
4:
  call visit
  jmp 1b

  # Unlink the others. The rest keep their order, so a loop can still free
  # what comes after its checkpoint.
2:
  mov r9, r15
  sub r9, rsp
  lea r8, [r15+recent+8]
  xor r10d, r10d
  xchg r10, [r15+recent]
1:
  test r10, r10
  jz 5f
  mov rax, r10
  mov rdx, [rax-8]
  mov r10, rdx
  and r10, -8
  lea rdi, [rax-16]
  mov rsi, [rdi]
  test dl, 1
  jz 3f
  or [r8-8], rax
  and edx, 4
  mov [rax-8], rdx
  mov r8, rax
  add r9, rsi
  jmp 1b
3:
  cmp rsi, 4096
  jae 4f
  mov rcx, [r15+slots]
  mov rax, [rcx+rsi]
  mov [rdi+8], rax
  mov [rcx+rsi], rdi
  jmp 1b
4:
  mov eax, 11
  syscall
  jmp 1b
5:
  # Count the cells. A chunk without any can take cells of another size.
  xor ecx, ecx
1:
  cmp rcx, [r15+chunks]
  jae 2f
  mov edx, [rbx+rcx*4+CHUNKS]
  mov eax, edx
  and eax, 0xfff8
  shr edx, 16
  imul edx, eax
  add r9, rdx
  test edx, edx
  cmovz eax, edx
  mov [rbx+rcx*4+CHUNKS], eax
  inc rcx
  jmp 1b
  # Let the heap grow to twice what is in use, or half as much again if it
  # already has.
2:
  shr r9, 12
  lea rax, [r9*2+LEAST]
  shl rcx, 4
  sub rax, rcx
  mov rcx, [r15+pages]
  sub rcx, rbx
  shr rcx, 12
  sub rax, rcx
  add rax, SMALL >> 12
  shr r9, 1
  add r9, LEAST/4
  cmp rax, r9
  cmovl rax, r9
  mov [r15+budget], rax
  .irp reg, r14,r13,r12,r11,r10,r9,r8,rdi,rsi,rbp,rbx,rdx,rcx,rax
    pop \reg
  .endr
  ret

# Mark the allocations that the words from rsi to r10 point to.
visit:
  cmp rsi, r10
  jae 9f
  mov rdi, [rsi]
  add rsi, 8
  lea rax, [rdi+8]
  sub rax, r8
  cmp rax, r9
  jb 6f
  movabs rcx, SMALL
  mov rax, rdi
  sub rax, rbx
  sub rax, rcx
  cmp rax, r11
  jae 3f
  mov rcx, rax
  shr rcx, 12
  movzx ecx, word ptr [rbx+rcx*2+PAGES]
  jrcxz visit
  # Allocations fill a page from its end.
  not eax
  and eax, 4095
  xor edx, edx
  div ecx
  inc eax
  imul eax, ecx
  cmp eax, 4096
  ja visit
  or rdi, 4095
  sub rdi, rax
  add rdi, 17
1:
  mov al, [rdi-8]
  and al, 3
  cmp al, 2
  jne visit
  or byte ptr [rdi-8], 1
  mov [rbp], rdi
  add rbp, 8
  jmp visit

6:
  test al, 7
  jnz visit
  mov rcx, rax
  shr rcx, 3
  cmp byte ptr [r14+rcx], 0
  jne visit
  shr rax, 16
  cmp word ptr [rbx+rax*4+CHUNKS], 0
  je visit
  mov byte ptr [r14+rcx], 1
  inc word ptr [rbx+rax*4+CHUNKS+2]
  add rdi, 8
  mov [rbp], rdi
  add rbp, 8
  jmp visit

  # Find the last large allocation that starts before rdi.
3:
  cmp r12, r13
  je visit
  cmp rdi, [r12]
  jb visit
  mov rax, r12
  mov rcx, r13
4:
  mov rdx, rcx
  sub rdx, rax
  jz visit
  cmp rdx, 8
  je 5f
  shr rdx, 4
  lea rdx, [rax+rdx*8]
  cmp [rdx], rdi
  cmovbe rax, rdx
  cmova rcx, rdx
  jmp 4b
5:
  mov rdx, [rax]
  mov rcx, rdi
  sub rcx, rdx
  jb visit
  cmp rcx, [rdx-16]
  jae visit
  mov rdi, rdx
  jmp 1b
9:
  ret
