// Replace the GPU library temporarily. Check the Darwin word argument
// registers with a known byte borrow, then overwrite volatile registers.
.text
.globl _faun_nogfx_submit_probe
.p2align 2
_faun_nogfx_submit_probe:
    cbz x0, 1f
    cmp x1, #3
    b.ne 1f
    ldrb w2, [x0]
    cmp w2, #19
    b.ne 1f
    ldrb w2, [x0, #1]
    cmp w2, #32
    b.ne 1f
    ldrb w2, [x0, #2]
    cmp w2, #73
    b.ne 1f
    mov x0, #123
    b 2f
1:
    mov x0, #-1
2:
.irp n,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17
    mov x\n, #-1
.endr
.irp n,0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    fmov d\n, xzr
.endr
    ret
