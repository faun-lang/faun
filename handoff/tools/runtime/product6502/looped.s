.zeropage
x0: .res 8
w0: .res 8
r: .res 8
at: .res 1
m: .res 1
n: .res 1
cnt: .res 1
.code
.export _main
_main:
 lda #22
 sta x0+0
 lda #124
 sta x0+1
 lda #74
 sta x0+2
 lda #127
 sta x0+3
 lda #185
 sta x0+4
 lda #121
 sta x0+5
 lda #55
 sta x0+6
 lda #158
 sta x0+7
 lda #200
 sta cnt
round:
 lda x0+0
 eor #103
 sta w0+0
 lda x0+1
 eor #69
 sta w0+1
 lda x0+2
 eor #35
 sta w0+2
 lda x0+3
 eor #1
 sta w0+3
 lda x0+4
 eor #0
 sta w0+4
 lda x0+5
 eor #0
 sta w0+5
 lda x0+6
 eor #0
 sta w0+6
 lda x0+7
 eor #0
 sta w0+7
 jsr mul
 sec
 lda r+0
 adc #0
 sta x0+0
 lda r+1
 adc #0
 sta x0+1
 lda r+2
 adc #0
 sta x0+2
 lda r+3
 adc #0
 sta x0+3
 lda r+4
 adc #0
 sta x0+4
 lda r+5
 adc #0
 sta x0+5
 lda r+6
 adc #0
 sta x0+6
 lda r+7
 adc #0
 sta x0+7
 dec cnt
 beq done
 jmp round
done:
 lda x0+0
 cmp #113
 bne bad
 lda x0+1
 cmp #200
 bne bad
 lda x0+2
 cmp #116
 bne bad
 lda x0+3
 cmp #6
 bne bad
 lda x0+4
 cmp #130
 bne bad
 lda x0+5
 cmp #40
 bne bad
 lda x0+6
 cmp #230
 bne bad
 lda x0+7
 cmp #180
 bne bad
 lda #0
 ldx #0
 rts
bad: lda #1
 ldx #0
 rts
start:
mul: ldx #7
 lda #0
clr: sta r,x
 dex
 bpl clr
 lda #7
 sta at
nextbyte: ldx at
 lda w0,x
 sta m
 lda #8
 sta n
nextbit: lda #7
 sec
 sbc at
 tay
 iny
 ldx #0
 clc
twice: rol r,x
 inx
 dey
 bne twice
 asl m
 bcc skip
 lda #7
 sec
 sbc at
 tay
 iny
 ldx #0
 clc
more: lda r,x
 adc x0,x
 sta r,x
 inx
 dey
 bne more
skip: dec n
 bne nextbit
 dec at
 bpl nextbyte
 rts
finish:
.export size : absolute
size = finish - mul
