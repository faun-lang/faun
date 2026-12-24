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
mul: ldy #64
 ldx #7
 lda #0
clr: sta r,x
 dex
 bpl clr
step: asl r
 rol r+1
 rol r+2
 rol r+3
 rol r+4
 rol r+5
 rol r+6
 rol r+7
 asl w0
 rol w0+1
 rol w0+2
 rol w0+3
 rol w0+4
 rol w0+5
 rol w0+6
 rol w0+7
 bcc skip
 clc
 lda r+0
 adc x0+0
 sta r+0
 lda r+1
 adc x0+1
 sta r+1
 lda r+2
 adc x0+2
 sta r+2
 lda r+3
 adc x0+3
 sta r+3
 lda r+4
 adc x0+4
 sta r+4
 lda r+5
 adc x0+5
 sta r+5
 lda r+6
 adc x0+6
 sta r+6
 lda r+7
 adc x0+7
 sta r+7
skip: dey
 bne step
 rts
finish:
.export size : absolute
size = finish - mul
