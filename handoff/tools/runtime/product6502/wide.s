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
mul: lda #0
 sta r+0
 sta r+1
 sta r+2
 sta r+3
 sta r+4
 sta r+5
 sta r+6
 sta r+7
 ldx #8
b1: asl r
 asl w0+7
 bcc s1
 clc
 lda r+0
 adc x0+0
 sta r+0
s1: dex
 bne b1
 ldx #8
b2: asl r
 rol r+1
 asl w0+6
 bcc s2
 clc
 lda r+0
 adc x0+0
 sta r+0
 lda r+1
 adc x0+1
 sta r+1
s2: dex
 bne b2
 ldx #8
b3: asl r
 rol r+1
 rol r+2
 asl w0+5
 bcc s3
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
s3: dex
 bne b3
 ldx #8
b4: asl r
 rol r+1
 rol r+2
 rol r+3
 asl w0+4
 bcc s4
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
s4: dex
 bne b4
 ldx #8
b5: asl r
 rol r+1
 rol r+2
 rol r+3
 rol r+4
 asl w0+3
 bcc s5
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
s5: dex
 bne b5
 ldx #8
b6: asl r
 rol r+1
 rol r+2
 rol r+3
 rol r+4
 rol r+5
 asl w0+2
 bcc s6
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
s6: dex
 bne b6
 ldx #8
b7: asl r
 rol r+1
 rol r+2
 rol r+3
 rol r+4
 rol r+5
 rol r+6
 asl w0+1
 bcc s7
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
s7: dex
 bne b7
 ldx #8
b8: asl r
 rol r+1
 rol r+2
 rol r+3
 rol r+4
 rol r+5
 rol r+6
 rol r+7
 asl w0+0
 bcc s8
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
s8: dex
 bne b8
 rts
finish:
.export size : absolute
size = finish - mul
