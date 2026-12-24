# Three zero-page routines for the low 64 bits of x * y, each run over 200 rounds of x = x * (x ^ k) + 1.
import subprocess, re
K=0x1234567
M=(1<<64)-1
def small():  # from the top bit down: double the result, add x where the bit is set
    a=["mul: ldy #64"," ldx #7"," lda #0","clr: sta r,x"," dex"," bpl clr","step: asl r"]
    a+=[f" rol r+{i}" for i in range(1,8)]
    a+=[" asl w0"]+[f" rol w0+{i}" for i in range(1,8)]+[" bcc skip"," clc"]
    for i in range(8): a+=[f" lda r+{i}",f" adc x0+{i}",f" sta r+{i}"]
    return a+["skip: dey"," bne step"," rts"]
def looped():  # a byte of y at a time from the top, touching only the bytes that stay
    return """mul: ldx #7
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
 rts""".split("\n")
def wide():  # the same with each byte's loop written out
    a=["mul: lda #0"]+[f" sta r+{i}" for i in range(8)]
    for live in range(1,9):
        a+=[" ldx #8",f"b{live}: asl r"]+[f" rol r+{i}" for i in range(1,live)]+[f" asl w0+{8-live}",f" bcc s{live}"," clc"]
        for i in range(live): a+=[f" lda r+{i}",f" adc x0+{i}",f" sta r+{i}"]
        a+=[f"s{live}: dex",f" bne b{live}"]
    return a+[" rts"]
def none(): return ["mul: rts"]
x=(1+0x9e3779b97f4a7c15)&M; first=x
for _ in range(200): x=(x*(x^K)+1)&M
base=None
for f in (none,small,looped,wide):
    src=[".zeropage","x0: .res 8","w0: .res 8","r: .res 8","at: .res 1","m: .res 1","n: .res 1","cnt: .res 1",".code",".export _main","_main:"]
    for i in range(8): src+=[f" lda #{first>>(8*i)&255}",f" sta x0+{i}"]
    src+=[" lda #200"," sta cnt","round:"]
    for i in range(8): src+=[f" lda x0+{i}",f" eor #{K>>(8*i)&255}",f" sta w0+{i}"]
    src+=[" jsr mul"," sec"]
    for i in range(8): src+=[f" lda r+{i}"," adc #0",f" sta x0+{i}"]
    src+=[" dec cnt"," beq done"," jmp round","done:"]
    for i in range(8): src+=[f" lda x0+{i}",f" cmp #{x>>(8*i)&255}"," bne bad"]
    src+=[" lda #0"," ldx #0"," rts","bad: lda #1"," ldx #0"," rts"]+["start:"]+f()+["finish:",'.export size : absolute',"size = finish - mul"]
    n=f.__name__; open(n+".s","w").write("\n".join(src)+"\n")
    subprocess.run(["cl65","-t","sim6502","-Ln",n+".lbl","-o",n+".bin",n+".s"],check=True)
    size=int(re.search(r"al (\w+) \.size\b",open(n+".lbl").read()).group(1),16)
    r=subprocess.run(["sim65","-c",n+".bin"],capture_output=True,text=True); c=int(re.search(r"(\d+) cycles",r.stdout+r.stderr).group(1))
    base=base or c
    print(n,"right" if r.returncode==0 else "WRONG",size,"bytes",(c-base)/200,"cycles a product")
