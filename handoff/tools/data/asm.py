#!/usr/bin/env python3
"""asm.py BIN CGFILE [FN] : disassembly with callgrind counts per instruction (needs --dump-instr=yes)."""
import sys,re,subprocess
b,cg=sys.argv[1:3]; only=sys.argv[3] if len(sys.argv)>3 else None
counts={}; fn={}; cur=None; names={}
last=0; skip=False; lastline=0
for l in open(cg):
    l=l.rstrip('\n')
    m=re.match(r'fn=\((\d+)\)(?: (.*))?',l)
    if m:
        if m[2]: names[m[1]]=m[2]
        cur=names.get(m[1]); continue
    m=re.match(r'c?fn=\((\d+)\) (.*)',l) or re.match(r'cfn=\((\d+)\) (.*)',l)
    if l.startswith('cfn='):
        if m: names[m[1]]=m[2]
        continue
    if l.startswith('calls='): skip=True; continue
    m=re.match(r'^(0x[0-9a-f]+|\+\d+|-\d+|\*|\+0x[0-9a-f]+|-0x[0-9a-f]+) (\S+)(?: (\d+))?',l)
    if m:
        a=m[1]
        if a=='*': ad=last
        elif a[0]=='+': ad=last+int(a[1:],0)
        elif a[0]=='-': ad=last-int(a[1:],0)
        else: ad=int(a,16)
        last=ad
        if skip: skip=False; continue
        if m[3]: counts[ad]=counts.get(ad,0)+int(m[3]); fn[ad]=cur
out=subprocess.run(['/nix/store/2kc8y3acq22x2s36q52haxkagvvkj8ag-gcc-wrapper-16.2.0/bin/objdump','-d','--no-show-raw-insn','-M','intel',b],capture_output=True,text=True).stdout
show=False
for l in out.splitlines():
    m=re.match(r'^[0-9a-f]+ <(.*)>:',l)
    if m:
        show= only is None or m[1]==only
        if show: print('\n'+m[1])
        continue
    m=re.match(r'^\s*([0-9a-f]+):\s*(.*)',l)
    if m and show: 
        a=int(m[1],16); print(f"{counts.get(a,0):>12} {m[1]}: {m[2]}")
