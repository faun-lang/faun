#!/usr/bin/env python3
"""compare_code.py OLD NEW: two folders of raw x86-64 code from dump_ladder.sh. For each program: its bytes, what each opcode
gained (padding apart), and whether the instructions it has beyond the first program (00) are the same in both."""
import sys,re,subprocess,difflib,collections
from pathlib import Path
def code(p):
    o=[]
    for l in subprocess.run(['objdump','-D','-b','binary','-mi386:x86-64','-M','intel',str(p)],capture_output=True,text=True).stdout.splitlines():
        c=l.split('\t')
        if len(c)>=3:o.append([re.sub(r'0x[0-9a-f]{2,}','X',c[2].split('#')[0].strip()),len(c[1].split())])
        elif len(c)==2 and o:o[-1][1]+=len(c[1].split())
    return o
pad=lambda t:t.startswith(('nop','data16','cs nop','xchg   ax,ax'))
text=lambda c:[t for t,_ in c if not pad(t)]
own=lambda c,base:[l for l in difflib.unified_diff(text(base),text(c),n=0,lineterm='') if l[0] in '+-' and l[:3] not in('+++','---')]
old,new=map(Path,sys.argv[1:3]);a0,b0=code(old/'00'),code(new/'00')
for p in sorted(x.name for x in old.iterdir()):
    a,b=code(old/p),code(new/p);d=collections.Counter()
    for t,n in b:d['padding' if pad(t) else t.split()[0]]+=n
    for t,n in a:d['padding' if pad(t) else t.split()[0]]-=n
    same=own(a,a0)==own(b,b0)
    print(p,sum(n for _,n in a),'->',sum(n for _,n in b),{k:v for k,v in d.items() if v},'| its own instructions:','the same' if same else 'CHANGED, look')
