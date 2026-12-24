#!/usr/bin/env python3
"""hot.py PROG.sym PROG.cg [-f FUNC] [-m MINPCT]: disassembly with execution counts of hot instructions, and classes."""
import sys,re,subprocess,collections,argparse
a=argparse.ArgumentParser();a.add_argument('exe');a.add_argument('cg');a.add_argument('-f');a.add_argument('-m',type=float,default=0.05);a.add_argument('-s',action='store_true');o=a.parse_args()
cnt=collections.Counter();pc=0;line=0;skip=False
def num(t,prev):
    if t[0]=='+':return prev+int(t[1:],0)
    if t[0]=='-':return prev-int(t[1:],0)
    if t=='*':return prev
    return int(t,0)
for l in open(o.cg):
    if l.startswith('calls='):skip=True;continue
    if not re.match(r'[0-9+*-]',l):continue
    t=l.split()
    pc=num(t[0],pc)
    if len(t)<3: 
        continue
    if skip: skip=False;continue
    cnt[pc]+=int(t[2])
tot=sum(cnt.values())
d=subprocess.run(['objdump','-d','--no-show-raw-insn','-M','intel',o.exe],capture_output=True,text=True).stdout
fn='';cls=collections.Counter();calls=0;out=[];last=None;byfn=collections.Counter()
for l in d.splitlines():
    m=re.match(r'[0-9a-f]+ <(.*)>:',l)
    if m:fn=m[1];out.append('== '+fn);continue
    m=re.match(r'\s*([0-9a-f]+):\s+(\S+)\s*(.*)',l)
    if not m:continue
    ad=int(m[1],16);op=m[2];ar=m[3];n=cnt.get(ad,0);byfn[fn]+=n
    if 'rsp' in ar and op.startswith(('mov','vmov')):
        k='store sp' if ar.split(',')[0].count('[') else 'load sp'
    elif op in('push','pop'):k=op
    elif op=='mov' and '[' not in ar and re.search(r',\s*[er]',ar):k='reg move'
    elif op in('call','ret'):k=op
    else:k='other'
    cls[k]+=n
    if (o.f is None or o.f in fn):
        if n>=tot*o.m/100:out.append(f"{100*n/tot:6.2f} {n:>12} {ad:x}: {op:8}{ar}");last=1
        elif last:out.append('   ...');last=None
if not o.s:
    print('\n'.join(x for i,x in enumerate(out) if not(x.startswith('==') and (i+1==len(out) or out[i+1].startswith('==') or out[i+1]=='   ...'))))
print('total',tot,' '.join(f"{k}={100*v/tot:.1f}%" for k,v in cls.most_common()))
print(' '.join(f"{k}={100*v/tot:.1f}%" for k,v in byfn.most_common(12)))
