#!/usr/bin/env python3
"""cgtree.py OUT NAME...: callees' inclusive cost for functions whose name contains NAME (callgrind.out)"""
import sys,re,collections
f=open(sys.argv[1]); names={}
def nm(s):
    m=re.match(r'\((\d+)\)(?: (.*))?',s)
    if m[2]: names[m[1]]=m[2]
    return names[m[1]]
self_=collections.Counter(); inc=collections.defaultdict(collections.Counter); cnt=collections.defaultdict(collections.Counter)
cur=None; callee=None; calls=0
names_=names; files={}
for l in f:
    l=l.rstrip('\n')
    if l.startswith('fn='): cur=nm(l[3:])
    elif l.startswith('cfn='): callee=nm(l[4:])
    elif l.startswith('calls='): calls=int(l[6:].split()[0]); 
    elif l and (l[0].isdigit() or l[0] in '+-*'):
        v=int(l.split()[1]) if len(l.split())>1 else 0
        if callee is not None: inc[cur][callee]+=v; cnt[cur][callee]+=calls; callee=None
        else: self_[cur]+=v
tot=sum(self_.values())
if len(sys.argv)==2:
    for k,v in self_.most_common(70): print(f"{v/1e6:8.2f}M {100*v/tot:5.2f}% {k[:150]}")
for n in sys.argv[2:]:
    for c in [k for k in self_ if n in k]:
        t=self_[c]+sum(inc[c].values())
        if t<1e6: continue
        print(f"== {c[:150]}  self {self_[c]/1e6:.2f}M total {t/1e6:.2f}M")
        for k,v in inc[c].most_common(40):
            if v>2e5: print(f"   {v/1e6:8.2f}M x{cnt[c][k]:<6} {k[:140]}")
