"""incl.py OUT[,OUT] REGEX [MIN M]: inclusive cost of functions matching (first entry into recursion only)"""
import sys,re,collections
res={}
outs=sys.argv[1].split(","); rx=re.compile(sys.argv[2]); mn=float(sys.argv[3]) if len(sys.argv)>3 else 1
for o in outs:
    names={}
    def nm(s):
        m=re.match(r'\((\d+)\)(?: (.*))?',s)
        if m[2]: names[m[1]]=m[2]
        return names[m[1]]
    selfc=collections.Counter(); inc=collections.Counter(); n=collections.Counter(); cur=callee=None;calls=0
    for l in open(o):
        l=l.rstrip('\n')
        if l.startswith('fn='): cur=nm(l[3:])
        elif l.startswith('cfn='): callee=nm(l[4:])
        elif l.startswith('calls='): calls=int(l[6:].split()[0])
        elif l and (l[0].isdigit() or l[0] in '+-*'):
            v=int(l.split()[1]) if len(l.split())>1 else 0
            if callee is not None:
                if not callee.split("'")[0]==cur.split("'")[0]: inc[callee.split("'2")[0]]+=v; n[callee]+=calls
                callee=None
            else: selfc[cur]+=v
    tot=sum(selfc.values())
    for k,v in inc.items():
        if rx.search(k): res.setdefault(k,{})[o]=(v/1e6,n[k])
    print(o,round(tot/1e6,1))
for k,d in sorted(res.items(),key=lambda x:-max(v[0] for v in x[1].values())):
    if max(v[0] for v in d.values())>=mn: print(*["%7.1fM x%-5d"%d.get(o,(0,0)) for o in outs],k[:130])
