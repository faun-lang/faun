"""selfs.py OUT REGEX [N]: self costs of functions matching, and a total"""
import sys,re,collections
names={}
def nm(s):
    m=re.match(r'\((\d+)\)(?: (.*))?',s)
    if m[2]: names[m[1]]=m[2]
    return names[m[1]]
selfc=collections.Counter(); cur=None; callee=False
for l in open(sys.argv[1]):
    l=l.rstrip('\n')
    if l.startswith('fn='): cur=nm(l[3:])
    elif l.startswith('cfn='): nm(l[4:])
    elif l.startswith('calls='): callee=True
    elif l and (l[0].isdigit() or l[0] in '+-*'):
        if callee: callee=False
        else: selfc[re.sub(r"'2$","",cur)]+=int(l.split()[1]) if len(l.split())>1 else 0
rx=re.compile(sys.argv[2]); s=[(v,k) for k,v in selfc.items() if rx.search(k)]; s.sort(reverse=True)
print("%.1fM of %.1fM"%(sum(v for v,_ in s)/1e6,sum(selfc.values())/1e6))
for v,k in s[:int(sys.argv[3]) if len(sys.argv)>3 else 30]: print("%6.2fM %s"%(v/1e6,k[:170]))
