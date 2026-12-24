"""callers.py OUT REGEX [N]: who calls functions matching, by calls, passing through generic Vec helpers one level"""
import sys,re,collections
names={}
def nm(s):
    m=re.match(r'\((\d+)\)(?: (.*))?',s)
    if m[2]: names[m[1]]=m[2]
    return names[m[1]]
rx=re.compile(sys.argv[2]); n=collections.Counter(); c=collections.Counter(); cur=callee=None
for l in open(sys.argv[1]):
    l=l.rstrip('\n')
    if l.startswith('fn='): cur=nm(l[3:])
    elif l.startswith('cfn='): callee=nm(l[4:])
    elif l.startswith('calls='): k=int(l[6:].split()[0])
    elif l and (l[0].isdigit() or l[0] in '+-*') and callee is not None:
        if rx.search(callee): n[cur]+=k; c[cur]+=int(l.split()[1])
        callee=None
print(sum(n.values()))
for f,k in n.most_common(int(sys.argv[3]) if len(sys.argv)>3 else 40): print("%8d %6.2fM %s"%(k,c[f]/1e6,f[:200]))
