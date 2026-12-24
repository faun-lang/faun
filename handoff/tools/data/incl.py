import sys,re,collections
# incl.py CG REGEX...: inclusive cost of functions, counting calls into them from outside themselves
names={};inc=collections.Counter();self_=collections.Counter();cur=None;callee=None;pend=False
def nm(s):
    m=re.match(r'\((\d+)\)(?: (.*))?$',s)
    if m[2]: names[m[1]]=m[2]
    return names[m[1]]
for l in open(sys.argv[1]):
    if l.startswith('fn='): cur=nm(l[3:].strip())
    elif l.startswith('cfn='): callee=nm(l[4:].strip())
    elif l.startswith('calls='): pend=True
    elif l[:1] in '0123456789+-*':
        c=int(l.split()[1])
        if pend:
            pend=False
            if re.sub(r"'\d+$",'',callee)!=re.sub(r"'\d+$",'',cur): inc[callee]+=c
for pat in sys.argv[2:]:
    for n,c in sorted(((n,c) for n,c in inc.items() if re.search(pat,n)),key=lambda x:-x[1])[:30]: print(f"{c/1e6:8.1f}M {re.sub('faun_','',n)[:90]}")
