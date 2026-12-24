import sys,re,collections
# self.py CG ROOT N: exclusive cost by function (all files summed) under everything; compact
names={};tot=collections.Counter();cur=None;skip=False
for l in open(sys.argv[1]):
    if l.startswith('fn='):
        m=re.match(r'fn=\((\d+)\)(?: (.*))?',l.rstrip()); 
        if m[2]: names[m[1]]=m[2]
        cur=m[1];continue
    if l.startswith('cfn='):
        m=re.match(r'cfn=\((\d+)\)(?: (.*))?',l.rstrip())
        if m[2]: names[m[1]]=m[2]
        continue
    if l.startswith('calls='): skip=True;continue
    if l and (l[0].isdigit() or l[0] in '+-*'):
        if skip: skip=False;continue
        p=l.split()
        if len(p)>1: tot[cur]+=int(p[1])
T=sum(tot.values());print(T)
pat=re.compile(sys.argv[2])
n=0
for k,v in tot.most_common():
    nm=names.get(k,'?')
    if pat.search(nm):
        print(f"{v/1e6:8.2f}M {100*v/T:5.2f}% {re.sub(r'<.{60,}>','<..>',nm)[:110]}");n+=1
        if n>=int(sys.argv[3]):break
