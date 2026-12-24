"""hot.py CG EXE [MINPCT]: disassembly with instruction counts, runs above MINPCT of the max"""
import re,sys,subprocess
cg,exe=sys.argv[1:3]; m=float(sys.argv[3]) if len(sys.argv)>3 else 5
c={}; addr=0; skip=False
for l in open(cg):
    if l.startswith('calls='): skip=True; continue
    g=re.match(r'(0x[0-9a-f]+|\+\d+|-\d+|\*) (\S+)(?: (\d+))?$',l.strip())
    if not g: continue
    a=g[1]
    if a[0]=='0': addr=int(a,16)
    elif a[0]=='+': addr+=int(a[1:])
    elif a[0]=='-': addr-=int(a[1:])
    if skip: skip=False; continue
    if g[3]: c[addr]=c.get(addr,0)+int(g[3])
tot=sum(c.values()); d=subprocess.run(['objdump','-d','--no-show-raw-insn','-M','intel',exe],capture_output=True,text=True).stdout
top=max(c.values()); gap=False
for l in d.splitlines():
    g=re.match(r'\s+([0-9a-f]+):\t(.*)',l)
    if not g:
        if l.endswith('>:'): name=l
        continue
    n=c.get(int(g[1],16),0)
    if n*100>=m*top:
        if name: print(name); name=''
        print(f"{n/tot*100:5.2f} {n:11} {g[1]}: {g[2].split('#')[0]}"); gap=True
    elif gap: print('   ...'); gap=False
print(tot)
