import sys, types, json, math
h=types.ModuleType('highlight'); h.highlighted=lambda *a,**k:None; sys.modules['highlight']=h
sys.dont_write_bytecode=True
sys.path.insert(0,'/home/user/benchmarks')
import site_data as S
d=json.load(open(sys.argv[1]))
E={}
for e in d['programs']: E.setdefault(e['program'],{})[e['language']]=e
def m(e,k):
    r=S.spanned(e,k); return r and r[0]
names=list(S.MEASURES); print({k:v[-1] for k,v in S.MEASURES.items()})
def gm(xs): return math.exp(sum(map(math.log,xs))/len(xs)) if xs else 0
for l in ['cpp','rust','go','zig','faun']:
    print(l,{k:round(gm([m(E[p][l],k)/m(E[p]['c'],k) for p in E if l in E[p] and m(E[p][l],k) and m(E[p]['c'],k)]),2) for k in names})
rows=[]
for p in E:
    f,c=E[p].get('faun'),E[p].get('c')
    if not f: print('no faun',p); continue
    rows.append((m(f,names[0])/m(c,names[0]),p,[m(f,k)/m(c,k) if m(f,k) and m(c,k) else 0 for k in names[1:]],m(c,names[0]),m(f,names[0])))
rows.sort(reverse=True)
print('prog time',names[1:])
for r in rows: print(f"{r[1]:20}{r[0]:6.2f} C={r[3]:<9.4g}F={r[4]:<9.4g}",' '.join(f'{x:6.2f}' for x in r[2]))
def mean(ps,k): return gm([m(E[p]['faun'],k)/m(E[p]['c'],k) for p in ps])
ps=[p for p in E if 'faun' in E[p] and p!='binary-trees']
print('without binary-trees',{k:round(mean(ps,k),3) for k in names},'over 1.11:',sum(1 for p in ps if m(E[p]['faun'],'time')/m(E[p]['c'],'time')>1.11))
