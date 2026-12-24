"""standing.py NEW OLD : from the benchmarks checkout, in `nix develop .#site`, compare two results files as the site does."""
import json,sys,os
sys.path.insert(0,os.getcwd())
import site_data as sd, bench
def load(p):
    d=json.load(open(p)); e={}
    for x in d["programs"]: e.setdefault(x["program"],{})[x["language"]]=x
    return d,e
new,ne=load(sys.argv[1]); old,oe=load(sys.argv[2])
print(new["versions"].get("faun"),old["versions"].get("faun"),len(ne),len(oe),"drift",new["drift"])
print("not work:",[p for p in ne if not bench.does_work(p)])
for m in ("time",)+tuple(k for k in ("memory",) ):
  for name,e in(("new",ne),("old",oe)):
    r=sd.kept(sd.ratios_of(m,e),e)
    if m=="memory": r={l:{p:v for p,v in f.items() if not bench.too_small(e[p])} for l,f in r.items()}
    print(m,name,{l:round(bench.programs_mean(v),4) for l,v in r.items()}, "range",bench.mean_range(r["faun"]))
rn=sd.ratios_of("time",ne); ro=sd.ratios_of("time",oe)
f,g=rn["faun"],ro["faun"]
nb=lambda r:bench.programs_mean({k:v for k,v in r.items() if k!="binary-trees"})
print("no binary-trees",nb(f),nb(g)); print("binary-trees",f.get("binary-trees"),g.get("binary-trees"))
w={k:v for k,v in f.items() if bench.does_work(k)}
print("faster than C",sum(v<1 for v in w.values()),"of",len(w),"over 1.11:",sum(v>1.11 for v in w.values()), "old over", sum(v>1.11 for k,v in g.items() if bench.does_work(k)))
print("slowest"); [print(f"  {k:22} {v:.2f}  was {g.get(k,0):.2f}") for k,v in sorted(w.items(),key=lambda x:-x[1])[:22]]
def t(e,p,l="faun"): return sd.spanned(e[p].get(l),"time")[0]
ch=sorted((t(ne,p)/t(oe,p),t(ne,p,"c")/t(oe,p,"c"),p) for p in f if p in g and bench.does_work(p))
print("Faun abs time new/old, C abs new/old"); [print(f"  {p:22} {a:.3f} C {c:.3f}  ratio {g[p]:.2f}->{f[p]:.2f}") for a,c,p in ch[:26]]
print("worse"); [print(f"  {p:22} {a:.3f} C {c:.3f}  ratio {g[p]:.2f}->{f[p]:.2f}") for a,c,p in ch[-10:]]
print("abs mean faun",bench.geometric(a for a,_,_ in ch),"c",bench.geometric(c for _,c,_ in ch))
