"""each.py OLD NEW: eval/'s workloads and probes for x86-64: which images change, output checked, instructions of those that changed;
then examples, std and tests' programs: how many images change"""
import sys,os,subprocess,tempfile,random,math
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
sys.dont_write_bytecode=True
S=Path("/tmp/claude-0/s/021592350813/scratchpad"); sys.path[:0]=[str(S/"pp"),"/home/user/faun/eval"]
import fbm as fb,compare
fauns=[str(Path(p).resolve()) for p in sys.argv[1:3]]
d=Path(tempfile.mkdtemp(dir=S/"pp"))
def build(i,src,tag):
    out=d/f"{tag}{i}"
    r=subprocess.run([fauns[i],"build",src.name,"-o",out],cwd=src.parent,capture_output=True,text=True)
    return next(iter(d.glob(out.name+"*")),None) if not r.returncode else None
def both(src,tag): return [build(i,src,tag) for i in (0,1)]
ratios=[]; same=0; n=0
for k,p in enumerate(q for q in compare.programs() if "x86_64-linux" in q.sizes):
    a,b=both(p.source,f"e{k}-"); n+=1
    if not a or not b:
        print("FAILED",p.name,bool(a),bool(b),flush=True); continue
    if a.read_bytes()==b.read_bytes(): same+=1; a.unlink(); b.unlink(); continue
    size=p.sizes["x86_64-linux"]; stdin="/dev/null"; args=[str(size)]
    if p.reads:
        stdin=d/"input"; stdin.write_bytes(random.Random(size).randbytes(size)); args=[]
    outs=[]
    for e in (a,b):
        with open(stdin,"rb") as i: r=subprocess.run([e,*args],stdin=i,capture_output=True,timeout=600)
        outs.append((r.returncode,r.stdout))
    if outs[0]!=outs[1]: print("WRONG",p.name,flush=True)
    c=[fb.counted([e,*args],stdin) for e in (a,b)]; s=b.stat().st_size/a.stat().st_size
    if all(c): ratios.append((c[1]/c[0],p.name))
    print(f"{p.kind[:4]} {p.name:28} {c[1]/c[0] if all(c) else 0:.3f} size {s:.3f}",flush=True)
    a.unlink(); b.unlink()
print(f"{same} of {n} identical; geomean over all {math.exp(sum(math.log(r) for r,_ in ratios)/n):.4f}",flush=True)
src=[p for r in ("examples","std","crates") for p in sorted((Path("/home/user/faun")/r).rglob("*.fn")) if "target" not in p.parts]
def one(x):
    k,p=x; a,b=both(p,f"x{k}-")
    r=None if not a and not b else "FAILED" if not a or not b else a.read_bytes()==b.read_bytes()
    for f in (a,b):
        if f: f.unlink()
    return p,r
with ThreadPoolExecutor(2) as e: R=list(e.map(one,enumerate(src)))
print("others: built",sum(r is not None for _,r in R),"changed",sum(r is False for _,r in R),"failed",[str(p) for p,r in R if r=="FAILED"])
