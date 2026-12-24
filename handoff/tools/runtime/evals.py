"""evals.py OLD NEW: instructions of each eval and example whose x86-64 image differs between two compilers, at its own size;
the outputs must agree."""
import sys,re,subprocess,tempfile,math
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
S=Path(__import__("os").environ["S"]); R=Path(__import__("os").environ["FAUN_CHECKOUT"])
fauns=[str(Path(p).resolve()) for p in sys.argv[1:3]]
sources=sorted(R.glob("eval/*/*.fn"))+sorted(R.glob("examples/**/*.fn"))
def work(p):
    text=p.read_text(); m=re.search(r"Sizes?:.*?x86_64-linux ([\d_]+)",text); args=[m[1]] if m else []
    with tempfile.TemporaryDirectory(dir=S) as d:
        exes=[]
        for i,f in enumerate(fauns):
            e=Path(d)/str(i); r=subprocess.run(["nice",f,"build",str(p),"-o",str(e)],capture_output=True)
            if r.returncode or not e.exists(): return p,"does not build"
            exes.append(e)
        if exes[0].read_bytes()==exes[1].read_bytes(): return p,None
        got=[]
        for e in exes:
            try: r=subprocess.run(["nice","valgrind","--tool=cachegrind","--cache-sim=no","--cachegrind-out-file=/dev/null",str(e),*args],stdin=subprocess.DEVNULL,capture_output=True,timeout=300,cwd=d)
            except subprocess.TimeoutExpired: return p,"runs over 300 s under valgrind"
            n=re.search(rb"I\s+refs:\s+([\d,]+)",r.stderr); got.append((int(n[1].replace(b",",b"")) if n else 0,r.stdout,r.returncode))
        if got[0][1:]!=got[1][1:]: return p,"DIFFERENT OUTPUT"
        return p,(got[0][0],got[1][0])
with ThreadPoolExecutor(2) as pool: out=list(pool.map(work,sources))
same=sum(r is None for _,r in out); said=[(p,r) for p,r in out if isinstance(r,str)]; counted=sorted(((r[1]/max(r[0],1),r,p) for p,r in out if isinstance(r,tuple)),reverse=True)
print(f"{len(out)} programs: {same} the same image, {len(counted)} counted, {len(said)} not")
if counted: print("mean",round(math.exp(sum(math.log(c[0]) for c in counted)/len(counted)),4))
for ratio,(a,b),p in counted: print(f"{ratio:.3f} {a} {b} {p.relative_to(R)}")
for p,r in said: print(r,p.relative_to(R))
