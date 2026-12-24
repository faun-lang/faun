"""counts.py OLD NEW: the compiler's own instructions for each benchmark program with two compilers."""
import subprocess,re,sys,math,tempfile
from pathlib import Path
S=Path(__import__("os").environ["S"]); rs=[]; fauns=[str(Path(p).resolve()) for p in sys.argv[1:3]]
def count(p,f,d):
    r=subprocess.run(["nice","valgrind","--tool=cachegrind","--cache-sim=no","--cachegrind-out-file=/dev/null",f,"build","main.fn","-o",d+"/x"],cwd=p.parent,stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True)
    m=re.search(r"I\s+refs:\s+([\d,]+)",r.stderr); return int(m[1].replace(",","")) if m and not r.returncode else None
with tempfile.TemporaryDirectory(dir=S) as d:
    for p in sorted((Path(__import__("os").environ["BENCHMARKS"])/"programs").glob("*/main.fn")):
        a,b=(count(p,f,d) for f in fauns)
        if a and b: rs.append((b/a,p.parent.name)); print(f"{p.parent.name:22}{a/1e6:9.1f}M {b/a:.4f}",flush=True)
        else: print(p.parent.name,"failed",flush=True)
print("programs",len(rs),"mean",round(math.exp(sum(math.log(r) for r,_ in rs)/len(rs)),5),"worst",sorted(rs)[-3:],"best",sorted(rs)[:3])
