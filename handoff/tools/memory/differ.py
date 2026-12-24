"""differ.py OLD NEW: name each program of eval, examples and the benchmarks whose image differs, on three targets."""
import sys, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
old,new=sys.argv[1:3]
F=Path("/home/user/faun")
src=sorted((F/"eval").rglob("*.fn"))+sorted((F/"examples").rglob("*.fn"))+sorted(Path("/home/user/benchmarks/programs").glob("*/main.fn"))
def one(j):
    k,s,t=j; r=[]
    for w,f in (("a",old),("b",new)):
        o=Path(d)/f"{w}{k}"
        p=subprocess.run([f,"build","--target",t,s.name,"-o",o],cwd=s.parent,capture_output=True,text=True)
        made=sorted(Path(d).glob(f"{w}{k}")) + sorted(Path(d).glob(f"{w}{k}.*"))
        r.append((p.returncode,b"".join(m.read_bytes() for m in made)))
        for m in made: m.unlink()
    return s,t,r
with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as d, ThreadPoolExecutor(2) as pool:
    jobs=[(k,s,t) for k,(s,t) in enumerate((s,t) for s in src for t in ("x86_64-linux","wasm32-wasi","mos6502-sim65"))]
    n={}; diff={}; failed={}
    for s,t,(a,b) in pool.map(one,jobs):
        n[t]=n.get(t,0)+1; failed[t]=failed.get(t,0)+(a[0]!=0 and b[0]!=0)
        if a!=b: diff[t]=diff.get(t,0)+1; print(t,s,a[0],len(a[1]),b[0],len(b[1]),flush=True)
    for t in n: print(t,"differ",diff.get(t,0),"of",n[t],"; neither builds",failed[t])
