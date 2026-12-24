"""split.py FAUN PROGRAM...: user and system seconds and page faults of the C and the Faun program at full size, least of 7."""
import sys,os,resource,subprocess,tempfile
from pathlib import Path
S=Path(__import__("os").environ["S"]); sys.path.insert(0,str(S)); args=sys.argv[1:]; sys.argv=[sys.argv[0]]
import types; fb=types.ModuleType('fb'); fb.__file__=str(S/'fb.py'); exec((S/'fb.py').read_text().rsplit('\nmain()',1)[0],fb.__dict__)
def one(cmd,stdin):
    a=resource.getrusage(resource.RUSAGE_CHILDREN)
    with open(stdin,"rb") as i: subprocess.run(cmd,cwd=fb.OUT,stdin=i,stdout=subprocess.DEVNULL,check=True)
    b=resource.getrusage(resource.RUSAGE_CHILDREN); return b.ru_utime-a.ru_utime,b.ru_stime-a.ru_stime,b.ru_minflt-a.ru_minflt
with tempfile.TemporaryDirectory(dir=S) as d:
    for p in args[1:]:
        exe=fb.faun_binary(str(Path(args[0]).resolve()),p,Path(d))[0]
        runs={"c":[],"faun":[]}
        for _ in range(7):
            for k,e in (("c",fb.c_binary(p)),("faun",exe)): runs[k].append(one(*fb.command(p,e,"full")))
        for k,v in runs.items(): u,s,f=min(v,key=lambda r:r[0]+r[1]); print(f"{p:20} {k:5} user {u*1e3:6.0f} ms  system {s*1e3:6.0f} ms  faults {f}",flush=True)
