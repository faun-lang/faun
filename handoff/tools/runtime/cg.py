#!/usr/bin/env python3
"""cg.py FAUN PROGRAM [quick|full] [N] : callgrind top functions"""
import sys,os,subprocess
from pathlib import Path
S=Path(__import__("os").environ["S"]); sys.path.insert(0,str(S)); sys.argv,a=[sys.argv[0]],sys.argv[1:]
os.environ["BENCH_BUILD"]=str(S/"bench-build"); sys.path.insert(0,__import__("os").environ["BENCHMARKS"]); import bench
faun,p=a[:2]; which=a[2] if len(a)>2 else "quick"; n=int(a[3]) if len(a)>3 else 25
W=S; OUT=S/"bench-build"
src=p if p.endswith(".fn") else "main.fn"
exe=W/f"{p}.sym"
subprocess.run([faun,"build","--symbols",src,"-o",exe],cwd=bench.folder_of(p),check=True)
cmd,stdin=bench.invocation(p,"c",which); cmd=[str(exe),*cmd[1:]]
cg=W/f"{p}.cg"
with open(stdin or "/dev/null","rb") as i:
    r=subprocess.run(["valgrind","--tool=callgrind","--dump-instr=yes",f"--callgrind-out-file={cg}",*cmd],cwd=OUT,stdin=i,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True)
t=subprocess.run(["callgrind_annotate","--threshold=99",str(cg)],capture_output=True,text=True).stdout
print("\n".join(l[:170] for l in t.splitlines()[:n+25] if l.strip() and not l.startswith("--")))
