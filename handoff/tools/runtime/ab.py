#!/usr/bin/env python3
"""ab.py N FAUN1,FAUN2 PROGRAM... : least user+sys of N interleaved runs with C, no lock"""
import sys,os,subprocess
from pathlib import Path
S=Path(__import__("os").environ["S"]); a=sys.argv[1:]
os.environ["BENCH_BUILD"]=str(S/"bench-build"); sys.path.insert(0,__import__("os").environ["BENCHMARKS"]); import bench
W=S; OUT=S/"bench-build"
def go(cmd,stdin):
    with open(stdin or "/dev/null","rb") as i:
        p=subprocess.Popen(cmd,cwd=OUT,stdin=i,stdout=subprocess.DEVNULL); _,st,ru=os.wait4(p.pid,0)
    p.returncode=st
    return ru.ru_utime+ru.ru_stime,ru.ru_maxrss
for p in a[2:]:
    cmd,stdin=bench.invocation(p,"c","full")
    exes=[OUT/"c"/p]
    for n,f in enumerate(a[1].split(",")):
        exe=W/f"{p}.ab{n}"; subprocess.run([f,"build","main.fn","-o",exe],cwd=bench.folder_of(p),check=True,capture_output=True); exes.append(exe)
    best=[(9e9,0)]*len(exes)
    for _ in range(int(a[0])):
        for i,e in enumerate(exes): best[i]=min(best[i],go([str(e),*cmd[1:]],stdin))
    print(f"{p:20}"," ".join(f"{t*1e3:6.0f}ms {m//1024:4d}MB {t/best[0][0]:.2f}x |" for t,m in best),flush=True)
