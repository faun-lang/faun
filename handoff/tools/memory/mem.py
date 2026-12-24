#!/usr/bin/env python3
"""mem.py FAUN[,FAUN2..] PROGRAM...: peak memory (MB, and over C's) and CPU time at full size.
Measured by the benchmarks' own tools/measure.c. Needs $S/bench-build/c/PROGRAM, which fb.py makes."""
import sys,os,subprocess,tempfile
sys.dont_write_bytecode=True
S=os.path.dirname(os.path.abspath(__file__)); os.environ["BENCH_BUILD"]=S+"/bench-build"
sys.path.insert(0,"/home/user/benchmarks")
import bench
fauns,programs=sys.argv[1].split(","),sys.argv[2:]
for p in programs:
    cmd,stdin=bench.invocation(p,"c","full"); exes=[f"{S}/bench-build/c/{p}"]; line=[]
    size=f"input {os.path.getsize(stdin)/2**20:.1f} MB" if stdin else ""
    with tempfile.TemporaryDirectory(dir=S) as t, bench.in_memory(p,"full") as folder:
        for f in os.listdir(folder): size=f"file {os.path.getsize(folder/f)/2**20:.1f} MB"
        for n,f in enumerate(fauns):
            subprocess.run([f,"build","main.fn","-o",f"{t}/{n}"],cwd=bench.folder_of(p),check=True,capture_output=True); exes.append(f"{t}/{n}")
        for e in exes:
            r=bench.measured([e,*map(str,cmd[1:])],cwd=folder,stdin=stdin); m=r["rss_bytes"]/2**20; line.append((m,r["cpu_ns"]/1e9))
    print(f"{p:20}"," | ".join(f"{m:7.1f} MB {m/line[0][0]:5.1f}x {s:5.2f}s" for m,s in line),size,flush=True)
