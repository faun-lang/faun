#!/usr/bin/env python3
"""both_ways.py OLD NEW [DIR...]: build every .fn file under the folders with two compilers. Where the image changed, run both
(no arguments, empty input, 40 s) and compare output and instructions, worst first. A difference in output is not always a
fault: a program that prints the time or a random draw differs from itself. Needs valgrind. WORK is where images go.
The benchmarks are only listed: they need their inputs, so count those with fb.py (the coordinator's tools)."""
import subprocess,sys,os,re
from pathlib import Path
D=Path(os.environ.get("WORK","/tmp/faun-work"))/"both";D.mkdir(parents=True,exist_ok=True)
comp=[str(Path(a).resolve()) for a in sys.argv[1:3]]
roots=sys.argv[3:] or ["/home/user/faun","/home/user/benchmarks/programs"]
src=[p for r in roots for p in sorted(Path(r).rglob("*.fn")) if "target" not in p.parts]
def run(x):
    try:
        r=subprocess.run(["valgrind","--tool=cachegrind","--cache-sim=no","--branch-sim=no","--cachegrind-out-file=/dev/null",str(x)],stdin=subprocess.DEVNULL,capture_output=True,timeout=40,cwd=D)
        m=re.search(rb"I\s+refs:\s+([\d,]+)",r.stderr);return r.returncode,r.stdout,int(m[1].replace(b",",b"")) if m else 0
    except subprocess.TimeoutExpired:return None
built=0;diff=[];odd=[]
for p in src:
    o=[D/"a",D/"b"]
    for x in o:x.unlink(missing_ok=True)
    rc=[subprocess.run([f,"build",p.name,"-o",str(x)],cwd=p.parent,capture_output=True).returncode for f,x in zip(comp,o)]
    if rc[0]!=rc[1]:odd.append((str(p),rc))
    if not all(x.exists() for x in o):continue
    built+=1
    if o[0].read_bytes()==o[1].read_bytes():continue
    sz=[x.stat().st_size for x in o]
    if "benchmarks" in p.parts:diff.append((0,p,sz,"a benchmark: count it with its input"));continue
    a,b=map(run,o)
    if a is None or b is None:diff.append((9 if a is not b else 0,p,sz,"over 40 s" if a is b else f"ONLY ONE ENDS {a and a[2]} {b and b[2]}"));continue
    diff.append((b[2]/a[2] if a[2] else 0,p,sz,f"{a[2]} -> {b[2]}"+("" if a[:2]==b[:2] else "  OUTPUT DIFFERS")))
print(len(src),"sources,",built,"built by both,",len(diff),"changed; built by one only:",odd)
for r,p,sz,w in sorted(diff,key=lambda d:-d[0]):print(f"{r:.3f} {p} {sz[0]}->{sz[1]} {w}")
