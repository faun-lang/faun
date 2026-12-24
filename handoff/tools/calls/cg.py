#!/usr/bin/env python3
"""cg.py FAUN TAG PROG...: symbols build + callgrind at quick size, prints class summary. files TAG-PROG.sym/.cg"""
import sys,os
from pathlib import Path
sys.dont_write_bytecode=True
WORK=Path(os.environ.get("WORK","/tmp/faun-work"));WORK.mkdir(parents=True,exist_ok=True)
BENCH=Path(os.environ.get("BENCH","/home/user/benchmarks"))
os.environ.setdefault("BENCH_BUILD",str(WORK/"bench-build"))
Path(os.environ["BENCH_BUILD"]).mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(BENCH));import bench
import subprocess
f,tag,*ps=sys.argv[1:];f=str(Path(f).resolve())
ps=ps or [p for p in bench.PROGRAMS if "full" in bench.PROGRAMS[p]]
for p in ps:
    e=WORK/f'{tag}-{p}.sym';g=WORK/f'{tag}-{p}.cg'
    r=subprocess.run([f,'build','--symbols','main.fn','-o',e],cwd=bench.folder_of(p),capture_output=True,text=True)
    if r.returncode:print(p,r.stderr[:300]);continue
    cmd,stdin=bench.invocation(p,'c','quick')
    subprocess.run(['valgrind','--tool=callgrind','--dump-instr=yes',f'--callgrind-out-file={g}',str(e),*cmd[1:]],stdin=open(stdin or '/dev/null'),stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,cwd=os.environ['BENCH_BUILD'])
    o=subprocess.run(['python3',Path(__file__).parent/'hot.py',e,g,'-s'],capture_output=True,text=True).stdout.splitlines()
    print(p,*o,sep='\n   ',flush=True)
