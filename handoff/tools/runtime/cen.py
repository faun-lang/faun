"""cen.py FAUN PROGRAM [quick|full]: peak live sites"""
import sys,os,subprocess,json
from pathlib import Path
S=Path(__import__("os").environ["S"]); a=sys.argv[1:]
os.environ["BENCH_BUILD"]=str(S/"bench-build"); sys.path.insert(0,__import__("os").environ["BENCHMARKS"]); import bench
p=a[1]; cmd,stdin=bench.invocation(p,"c",a[2] if len(a)>2 else "quick")
o=S/f"{p}.census"
r=subprocess.run([a[0],"census","-o",str(o),str(bench.folder_of(p)/"main.fn"),"--",*cmd[1:]],stdin=open(stdin or "/dev/null"),cwd=S/"bench-build",stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True); print(r.stderr[-500:])
j=json.load(open(o)); print(json.dumps(j)[:int(a[3]) if len(a)>3 else 3000])
