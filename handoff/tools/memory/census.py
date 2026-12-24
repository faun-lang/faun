import sys,os,subprocess,json,tempfile
sys.dont_write_bytecode=True
S="SCRATCH"; os.environ["BENCH_BUILD"]=S+"/bench-build"
sys.path.insert(0,"/home/user/benchmarks"); import bench
size=sys.argv[1]
for p in sys.argv[2:]:
    out=f"{S}/m/census/{p}.{size}.json"
    if os.path.exists(out): continue
    cmd,stdin=bench.invocation(p,"c",size)
    with bench.in_memory(p,size) as folder:
        with open(stdin or "/dev/null","rb") as i:
            try: r=subprocess.run(["nice",S+"/m/faun-reads","census","-o",out,str(bench.folder_of(p)/"main.fn"),"--",*map(str,cmd[1:])],cwd=folder,stdin=i,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True,timeout=900)
            except subprocess.TimeoutExpired: print(p,"TIMEOUT",flush=True); continue
    if r.returncode: print(p,r.returncode,r.stderr[-300:],flush=True)
