"""skipscan.py FAUN OUT [PASS...]: with each pass switched off (FAUN_SKIP), which benchmark images change, and by how
many instructions at quick size. FAUN has the private hooks of skip.py."""
import sys,os,subprocess,hashlib,tempfile,json,math
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
S=Path("/tmp/claude-0/s/021592350813/scratchpad"); sys.path.insert(0,str(S/"pp")); import fbm as fb
faun=str(Path(sys.argv[1]).resolve()); log=open(sys.argv[2],"a",buffering=1)
MACHINE="""unbuilt-joins fronts simplify steady-words index-sums common hoist prefixes append-arms orders join-ifs
thread guarded-naturals branch-bounds chains select-compares in-range called-loops unroll second accumulate copies high-products frame-calls final-simplify final-common final-merge-ifs final-sink joined-loads late-releases choices remainders counters bases rotate byte-lanes late-steps""".split()
BARB="""chains(barb) floats swap interchange forward descent once inline downward from-end fuse heads in-place entered branches absorbing invariants seed
positions constructions specialize unread repeated-add slices unreverse products cleanup inline-loops reread filled leaves reclean vacate""".split()
names=sys.argv[3:] or [n for n in MACHINE+BARB if "(" not in n]
programs=[p for p in fb.bench.PROGRAMS if "full" in fb.bench.PROGRAMS[p]]
d=Path(tempfile.mkdtemp(dir=S/"pp"))
def build(skip,p):
    extra=dict(x.split("=",1) for x in skip.split(",") if "=" in x)
    out=d/f"{skip}-{p}"
    r=subprocess.run([faun,"build","main.fn","-o",out],cwd=fb.bench.folder_of(p),env={**os.environ,"FAUN_SKIP":skip,**extra},capture_output=True,text=True)
    if r.returncode: return p,None,None
    b=out.read_bytes(); return p,hashlib.sha256(b).hexdigest(),out
def count(p,exe):
    cmd,stdin=fb.command(p,exe,"quick"); return fb.counted(cmd,stdin,fb.OUT)
base={}; cnt={}
with ThreadPoolExecutor(2) as pool:
    for p,h,o in pool.map(lambda p: build("-",p),programs): base[p]=(h,o)
    for n in names:
        changed=[]; failed=[]
        for p,h,o in pool.map(lambda p: build(n,p),programs):
            if h is None: failed.append(p)
            elif h==base[p][0]: o.unlink()
            else: changed.append((p,o))
        def one(x):
            p,o=x
            if p not in cnt: cnt[p]=count(p,base[p][1])
            c=count(p,o); s=o.stat().st_size/base[p][1].stat().st_size; o.unlink()
            return p,(c/cnt[p] if c and cnt[p] else None),s
        r=list(pool.map(one,changed))
        g=[x for _,x,_ in r if x]
        gm=math.exp(sum(map(math.log,g))/len(programs)) if g else 1
        sz=math.exp(sum(math.log(s) for _,_,s in r)/len(programs)) if r else 1
        worst=sorted(((x,p) for p,x,_ in r if x),key=lambda t:-abs(math.log(t[0])))[:5]
        print(f"{n:18} changed {len(r):3} failed {len(failed)} count {gm:.4f} size {sz:.4f} | "+" ".join(f"{p} {x:.3f}" for x,p in worst)+(" FAILED "+",".join(failed[:4]) if failed else ""),file=log)
