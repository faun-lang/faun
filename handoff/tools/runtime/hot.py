#!/usr/bin/env python3
"""hot.py PROGRAM FAUN|c [MINPCT] [check|quick|full]: where a benchmark spends its TIME (size full by default), by function
and instruction. Samples by ptrace about twice a millisecond, so cache misses, mispredicted branches and slow divides show,
which callgrind cannot. A sample lands on the instruction after the slow one."""
import sys, os, subprocess, collections, re
from pathlib import Path
sys.dont_write_bytecode = True
S = Path(__import__("os").environ["S"])
os.environ["BENCH_BUILD"] = str(S / "bench-build"); sys.path.insert(0, __import__("os").environ["BENCHMARKS"])
import bench
GCC = "gcc"
p, faun = sys.argv[1:3]; least = float(sys.argv[3]) if len(sys.argv) > 3 else 0.7
which = sys.argv[4] if len(sys.argv) > 4 else "full"
tool = S / "sample"
plain = {**os.environ, "NIX_HARDENING_ENABLE": ""}
if not tool.exists(): subprocess.run([GCC, "-O2", "-o", tool, S / "sample.c"], check=True, env=plain)
exe = f"{S}/rt-sampled-{p}-{os.getpid()}"
if faun == "c":
    subprocess.run([GCC, "-O3", "-march=x86-64-v3", "-ffp-contract=off", "-no-pie", "main.c", "-o", exe, "-lm"], cwd=bench.folder_of(p), check=True, env=plain)
else: subprocess.run([str(Path(faun).resolve()), "build", "--symbols", "-o", exe, "main.fn"], cwd=bench.folder_of(p), check=True)
cmd, stdin = bench.invocation(p, "c", which)
with open(stdin or "/dev/null") as i: subprocess.run([tool, exe + ".out", exe, *cmd[1:]], stdin=i, cwd=S / "bench-build", check=True)
at = [int(l, 16) for l in open(exe + ".out")]
d = subprocess.run(["objdump", "-d", "--no-show-raw-insn", "-M", "intel", exe], capture_output=True, text=True).stdout
lines, fn = [], "?"
for l in d.splitlines():
    if g := re.match(r"[0-9a-f]+ <(.*)>:", l): fn = g[1]
    elif g := re.match(r"\s*([0-9a-f]+):\t(.*)", l): lines.append((int(g[1], 16), fn, g[2].split("#")[0].rstrip()))
known = {a for a, _, _ in lines}; pages = {a & ~0xfff for a in known}
# An image may load anywhere: take the slide that puts the most samples on instructions.
heads = collections.Counter(a & ~0xfff for a in at).most_common(8)
slide = max([0] + [h - k for h, _ in heads for k in pages], key=lambda s: sum((a - s) in known for a in at))
c = collections.Counter(a - slide for a in at); total = len(at)
f = collections.Counter()
for a, name, _ in lines: f[name] += c[a]
print(f"{total} samples, {total - sum(f.values())} outside the image")
for name, n in f.most_common(12):
    if n: print(f"{n/total*100:5.1f}% {name}")

addrs=[a for a,_,_ in lines]; prev=dict(zip(addrs[1:],addrs)); names={a:n for a,n,_ in lines}
want=[a for a in c if a in known]
q="\n".join(hex(prev.get(a,a)) for a in want)
got=subprocess.run(["addr2line","-e",exe],input=q,capture_output=True,text=True).stdout.splitlines()
L=collections.Counter()
for a,g in zip(want,got): L[(g.split(" ")[0],names[a])]+=c[a]
for (g,n),k in L.most_common(int(sys.argv[5]) if len(sys.argv)>5 else 30):
    src=""
    try:
        path,ln=g.rsplit(":",1); 
        for base in (__import__("os").environ["FAUN_CHECKOUT"],str(bench.folder_of(p)),""):
            for cand in (base+"/"+path.lstrip("/"), path, base+"/"+path.split("/")[-1]):
                if os.path.exists(cand) and not src: src=open(cand).read().split("\n")[int(ln)-1].strip()
    except Exception as e: pass
    print(f"{k/total*100:5.1f}% {n[:22]:22} {'/'.join(g.split('/')[-2:]):24} {src[:100]}")
hot={a for a,_ in c.most_common(28)}
for j,(a,n,t) in enumerate(lines):
    if a in hot: print("\n".join(f"{c[x]/total*100:5.1f}% {x:x} {n[:14]:14} {u}" for x,n,u in lines[max(0,j-3):j+1])); print()
os.remove(exe); os.remove(exe+".out")
