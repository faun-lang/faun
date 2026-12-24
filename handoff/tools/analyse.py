"""analyse.py RESULT.json[,RESULT.json...] [steps OLD NEW ...]: figures against C, or each step's effect."""
import json, math, statistics as st, sys
from pathlib import Path
S = Path(__file__).resolve().parent
counts = json.loads((S / "counts.json").read_text())
SKIP = {"binary-trees"}
def med(xs): return st.median(xs)
data = {}
for f in sys.argv[1].split(","):
    r = json.loads(Path(f).read_text())
    for e in r["programs"]:
        name = "C" if e["language"] == "c" else r["versions"][e["language"]]
        data.setdefault(name, {})[e["program"]] = e
def run(n, p, k="wall_ns"): return med([s[k] for s in data[n][p]["run"]])
def comp(n, p, k="wall_ns"): return med([s[k] for s in data[n][p]["compile"]])
def g(xs):
    xs = list(xs); return math.exp(sum(map(math.log, xs)) / len(xs)) if xs else float("nan")
P = [p for p in data["C"] if p not in SKIP]
def same(a, b, p):
    a, b = (counts.get(x, {}).get(p) for x in (a, b))
    return bool(a and b and a[2] == b[2])
def step(a, b, k="wall_ns"): return {p: 1.0 if same(a, b, p) else run(b, p, k) / run(a, p, k) for p in P}
if len(sys.argv) == 2:
    print(f"{len(P)} programs without binary-trees")
    for n in data:
        if n == "C": continue
        x = {p: run(n, p) / run("C", p) for p in P}
        slow = sorted((v, p) for p, v in x.items() if v > 1.11)[::-1]
        print(f"{n:10} time {g(x.values()):.3f}x C  cycles {g(run(n,p,'cycles')/run('C',p,'cycles') for p in P):.3f}  instr {g(run(n,p,'instructions')/run('C',p,'instructions') for p in P):.3f}  over 1.11: {len(slow)}  compile total {sum(comp(n,p) for p in P)/1e9:.2f}s mean {g(comp(n,p) for p in P)/1e6:.1f}ms rss {med([comp(n,p,'rss_bytes') for p in P])/1e6:.1f}MB  run memory {g(run(n,p,'rss_bytes')/run('C',p,'rss_bytes') for p in P):.2f}x")
else:
    names = sys.argv[3:]
    for a, b in zip(names[::2], names[1::2]):
        t = step(a, b); i = step(a, b, "instructions")
        changed = [p for p in P if not same(a, b, p)]
        o = sorted(t.items(), key=lambda x: x[1])
        ci = g(counts[b][p][0] / counts[a][p][0] for p in P); cw = g(comp(b, p) / comp(a, p) for p in P)
        cr = sorted((counts[b][p][0] / counts[a][p][0], p) for p in P)
        mem = g(comp(b, p, "rss_bytes") / comp(a, p, "rss_bytes") for p in P)
        print(f"\n{a} -> {b}: time {g(t.values()):.4f} (changed {len(changed)}: {g(t[p] for p in changed):.4f}) instr {g(i.values()):.4f} | compile instr {ci:.4f} wall {cw:.3f} worst {cr[-1][1]} {cr[-1][0]:.3f} | compiler memory {mem:.3f} | image {g(counts[b][p][1]/counts[a][p][1] for p in P):.4f}")
        print("   best ", ", ".join(f"{p} {v:.3f}" for p, v in o[:7] if v < .985))
        print("   worst", ", ".join(f"{p} {v:.3f}" for p, v in o[::-1][:7] if v > 1.015))
