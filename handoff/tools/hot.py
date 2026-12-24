"""hot.py COMPILER PROGRAM [REGIONS] : the hottest runs of machine code of a benchmark at full size, with each instruction's share of cycles."""
import collections, os, re, subprocess, sys
from pathlib import Path
S = Path(__file__).resolve().parent
ROOT = "/vault/repos/.worktrees/benchmarks/timing"; sys.path.insert(0, ROOT); sys.dont_write_bytecode = True; os.chdir(ROOT)
import bench
faun, name = sys.argv[1:3]; regions = int(sys.argv[3]) if len(sys.argv) > 3 else 4
x = S / "ir" / f"{name}.sym"; data = S / "ir" / f"{name}.perf"
subprocess.run([S / "bin" / f"faun-{faun}", "build", "--symbols", bench.folder_of(name) / "main.fn", "-o", x], check=True, capture_output=True)
command, stdin = bench.invocation(name, "c", "full")
with open(stdin or os.devnull, "rb") as inp:
    subprocess.run(["timeout", "60", "perf", "record", "-q", "-F", "4000", "-e", "cycles:u", "-o", data, x, *command[1:]], cwd=bench.BUILD, stdin=inp, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
asm = subprocess.run(["/nix/store/03kd334a6rknx3ai08g28bgcynjjkfap-binutils-2.46/bin/objdump", "-d", "--no-show-raw-insn", x], capture_output=True, text=True).stdout
starts = {m[2]: int(m[1], 16) for m in re.finditer(r"^([0-9a-f]+) <(.*)>:$", asm, re.M)}
out = subprocess.run(["perf", "script", "-i", data, "-F", "ip,sym,symoff"], capture_output=True, text=True).stdout
ips = collections.Counter(); syms = collections.Counter()
for l in out.splitlines():
    if m := re.match(r"\s*[0-9a-f]+ (.*)\+0x([0-9a-f]+)$", l):
        syms[m[1]] += 1; ips[starts.get(m[1], 0) + int(m[2], 16)] += 1
total = sum(ips.values())
print(name, total, "samples;", ", ".join(f"{s} {100*n/total:.0f}%" for s, n in syms.most_common(9)))
lines = [(int(m[1], 16), m[2].split("#")[0].strip()) for m in re.finditer(r"^\s*([0-9a-f]+):\s+(.*)$", asm, re.M)]
at = {a: i for i, (a, _) in enumerate(lines)}
heat = [ips.get(a, 0) for a, _ in lines]
used = set()
for _ in range(regions):
    best = max((i for i in range(len(lines)) if i not in used), key=lambda i: heat[i], default=None)
    if best is None or heat[best] < total * .01: break
    lo = hi = best
    def warm(i): return any(heat[j] > total * .0008 for j in range(max(i - 3, 0), min(i + 4, len(lines))))
    while lo > 0 and warm(lo - 1) and lo - 1 not in used: lo -= 1
    while hi + 1 < len(lines) and warm(hi + 1) and hi + 1 not in used: hi += 1
    used |= set(range(lo, hi + 1)); share = sum(heat[lo:hi + 1])
    print(f"--- {100*share/total:.1f}% in {hi-lo+1} instructions")
    for i in range(lo, min(hi + 1, lo + 110)): print(f"{100*heat[i]/total:5.1f} {lines[i][0]:x} {lines[i][1]}")
