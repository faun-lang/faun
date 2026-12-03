#!/usr/bin/env python3
"""Build the ratchet's suite for aarch64-macos, run it on a Mac over ssh
beside the C twins built there with clang -O3, and hold each output to what
the x86-64 Faun build prints for the same input.

    python3 crates/targets/aarch64-macos/mac/suite.py --host MAC [--timing]

Counts are what `/usr/bin/time -l` reports, less what a program doing
nothing takes on each side, which is mostly dyld starting the process.
`--timing` runs about ten times the x86 sizes, so that cycles can be told
from that start; `--no-c` reuses the twins' last measures; `--only a,b`
runs only those."""

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import random
import shutil
import subprocess
import sys
from pathlib import Path

SCRATCH = Path(os.environ.get("TMPDIR", "/tmp")) / "faun-mac-suite"
SCRATCH.mkdir(exist_ok=True)

parser = argparse.ArgumentParser()
parser.add_argument("--root", default=str(Path(__file__).resolve().parents[4]))
parser.add_argument("--only", default="")
parser.add_argument("--no-c", action="store_true")
parser.add_argument("--label", default="faun")
parser.add_argument("--runs", type=int, default=3)
parser.add_argument("--small", action="store_true")
parser.add_argument(
    "--timing",
    action="store_true",
    help="run about ten times the x86 sizes, for cycles",
)
parser.add_argument("--host", required=True, help="the Mac, as ssh names it")
args = parser.parse_args()
ROOT = Path(args.root).resolve()
sys.path.insert(0, str(ROOT / "eval"))
import ratchet  # noqa: E402

FAUN = ROOT / "target/release/faun"
WORK = SCRATCH / "suite"
WORK.mkdir(exist_ok=True)
only = set(filter(None, args.only.split(",")))
workloads = [w for w in ratchet.WORKLOADS if not only or w.name in only]


def build(target, workload, out):
    command = [
        str(FAUN),
        "build",
        f"--target={target}",
        str(workload.home / "main.fn"),
        "-o",
        str(out),
    ]
    if args.small:
        command.append("--small")
    done = subprocess.run(command, capture_output=True, text=True)
    if done.returncode:
        return done.stderr.strip().splitlines()[-1:] or ["failed"]
    return None


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# Sizes past the x86 ones where those run too briefly to be told from the
# process starting.
BIGGER = {"crc32": 1 << 16, "queens": 10}
TIMING = {
    "binary-trees": 17,
    "fannkuch-redux": 10,
    "fasta": 1_000_000,
    "k-nucleotide": 25_000,
    "mandelbrot": 1600,
    "md5": 1 << 23,
    "n-body": 2_000_000,
    "pidigits": 1500,
    "spectral-norm": 1200,
    "checksum": 1 << 25,
    "crc32": 1 << 18,
    "collatz": 200_000,
    "sha256": 1 << 23,
    "inflate": 1_000_000,
    "png": 768,
    "gzip": 1 << 22,
    "perft": 4,
    "queens": 11,
    "sieve": 10_000_000,
    "sort": 1_000_000,
}
if args.timing:
    BIGGER = TIMING
    WORK = SCRATCH / "suite-timing"
    WORK.mkdir(exist_ok=True)


def prepare(workload):
    size = BIGGER.get(workload.name, workload.sizes[ratchet.X86])
    name = workload.name
    x86 = WORK / f"{name}.x86"
    arm = WORK / f"{name}.arm"
    errors = {}
    for target, out in (("x86_64-linux", x86), ("aarch64-macos", arm)):
        if (why := build(target, workload, out)) is not None:
            errors[target] = why
    arguments, stdin = [str(size)], None
    if workload.input != "argument":
        arguments, stdin = [], WORK / f"{name}-{size}.in"
        if workload.input == "bytes":
            stdin.write_bytes(random.Random(f"{name}:{size}").randbytes(size))
        else:
            fasta = WORK / "fasta.x86"
            if not fasta.exists():
                build(
                    "x86_64-linux",
                    next(w for w in ratchet.WORKLOADS if w.name == "fasta"),
                    fasta,
                )
            with open(stdin, "wb") as f:
                subprocess.run([str(fasta), str(size)], stdout=f, check=True)
    expected = None
    if "x86_64-linux" not in errors:
        with open(stdin or os.devnull, "rb") as f:
            done = subprocess.run([str(x86), *arguments], stdin=f, capture_output=True)
        expected = (
            hashlib.sha256(done.stdout).hexdigest()
            if done.returncode == 0
            else f"status {done.returncode}"
        )
    return {
        "name": name,
        "arguments": arguments,
        "stdin": stdin.name if stdin else None,
        "expected": expected,
        "errors": errors,
        "libraries": list(workload.libraries),
        "home": str(workload.home),
        "arm_size": arm.stat().st_size
        if arm.exists() and "aarch64-macos" not in errors
        else None,
    }


EMPTY = WORK / "empty.fn"
EMPTY.write_text(
    "import std.host {Host}\n\nmain! : Host -> []\nmain!(host) -> host.exit!(0)\n"
)
subprocess.run(
    [
        str(FAUN),
        "build",
        "--target=aarch64-macos",
        str(EMPTY),
        "-o",
        str(WORK / "empty.arm"),
    ],
    check=True,
    capture_output=True,
)
# fasta first, as k-nucleotide's input needs it.
build(
    "x86_64-linux",
    next(w for w in ratchet.WORKLOADS if w.name == "fasta"),
    WORK / "fasta.x86",
)
with cf.ThreadPoolExecutor(8) as pool:
    cases = list(pool.map(prepare, workloads))

remote = "faun-bench/suite-timing" if args.timing else "faun-bench/suite"
subprocess.run(["ssh", args.host, f"mkdir -p {remote}/c"], check=True)
files = [str(WORK / "empty.arm")]
for case in cases:
    if case["arm_size"] is not None:
        files.append(str(WORK / f"{case['name']}.arm"))
    if case["stdin"]:
        files.append(str(WORK / case["stdin"]))
subprocess.run(["rsync", "-q", *files, f"{args.host}:{remote}/"], check=True)
if not args.no_c:
    for case in cases:
        subprocess.run(
            [
                "rsync",
                "-qr",
                case["home"] + "/",
                f"{args.host}:{remote}/c/{case['name']}/",
            ],
            check=True,
        )

runner = r"""
import hashlib, json, os, subprocess, sys
cases = json.load(sys.stdin)
runs = %d
build_c = %s
os.chdir(os.path.expanduser("~/%s"))

def measure(command, stdin):
    best = None
    for _ in range(runs):
        with open(stdin or os.devnull, "rb") as f:
            done = subprocess.run(["/usr/bin/time", "-l", *command], stdin=f, capture_output=True)
        stats = {}
        for line in done.stderr.decode(errors="replace").splitlines():
            parts = line.split()
            if len(parts) >= 2 and parts[0].isdigit():
                stats[" ".join(parts[1:])] = int(parts[0])
            elif "real" in line and "user" in line:
                stats["user"] = float(parts[2])
        result = {
            "status": done.returncode,
            "sha": hashlib.sha256(done.stdout).hexdigest(),
            "instructions": stats.get("instructions retired"),
            "cycles": stats.get("cycles elapsed"),
            "rss": stats.get("maximum resident set size"),
            "peak": stats.get("peak memory footprint"),
            "stderr": done.stderr.decode(errors="replace").splitlines()[:1] if done.returncode else [],
        }
        if best is None or (result["cycles"] or 0) < (best["cycles"] or 0):
            best = result
    return best

out = {}
os.makedirs("shim", exist_ok=True)
open("shim/malloc.h", "w").write("#include <stdlib.h>\n")
open("empty.c", "w").write("int main(void) { return 0; }\n")
subprocess.run(["clang", "-O3", "empty.c", "-o", "empty.bin"], check=True)
out["__baseline"] = {"c": measure(["./empty.bin"], None), "faun": measure(["./empty.arm"], None)}
for case in cases:
    name = case["name"]
    row = {}
    if case["arm_size"] is not None:
        row["faun"] = measure(["./" + name + ".arm", *case["arguments"]], case["stdin"])
    if build_c:
        image = "c/" + name + ".bin"
        libs = []
        for lib in case["libraries"]:
            libs.append(lib)
        built = subprocess.run(["clang", "-O3", "-Ishim", "-I/opt/homebrew/include", "-Ic/" + name, "c/" + name + "/main.c", "-o", image, "-L/opt/homebrew/lib", "-lm", *libs], capture_output=True)
        if built.returncode == 0:
            row["c"] = measure(["./" + image, *case["arguments"]], case["stdin"])
        else:
            row["c_error"] = built.stderr.decode()[:300]
    out[name] = row
# Baselines: a program doing nothing, as each side builds one.
json.dump(out, sys.stdout)
""" % (args.runs, "False" if args.no_c else "True", remote)
# Send the runner as a file instead: simpler quoting.
(WORK / "runner.py").write_text(runner)
subprocess.run(
    ["rsync", "-q", str(WORK / "runner.py"), f"{args.host}:{remote}/"], check=True
)
done = subprocess.run(
    ["ssh", args.host, f"python3 {remote}/runner.py"],
    input=json.dumps(cases),
    capture_output=True,
    text=True,
)
if done.returncode:
    sys.exit(done.stderr)
results = json.loads(done.stdout)
cfile = WORK / "c-results.json"
if args.no_c and cfile.exists():
    saved = json.loads(cfile.read_text())
    for name, row in results.items():
        if name in saved and "c" in saved[name]:
            row["c"] = saved[name]["c"]
elif not args.no_c:
    cfile.write_text(
        json.dumps(
            {name: {"c": row["c"]} for name, row in results.items() if "c" in row}
        )
    )
base = results.pop("__baseline")
print(
    "baseline instructions: faun",
    base["faun"]["instructions"],
    "c",
    base["c"]["instructions"],
    "cycles: faun",
    base["faun"]["cycles"],
    "c",
    base["c"]["cycles"],
)
for row in results.values():
    for side in ("faun", "c"):
        if side in row and row[side]["instructions"]:
            row[side]["instructions"] -= base[side]["instructions"]
            row[side]["cycles"] -= base[side]["cycles"]

report = []
print(
    f"{'program':16} {'ok':4} {'faun Minstr':>12} {'c Minstr':>10} {'ratio':>6} {'faun Mcyc':>10} {'c Mcyc':>8} {'ratio':>6} {'size':>8}"
)
ratios = []
cycle_ratios = []
for case in cases:
    row = results.get(case["name"], {})
    faun = row.get("faun")
    c = row.get("c")
    ok = "-"
    if case["errors"].get("aarch64-macos"):
        ok = "BUILD"
    elif faun:
        if faun["status"] != 0:
            ok = f"S{faun['status']}"
        elif faun["sha"] == case["expected"]:
            ok = "ok"
        else:
            ok = "DIFF"
    fi = faun["instructions"] / 1e6 if faun and faun["instructions"] else None
    ci = c["instructions"] / 1e6 if c and c["instructions"] else None
    fc = faun["cycles"] / 1e6 if faun and faun["cycles"] else None
    cc = c["cycles"] / 1e6 if c and c["cycles"] else None
    ratio = fi / ci if fi and ci and ok == "ok" else None
    cratio = fc / cc if fc and cc and ok == "ok" else None
    if ratio:
        ratios.append(ratio)
    if cratio:
        cycle_ratios.append(cratio)
    fmt = lambda v, w, p=1: f"{v:{w}.{p}f}" if v is not None else f"{'-':>{w}}"
    print(
        f"{case['name']:16} {ok:4} {fmt(fi, 12)} {fmt(ci, 10)} {fmt(ratio, 6, 2)} {fmt(fc, 10)} {fmt(cc, 8)} {fmt(cratio, 6, 2)} {case['arm_size'] or '-':>8}"
    )
    if ok not in ("ok", "-"):
        print("   ", case["errors"].get("aarch64-macos") or (faun or {}).get("stderr"))
    if "c_error" in row:
        print("    C:", row["c_error"].splitlines()[:2])
    report.append({**case, **row, "ok": ok})
import math

if ratios:
    print(
        f"geomean instructions vs C: {math.exp(sum(map(math.log, ratios)) / len(ratios)):.2f} over {len(ratios)}"
    )
cycle_ratios = [r for r in cycle_ratios if r > 0]
if cycle_ratios:
    print(
        f"geomean cycles vs C: {math.exp(sum(map(math.log, cycle_ratios)) / len(cycle_ratios)):.2f} over {len(cycle_ratios)}"
    )
(WORK / f"report-{args.label}.json").write_text(json.dumps(report, indent=1))
