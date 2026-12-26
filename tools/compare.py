"""Compare both compilers on the working tree's tests, caching only the base."""
import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Copy fixtures and test code only. Each compiler builds its own library.
HARNESS = (
    "src/cli/tests/emitted", "src/cli/tests/support", "src/cli/tests/probes",
    "src/cli/tests/workloads", "src/machine/tests/support/ladder.rs",
    "src/machine/tests/support/examples", "examples/minimal-hello.fn", "examples/hello.fn",
    "src/targets/mos6502/tests/ladder.rs", "src/cli/tests/nes.rs",
    "src/cli/tests/nes", "examples/nes/kernels",
)
NATIVE = platform.system() == "Linux" and platform.machine() == "x86_64"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def fixtures():
    for name in HARNESS:
        path = ROOT / name
        yield from sorted(p for p in path.rglob("*") if p.is_file()) if path.is_dir() else [path]


def census(tree, binary, env):
    # Reading argv includes a PID-dependent executable name in the operation count.
    data = bytes(range(256)) * 16
    fasta = b">THREE\n" + b"GGTATTTTAATTTATAGTACGT" * 40 + b"\n"
    for name, stdin in [("checksum", data), ("crc32", data), ("k-nucleotide", fasta)]:
        case = f"workloads/{name}"
        source = f"src/cli/tests/{case}.fn"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "counts.json"

            def read(*options):
                return subprocess.check_output(
                    [binary, "census", *options, "-o", out, source],
                    cwd=tree, env=env, input=stdin, timeout=60
                ), json.loads(out.read_text())

            result, heap = read()
            again, code = read("--code")
            if result != again:
                raise ValueError(f"{case}: census runs gave different answers")
            ops = code["operations"]
            for metric, value in (("operations", sum(ops.values())), ("copies", ops["copy"]),
                                  ("allocations", heap["acquisitions"]),
                                  ("peak live bytes", heap["peak_live"]["live"])):
                yield ["x86_64-linux", case, metric, value]
            yield ["x86_64-linux", case, "output", result.hex()]


def measure(tree, target, tools):
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), FAUN_COMPARE="1")
    env.pop("FAUN_LIBRARY", None)
    rows = []

    def collect(package, suite, *filters):
        command = ["cargo", "test", "--locked", "-q", "-p", package, "--test", suite,
                   "--", "--include-ignored", "--nocapture", *filters]
        run = subprocess.run(command, env=env, cwd=tree, stdout=subprocess.PIPE, text=True)
        before = len(rows)
        for line in run.stdout.splitlines():
            if "FAUN\t" in line:
                row = line.split("FAUN\t", 1)[1].split("\t")
                if row[2] != "rejected":
                    row[3] = int(row[3])
                rows.append(row)
        if run.returncode or before == len(rows):
            print(run.stdout[-2500:], file=sys.stderr)
            raise RuntimeError(f"{suite}: measurement failed")

    collect("faun", "emitted", "::compare_")
    if "sim65" in tools:
        collect("faun-mos6502", "ladder")
    if "Mesen" in tools:
        collect("faun", "nes", "kernel_cycles_fit_budgets")
    if NATIVE:
        rows.extend(census(tree, target / "debug/faun", env))
    return sorted(rows)


def quick_rows(rows):
    return [row for row in rows if not (
        row[2] in ("bytes", "rejected") and row[1].startswith(("workloads/", "probes/"))
    )]


def baseline(commit, directory, tools):
    key = hashlib.sha256(Path(__file__).read_bytes())
    key.update(subprocess.check_output(["rustc", "-vV"], cwd=ROOT))
    for path in fixtures():
        key.update(str(path.relative_to(ROOT)).encode())
        key.update(hashlib.sha256(path.read_bytes()).digest())
    for path in tools.values():
        key.update(hashlib.sha256(Path(path).read_bytes()).digest())
    cache = directory / f"{commit}-{key.hexdigest()}.json"
    if "FAUN_COMPARE_QUICK" in os.environ:
        if cache.exists():
            print(f"Using cached {commit[:9]}", file=sys.stderr)
            return quick_rows(json.loads(cache.read_text()))
        cache = cache.with_suffix(".quick.json")
    if cache.exists():
        print(f"Using cached {commit[:9]}", file=sys.stderr)
        return json.loads(cache.read_text())
    print(f"Measuring {commit[:9]}", file=sys.stderr)
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        tree = Path(tmp)
        subprocess.run(["tar", "-xf", "-", "-C", tree], input=git("archive", commit), check=True)
        for name in HARNESS:
            src, dest = ROOT / name, tree / name
            if src.is_dir():
                if dest.exists():
                    shutil.rmtree(dest)
                shutil.copytree(src, dest)
            else:
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dest)
        rows = measure(tree, tree / "target", tools)
        data = tree / "measurements.json"
        data.write_text(json.dumps(rows))
        data.replace(cache)
        return rows


def indexed(rows):
    result = {}
    for target, case, unit, *values in rows:
        key = target, case, "bytes" if unit == "rejected" else unit
        if key in result:
            raise ValueError(f"duplicate measurement {key}")
        result[key] = values
    return result


def report(old, new, show_all=False, errors=None):
    if errors is None:
        errors = []
    before, after = indexed(old), indexed(new)
    if before.keys() != after.keys():
        raise ValueError(f"unmatched measurements: {before.keys() ^ after.keys()}")
    counts = Counter()
    changes = []
    alerts = []
    for target, case, unit in sorted(before):
        previous, current = before[target, case, unit], after[target, case, unit]
        a, b = previous[0], current[0]
        label = f"{target} / {case}"
        if unit == "output":
            if a != b:
                errors.append(f"**Output changed** {label}")
        elif unit == "optimized":
            counts["optimized"] += b
            counts["opportunities"] += 1
            if a != b:
                alerts.append(f"**{'Gained' if b else 'Lost'}** {case}")
        elif isinstance(a, str) or isinstance(b, str):
            if isinstance(a, str) and isinstance(b, str):
                counts["skipped"] += 1
            else:
                if isinstance(b, str):
                    errors.append(f"**Newly rejected** {label}")
                else:
                    alerts.append(f"**Now builds** {label}")
        else:
            if unit == "bytes":
                counts["built"] += 1
                if previous == current:
                    counts["identical"] += 1
                elif a == b:
                    counts["same size"] += 1
                else:
                    counts["larger" if b > a else "smaller"] += 1
            if previous != current:
                changes.append((target, case, unit, a, b))

    yield (f"{counts['identical']} of {counts['built']} images identical. "
           f"{counts['smaller']} smaller, {counts['larger']} larger, "
           f"{counts['same size']} changed at the same size. "
           f"{counts['skipped']} rejected by both.")
    yield f"\n{counts['optimized']} of {counts['opportunities']} tracked optimizations detected."
    for alert in errors + alerts:
        yield f"\n- {alert}"
    if changes:
        yield "\n| Target | Program | Metric | Base | Working | Change |"
        yield "|---|---|---|---:|---:|---:|"
        # Show the biggest changes in both directions for each metric.
        seen = Counter()
        for target, case, unit, a, b in sorted(changes, key=lambda row: -abs(row[4] - row[3])):
            group = unit, b > a
            seen[group] += 1
            if show_all or seen[group] <= 5:
                delta = f"{b-a:+,}" if a != b else "different bytes"
                if a and a != b:
                    delta += f" ({(b-a)/a:+.1%})"
                yield f"| {target} | {case} | {unit} | {a:,} | {b:,} | {delta} |"
        hidden = sum(max(0, n - 5) for n in seen.values())
        if hidden and not show_all:
            yield f"\n{hidden} more changes. Use `--all` to see every change."


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", nargs="?", default="main")
    parser.add_argument("--all", action="store_true", help="show every changed measurement")
    parser.add_argument("--quick", action="store_true", help="skip bulk probe and workload builds")
    args = parser.parse_args()
    commit = git("rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}").decode().strip()
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")).resolve()
    directory = target / "compare"
    directory.mkdir(parents=True, exist_ok=True)
    tools = {tool: shutil.which(tool) for tool in ("sim65", "Mesen") if shutil.which(tool)}
    if args.quick:
        os.environ["FAUN_COMPARE_QUICK"] = "1"
    else:
        os.environ.pop("FAUN_COMPARE_QUICK", None)
    base = baseline(commit, directory, tools)
    print("Measuring working tree", file=sys.stderr)
    current = measure(ROOT, target, tools)
    errors = []
    lines = [f"## Compiler changes since `{commit[:9]}`", "", *report(base, current, args.all, errors)]
    if not NATIVE:
        lines.append("\nNative census skipped (requires x86-64 Linux).")
    for tool in ("sim65", "Mesen"):
        if tool not in tools:
            lines.append(f"\n{tool} unavailable. Its cycle counts were skipped.")
    print("\n".join(lines))
    (directory / "latest.json").write_text(json.dumps(
        dict(commit=commit, base=base, working=current), indent=2) + "\n")
    if errors:
        sys.exit(1)


if __name__ == "__main__":
    main()
