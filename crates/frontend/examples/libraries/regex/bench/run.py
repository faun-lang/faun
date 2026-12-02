#!/usr/bin/env python3
"""Time the regex library against Rust's `regex` crate and Python's `re`: the
benchmarks game's regex-redux on FASTA text, then one pattern at a time on
prose, then a pattern that makes a backtracking matcher take exponential
time. Every program's answer must agree before any is timed; runs
alternate, pinned to one CPU, and the median is reported with the largest
resident size.

    python3 run.py --cpu 3 --n 1000000

The FASTA text is what the game's `fasta` writes for `--n`, ten bytes or
so a unit: the game measures at five million. The prose is the standard
library's README repeated to `--prose` megabytes. Needs `faun` (or
`--faun`), `cargo` with the `regex` crate available offline, and `python3`.
With `--wasm`, also the Faun programs under wasmtime."""

import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent


def run(command, stdin_path):
    """The program's output, seconds and largest resident size in KiB."""
    with open(stdin_path, "rb") as stdin:
        start = time.perf_counter()
        child = subprocess.Popen(command, stdin=stdin, stdout=subprocess.PIPE)
        output = child.stdout.read()
        _, status, usage = os.wait4(child.pid, 0)
        elapsed = time.perf_counter() - start
    if os.waitstatus_to_exitcode(status) != 0:
        raise SystemExit(f"{command[0]} failed with status {status}")
    return output, elapsed, usage.ru_maxrss


# Each pattern timed alone on prose, and what it stands for.
PATTERNS = [
    ("constant", "a literal"),
    ("list|map|set|tree|graph", "an alternation of words"),
    ("[A-Z][a-z]+", "capitalised words"),
    ("[a-z]+ing", "words ending in -ing"),
    (".*compiler.*", "lines naming a word"),
    ("[0-9]+(\\.[0-9]+)?", "numbers"),
]

# The pattern that sends a backtracking matcher exponential, on runs of
# `a` that never match: short enough for Python, and long.
PATHOLOGICAL = "(a*)*b"
PATHOLOGICAL_RUNS = [26, 1_000_000]


def build(faun, wasm, work):
    """Each benchmark's programs, by benchmark and then by name, as
    commands to which a pattern benchmark's pattern is appended."""
    rust_target = work / "rust"
    subprocess.run(
        [
            "cargo",
            "build",
            "--release",
            "--offline",
            "--quiet",
            "--manifest-path",
            str(HERE / "reference" / "rust" / "Cargo.toml"),
            "--target-dir",
            str(rust_target),
        ],
        check=True,
    )
    programs = {}
    for benchmark, rust in [("regex-redux", "regex-bench"), ("patterns", "patterns")]:
        source = HERE / f"{benchmark}.fn"
        native = work / benchmark
        subprocess.run(
            [faun, "build", str(source), "-o", str(native)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        commands = {"faun x86-64": [str(native)]}
        if wasm:
            module = work / f"{benchmark}-wasm"
            subprocess.run(
                [faun, "build", "--target=wasm32-wasi", str(source), "-o", str(module)],
                check=True,
                stdout=subprocess.DEVNULL,
            )
            commands["faun wasm32"] = ["wasmtime", str(module) + ".wasm"]
        commands["rust regex"] = [str(rust_target / "release" / rust)]
        commands["python re"] = [
            sys.executable,
            str(HERE / "reference" / f"{benchmark}.py"),
        ]
        programs[benchmark] = commands
    return programs


def timed(commands, data, runs, label):
    """Each command's median seconds and largest resident size on `data`,
    after checking that every one answers alike."""
    answers = {name: run(command, data)[0] for name, command in commands.items()}
    expected = next(iter(answers.values()))
    for name, answer in answers.items():
        if answer != expected:
            raise SystemExit(f"{label}: {name} answered {answer!r}, not {expected!r}")
    samples = {name: [] for name in commands}
    peaks = {name: 0 for name in commands}
    names = list(commands)
    for trial in range(runs):
        for name in names[:: 1 if trial % 2 == 0 else -1]:
            _, seconds, peak = run(commands[name], data)
            samples[name].append(seconds)
            peaks[name] = max(peaks[name], peak)
    return {
        "answer": expected.decode().strip(),
        "programs": {
            name: {
                "median_seconds": statistics.median(times),
                "seconds": times,
                "peak_kib": peaks[name],
            }
            for name, times in samples.items()
        },
    }


def shown(seconds):
    return f"{seconds * 1000:8.1f} ms" if seconds < 10 else f"{seconds:8.1f} s "


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--cpu", type=int, required=True, help="an allowed, idle Linux CPU"
    )
    parser.add_argument(
        "--n", type=int, default=1000000, help="the size fasta is asked for"
    )
    parser.add_argument(
        "--prose", type=int, default=10, help="megabytes of prose for the patterns"
    )
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--faun", default=shutil.which("faun") or "faun")
    parser.add_argument(
        "--wasm", action="store_true", help="also time the wasm32 builds"
    )
    args = parser.parse_args()
    if args.cpu not in os.sched_getaffinity(0):
        parser.error("CPU is outside this process's allowed affinity")
    os.sched_setaffinity(0, {args.cpu})
    results = {"cpu": args.cpu, "n": args.n, "prose_mb": args.prose}
    with tempfile.TemporaryDirectory(prefix="faun-regex-bench-") as directory:
        work = Path(directory)
        fasta = work / "fasta.txt"
        with open(fasta, "wb") as out:
            subprocess.run(
                [sys.executable, str(HERE / "generate.py"), str(args.n)],
                stdout=out,
                check=True,
            )
        chapter = (HERE.parents[3] / "standard" / "README.md").read_bytes() + b"\n"
        prose = work / "prose.txt"
        prose.write_bytes(chapter * (args.prose * 1_000_000 // len(chapter) + 1))
        programs = build(args.faun, args.wasm, work)
        results["regex-redux"] = timed(
            programs["regex-redux"], fasta, args.runs, "regex-redux"
        )
        results["patterns"] = {}
        for pattern, _ in PATTERNS:
            commands = {
                name: command + [pattern]
                for name, command in programs["patterns"].items()
            }
            results["patterns"][pattern] = timed(commands, prose, args.runs, pattern)
        results["pathological"] = {}
        for length in PATHOLOGICAL_RUNS:
            data = work / f"a{length}.txt"
            data.write_bytes(b"a" * length)
            commands = {
                name: command + [PATHOLOGICAL]
                for name, command in programs["patterns"].items()
                if length < 1000 or not name.startswith("python")
            }
            results["pathological"][str(length)] = timed(
                commands, data, 1, f"a{length}"
            )
        results["bytes"] = {
            "fasta": fasta.stat().st_size,
            "prose": prose.stat().st_size,
        }
    print(json.dumps(results, indent=2))
    out = sys.stderr
    print(f"\nmedians of {args.runs} on CPU {args.cpu}", file=out)
    print(
        f"\nregex-redux, n = {args.n:,}, {results['bytes']['fasta'] / 1e6:.1f} MB",
        file=out,
    )
    for name, program in results["regex-redux"]["programs"].items():
        print(
            f"  {name:12} {shown(program['median_seconds'])} {program['peak_kib'] / 1024:7.1f} MiB",
            file=out,
        )
    print(f"\npatterns on {results['bytes']['prose'] / 1e6:.1f} MB of prose", file=out)
    names = list(programs["patterns"])
    print(
        "  "
        + f"{'pattern':26}{'matches':>9}"
        + "".join(f"{name:>14}" for name in names),
        file=out,
    )
    for pattern, _ in PATTERNS:
        result = results["patterns"][pattern]
        cells = "".join(
            f"{shown(result['programs'][name]['median_seconds']):>14}" for name in names
        )
        print(f"  {pattern:26}{result['answer']:>9}{cells}", file=out)
    print(f"\n{PATHOLOGICAL} on runs of a, which never match", file=out)
    for length, result in results["pathological"].items():
        cells = ", ".join(
            f"{name} {shown(program['median_seconds']).strip()}"
            for name, program in result["programs"].items()
        )
        print(f"  {int(length):>9,}: {cells}", file=out)


if __name__ == "__main__":
    main()
