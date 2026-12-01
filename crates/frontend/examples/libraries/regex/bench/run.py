#!/usr/bin/env python3
"""Time the regex library on the benchmarks game's regex-redux against Rust's
`regex` crate and Python's `re`, on the same FASTA text: every program's
answer must agree before any is timed; runs alternate, pinned to one CPU,
and the median is reported with the largest resident size.

    python3 run.py --cpu 3 --n 1000000

The text is what the game's `fasta` writes for `--n`, ten bytes or so a
unit: the game measures at five million. Needs `faun` (or `--faun`),
`cargo` with the `regex` crate available offline, and `python3`. With
`--wasm`, also the Faun program under wasmtime."""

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


def build(faun, wasm, work):
    """Each program, by name, as a command."""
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
    source = HERE / "regex-redux.fn"
    native = work / "regex-redux"
    subprocess.run(
        [faun, "build", str(source), "-o", str(native)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    commands = {"faun x86-64": [str(native)]}
    if wasm:
        module = work / "regex-redux-wasm"
        subprocess.run(
            [faun, "build", "--target=wasm32-wasi", str(source), "-o", str(module)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        commands["faun wasm32"] = ["wasmtime", str(module) + ".wasm"]
    commands["rust regex"] = [str(rust_target / "release" / "regex-bench")]
    commands["python re"] = [
        sys.executable,
        str(HERE / "reference" / "regex-redux.py"),
    ]
    return commands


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
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--faun", default=shutil.which("faun") or "faun")
    parser.add_argument(
        "--wasm", action="store_true", help="also time the wasm32 build"
    )
    args = parser.parse_args()
    if args.cpu not in os.sched_getaffinity(0):
        parser.error("CPU is outside this process's allowed affinity")
    os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory(prefix="faun-regex-bench-") as directory:
        work = Path(directory)
        data = work / "fasta.txt"
        with open(data, "wb") as out:
            subprocess.run(
                [sys.executable, str(HERE / "generate.py"), str(args.n)],
                stdout=out,
                check=True,
            )
        commands = build(args.faun, args.wasm, work)
        # Every answer agrees first, which also warms each program.
        answers = {name: run(command, data)[0] for name, command in commands.items()}
        expected = next(iter(answers.values()))
        for name, answer in answers.items():
            if answer != expected:
                raise SystemExit(f"{name} answered {answer!r}, not {expected!r}")
        samples = {name: [] for name in commands}
        peaks = {name: 0 for name in commands}
        names = list(commands)
        for trial in range(args.runs):
            for name in names[:: 1 if trial % 2 == 0 else -1]:
                _, seconds, peak = run(commands[name], data)
                samples[name].append(seconds)
                peaks[name] = max(peaks[name], peak)
        results = {
            "cpu": args.cpu,
            "n": args.n,
            "bytes": data.stat().st_size,
            "answer": expected.decode(),
            "programs": {
                name: {
                    "median_seconds": statistics.median(times),
                    "seconds": times,
                    "peak_kib": peaks[name],
                }
                for name, times in samples.items()
            },
        }
    print(json.dumps(results, indent=2))
    megabytes = results["bytes"] / 1e6
    print(
        f"\nregex-redux at {args.n}, {megabytes:.1f} MB, median of {args.runs} on CPU {args.cpu}",
        file=sys.stderr,
    )
    for name, program in results["programs"].items():
        seconds = program["median_seconds"]
        print(
            f"  {name:12} {seconds * 1000:8.1f} ms {megabytes / seconds:7.1f} MB/s {program['peak_kib'] / 1024:7.1f} MiB",
            file=sys.stderr,
        )


if __name__ == "__main__":
    main()
