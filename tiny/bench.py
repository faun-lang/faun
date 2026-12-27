"""Time fresh Linux builds of both greetings. The OS page cache can stay warm.

python3 tiny/bench.py target/release/faun target/release/tiny target/release/tiny-barb --csv /tmp/tiny.csv
"""
import argparse
import csv
import os
import resource
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
EXPECTED = {"hello": b"Hello, world!\n", "minimal-hello": b"Hello, world!"}


def child_ns():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round((usage.ru_utime + usage.ru_stime) * 1e9)


def build(compiler, example, internal):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        source = root / f"{example}.fn"
        image = root / "program"
        source.write_bytes((EXAMPLES / source.name).read_bytes() + f"\n# {root.name}\n".encode())
        os.environ["FAUN_CACHE"] = str(root / "cache")
        command = [compiler or "/bin/true", "build", source, "-o", image]
        before = child_ns()
        start = time.perf_counter_ns()
        result = subprocess.run(command, stdout=subprocess.DEVNULL, check=True,
                                stderr=subprocess.PIPE if internal else None)
        elapsed = time.perf_counter_ns() - start
        cpu = child_ns() - before
        if compiler is None:
            return elapsed, cpu, None, None, None
        run = subprocess.run([image], capture_output=True, check=True, timeout=5)
        if run.stdout != EXPECTED[example] or run.stderr:
            raise ValueError(f"{compiler} {example} wrote {run.stdout!r}, stderr {run.stderr!r}")
        stages = tuple(map(int, result.stderr.split())) if result.stderr else (None, None)
        return elapsed, cpu, image.stat().st_size, *stages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("full")
    parser.add_argument("tiny")
    parser.add_argument("tiny_barb")
    parser.add_argument("--runs", type=int, default=30)
    parser.add_argument("--internal", action="store_true", help="also record time inside the prototypes")
    parser.add_argument("--csv", type=Path, required=True)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    cpu = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    for key in ("FAUN_BUILD_CACHE", "FAUN_LIBRARY", "FAUN_SKIP", "FAUN_TRACE", "TINY_TIME"):
        os.environ.pop(key, None)
    if args.internal:
        os.environ["TINY_TIME"] = "1"
    compilers = [
        ("full", args.full), ("tiny", args.tiny), ("tiny-barb", args.tiny_barb),
        ("launch", None),
    ]
    samples = {(example, label): [] for example in EXPECTED for label, _ in compilers}
    with args.csv.open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(["round", "cpu", "example", "compiler", "wall_ns", "cpu_ns", "image_bytes",
                         "read_to_elf_ns", "read_to_close_ns"])
        for trial in range(args.runs + 1):
            for example in reversed(EXPECTED) if trial % 2 else EXPECTED:
                for label, compiler in compilers:
                    sample = build(compiler, example, args.internal)
                    if trial:  # Round zero warms the executable pages and checks every tool.
                        samples[example, label].append(sample)
                        writer.writerow([trial, cpu, example, label, *sample])
            compilers.append(compilers.pop(0))

    print(f"CPU {cpu}, medians of {args.runs} runs, launch time included")
    print(f"{'example':16} {'compiler':10} {'wall (ms)':>10} {'CPU (ms)':>10} {'bytes':>10}")
    for (example, label), rows in samples.items():
        wall, used, sizes, compiled, written = zip(*rows)
        size = "-" if label == "launch" else f"{statistics.median(sizes):g}"
        extra = ""
        if compiled[0] is not None:
            extra = f"   read to ELF {statistics.median(compiled)/1e3:.1f} µs, through close {statistics.median(written)/1e3:.1f} µs"
        print(f"{example:16} {label:10} {statistics.median(wall) / 1e6:10.4f}"
              f" {statistics.median(used) / 1e6:10.4f} {size:>10}{extra}")


if __name__ == "__main__":
    main()
