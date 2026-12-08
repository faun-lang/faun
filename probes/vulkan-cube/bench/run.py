"""Compare CPU scene construction, packet packing and stdout writes on Linux."""

import argparse
import os
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent


def command(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def measure(programs, frames):
    for draws in (2, 16, 64):
        args = ("21", str(draws))
        expected = command(programs["C"], *args, stdout=subprocess.PIPE).stdout
        assert len(expected) == 21 * (8 + draws * 21)
        for label, program in programs.items():
            actual = command(program, *args, stdout=subprocess.PIPE).stdout
            if actual != expected:
                raise SystemExit(
                    f"{label} did not produce the same {draws}-draw stream as C"
                )

        results = {name: [] for name in programs}
        order = list(programs) * 9
        random.Random(draws).shuffle(order)
        for name in order:
            start = time.perf_counter()
            command(programs[name], str(frames), str(draws), stdout=subprocess.DEVNULL)
            results[name].append(time.perf_counter() - start)
        fields = [
            f"{name}: {statistics.median(t) * 1e6 / frames:.2f} µs/frame"
            for name, t in results.items()
        ]
        print(f"{draws:2} draws  " + " | ".join(fields))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frames", type=int, default=50_000)
    parser.add_argument(
        "--before", type=Path, help="optional executable built from baseline pack.fn"
    )
    options = parser.parse_args()
    if options.frames <= 0:
        parser.error("--frames must be positive")

    with tempfile.TemporaryDirectory() as build:
        c, faun = Path(build) / "c", Path(build) / "faun"
        command(
            os.environ.get("CC", "cc"),
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            ROOT / "pack.c",
            "-o",
            c,
        )
        command(os.environ.get("FAUN", "faun"), "build", ROOT / "pack.fn", "-o", faun)
        programs = {"C": c, "Faun": faun}
        if options.before is not None:
            programs["Faun before"] = options.before.resolve()
        measure(programs, options.frames)
