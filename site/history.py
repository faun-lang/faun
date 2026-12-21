#!/usr/bin/env python3
"""Count what one Faun compiler does, to see how it changes over time.

    history.py          count the newest commit on main
    history.py COMMIT   count that commit

Each compiler builds the programs of faun-lang/benchmarks whose origin is
its everyday programs or the benchmarks game, and runs each at its `quick`
size under Valgrind, which counts the same instructions on any machine
however busy it is. So this can
run in CI, where a time would mean nothing. Memory does depend on the kind of
machine, which is kept with it. The site's history page says what is counted.

The programs, and how each is built and run, are a checkout of
faun-lang/benchmarks named in FAUN_BENCHMARKS, or beside this one at
../benchmarks. Nothing pins it: the History workflow clones its newest
commit. The counts are a file per compiler in target/counts, a checkout of
this repository's `history` branch."""

import hashlib
import inspect
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

FAUN = Path(__file__).resolve().parent.parent
# bench.py builds into a folder of its own, which in a read-only checkout of
# the benchmarks has to be somewhere else.
os.environ.setdefault("BENCH_BUILD", str(FAUN / "target/history"))
BENCHMARKS = Path(os.environ.get("FAUN_BENCHMARKS", FAUN.parent / "benchmarks"))
sys.path.append(str(BENCHMARKS))

from bench import (  # noqa: E402
    BUILD,
    FASTA,
    LANGUAGES,
    PROGRAMS,
    folder_of,
    invocation,
    measured,
    origin_of,
)
from inputs import GENERATORS  # noqa: E402

HISTORY = FAUN / "target/counts"
# The origins whose programs are counted.
ORIGINS = ("everyday", "benchmarks-game")
LANGUAGE = LANGUAGES["faun"]
TIMEOUT = 1800

# What is counted of each program. Less of each is better.
MEASURES = (
    "instructions",
    "memory",
    "binary",
    "compile_instructions",
    "compile_memory",
)


def counted(command, cwd, stdin=None):
    """How many instructions a command runs in user space."""
    valgrind = ["valgrind", "--tool=cachegrind", "--cache-sim=no"]
    with open(stdin or os.devnull, "rb") as source:
        done = subprocess.run(
            [*valgrind, "--cachegrind-out-file=/dev/null", *map(str, command)],
            cwd=cwd,
            stdin=source,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            text=True,
            timeout=TIMEOUT,
        )
    found = re.search(r"I +refs: +([\d,]+)", done.stderr)
    if done.returncode or not found:
        raise RuntimeError(f"{command[0]} failed:\n{done.stderr[-2000:]}")
    return int(found[1].replace(",", ""))


def memory(command, cwd, stdin=None):
    """The median peak of a few runs: the kernel's count is off by a little."""
    peaks = [measured(command, cwd=cwd, stdin=stdin)["rss_bytes"] for _ in range(5)]
    return statistics.median(peaks)


def fingerprint(program):
    """What a program's counts depend on besides the compiler. Counts can be
    compared only where this is the same."""
    spec = PROGRAMS[program]
    kind = spec.get("input")
    maker = None
    if kind == "fasta":
        maker = FASTA.read_text()
    elif kind:
        maker = inspect.getsource(GENERATORS[kind])
    read = [LANGUAGE["source"], *([spec["file"]] if "file" in spec else [])]
    parts = [
        LANGUAGE["build"],
        [(folder_of(program) / name).read_text() for name in read],
        spec.get("quick", spec.get("args")),
        maker,
    ]
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()[:16]


def copy(source, destination):
    """A copy that can be written to and removed, as the read-only checkout
    the programs come from can't."""
    shutil.copytree(source, destination, copy_function=shutil.copyfile)
    for folder, _, _ in os.walk(destination):
        os.chmod(folder, 0o755)


def count(program, faun):
    """What one program takes to build and to run."""
    output = BUILD / "bin" / program / "faun"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(prefix="history-") as directory:
        folder = Path(directory) / program
        copy(folder_of(program), folder)
        build = [part.replace("{output}", str(output)) for part in LANGUAGE["build"]]
        # An absolute path, since Valgrind runs a program and not a name.
        build[0] = str(faun)
        compile_memory = memory(build, folder)
        compile_instructions = counted(build, folder)
    command, stdin = invocation(program, "faun", "check")
    with open(stdin or os.devnull, "rb") as source:
        done = subprocess.run(command, cwd=BUILD, stdin=source, capture_output=True)
    if (
        done.returncode
        or done.stdout != (folder_of(program) / "expected.out").read_bytes()
    ):
        raise RuntimeError("printed the wrong answer")
    command, stdin = invocation(program, "faun", "quick")
    return {
        "fingerprint": fingerprint(program),
        "instructions": counted(command, BUILD, stdin),
        "memory": memory(command, BUILD, stdin),
        "binary": output.stat().st_size,
        "compile_instructions": compile_instructions,
        "compile_memory": compile_memory,
    }


def machine():
    """The kind of machine this is, as far as it bears on memory: how the kernel
    counts it, and how many threads the compiler has."""
    try:
        system = platform.freedesktop_os_release()
    except OSError:
        system = {"ID": "linux"}
    kernel = ".".join(platform.release().split(".")[:2])
    name = " ".join([system["ID"], system.get("VERSION_ID", "")]).strip()
    return f"{name}, Linux {kernel}, {os.cpu_count()} threads"


def reason(problem):
    """The first thing a compiler said was wrong, or else the problem's own last
    line. What comes before has this machine's paths in it."""
    said = re.search(r"^error: .*", problem, re.M)
    return said[0] if said else problem.strip().splitlines()[-1]


def compiler(commit):
    """Build Faun at a commit, without its tests, which are its own to run."""
    system = f"{platform.machine()}-linux"
    expression = (
        f'(builtins.getFlake "github:faun-lang/faun/{commit}")'
        f".packages.{system}.default.overrideAttrs {{ doCheck = false; }}"
    )
    built = subprocess.run(
        [
            "nix",
            "build",
            "--impure",
            "--no-link",
            "--print-out-paths",
            "--expr",
            expression,
        ],
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    )
    return Path(built.stdout.strip()) / "bin/faun"


def committed(commit):
    """When a commit was made, in UTC, from this checkout's history."""
    subprocess.run(["git", "fetch", "-q", "origin", commit], cwd=FAUN, check=True)
    shown = subprocess.run(
        [
            "git",
            "show",
            "-s",
            "--format=%cd",
            "--date=format-local:%Y-%m-%dT%H:%M:%SZ",
            commit,
        ],
        cwd=FAUN,
        env=os.environ | {"TZ": "UTC"},
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    )
    return shown.stdout.strip()


def record(commit):
    """Count every program with Faun at a commit, and keep the counts. One
    that this Faun can't build or gets wrong is left out, with why."""
    faun = compiler(commit)
    os.environ["PATH"] = f"{faun.parent}:{os.environ['PATH']}"
    programs, failed = {}, {}
    for program, spec in PROGRAMS.items():
        if origin_of(program) not in ORIGINS:
            continue
        # One with no size does so little that the machine shows in its counts.
        if "quick" not in spec:
            continue
        try:
            programs[program] = count(program, faun)
            print(f"counted {program}", file=sys.stderr, flush=True)
        except (RuntimeError, SystemExit, subprocess.TimeoutExpired) as problem:
            failed[program] = reason(str(problem))
            print(f"FAILED {program}: {failed[program]}", file=sys.stderr, flush=True)
    if not programs:
        raise SystemExit("this Faun builds none of the programs")
    # The compiler's commit date, so that old ones can be counted later.
    when = committed(commit)
    entry = {
        "commit": commit,
        "date": when,
        "machine": machine(),
        "programs": programs,
        "failed": failed,
    }
    HISTORY.mkdir(parents=True, exist_ok=True)
    path = HISTORY / f"{when[:10]}-{commit[:7]}.json"
    path.write_text(json.dumps(entry, indent=2) + "\n")
    print(path.relative_to(FAUN))


def entries():
    """Every compiler counted, the oldest first."""
    found = [json.loads(path.read_text()) for path in HISTORY.glob("*.json")]
    for entry in found:
        # Counts from before each program had a folder of its own in the
        # benchmarks name it `suite/program`.
        for kind in ("programs", "failed"):
            entry[kind] = {
                name.rpartition("/")[2]: value for name, value in entry[kind].items()
            }
    return sorted(found, key=lambda entry: entry["date"])


def main():
    if len(sys.argv) > 2 or any(arg.startswith("-") for arg in sys.argv[1:]):
        raise SystemExit(__doc__)
    commit = sys.argv[1] if len(sys.argv) == 2 else None
    if not commit:
        found = subprocess.run(
            ["git", "ls-remote", "origin", "refs/heads/main"],
            cwd=FAUN,
            check=True,
            stdout=subprocess.PIPE,
            text=True,
        )
        commit = found.stdout.split()[0]
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise SystemExit(f"not a full commit hash: {commit}")
    record(commit)


if __name__ == "__main__":
    main()
