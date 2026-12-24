"""Compare what two compilers make of the programs in eval/workloads and
eval/probes: `just compare`, or `compare.py [CANDIDATE [INCUMBENT]]`.

Each side is a checkout, built in place, or a git revision, exported to a
cache and built there. README.md says what is measured and how to read it."""

import argparse
import hashlib
import os
import random
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from math import exp, log
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CACHE = Path.home() / ".cache/faun-compare"
X86, WASM, MOS = TARGETS = ("x86_64-linux", "wasm32-wasi", "mos6502-sim65")
METRICS = ("speed", "memory", "size", "compile")
WORSE = 1.10  # A measure more than a tenth worse is listed, however many are.
SHOWN = 12  # The most gains, and the most losses, listed.

SECONDS = 120
MEMORY = 256 << 20
FUEL = 200_000_000_000
CYCLES = 4_000_000_000

# What a count varies by from run to run, as a part of it. Every other count
# is exact.
NOISE = {(X86, "speed"): 1e-5} | {(target, "compile"): 0.02 for target in TARGETS}
# Peak memory moves by where a heap's arenas happen to end, by up to this many
# of the target's units.
SLACK = {X86: 16, WASM: 16 << 10, MOS: 128}


@dataclass(frozen=True, eq=False)
class Program:
    """A program whose header has a line of the size to measure it at on each
    target: `# Sizes: x86_64-linux 100000, wasm32-wasi 30000`. A size is the
    program's argument, or, where the line begins `# Input sizes:`, how many
    random bytes its standard input has."""

    kind: str
    source: Path
    sizes: dict
    reads: bool

    @property
    def name(self):
        return self.source.stem


def programs(root=ROOT / "eval"):
    found = []
    for kind in ("workloads", "probes"):
        for source in sorted((root / kind).glob("*.fn")):
            header = re.search(r"^# (Input s|S)izes: (.+)$", source.read_text(), re.M)
            if header:
                pairs = (pair.split() for pair in header[2].split(","))
                sizes = {target: int(size) for target, size in pairs}
                if not sizes.keys() <= set(TARGETS):
                    sys.exit(f"{source}: unknown target in `{header[0]}`")
                found.append(Program(kind, source, sizes, header[1] != "S"))
    return found


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def compiler(spec):
    """The compiler a checkout or revision builds."""
    if Path(spec).is_dir():
        build(Path(spec), Path(spec).resolve() / "target")
        return Path(spec).resolve() / "target/release/faun"
    commit = git("rev-parse", "--verify", f"{spec}^{{commit}}")
    kept = CACHE / commit
    if not kept.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        # A target directory of its own: exports have their commits' times,
        # so cargo would take one revision's build for another's.
        with tempfile.TemporaryDirectory(dir=CACHE) as directory:
            tree = Path(directory)
            archive = subprocess.run(
                ["git", "archive", commit], cwd=ROOT, stdout=subprocess.PIPE, check=True
            )
            subprocess.run(["tar", "-x", "-C", tree], input=archive.stdout, check=True)
            build(tree, tree / "target")
            os.replace(tree / "target/release/faun", kept)
    return kept


def build(tree, target):
    command = ["cargo", "build", "--locked", "--release", "--quiet", "-p", "faun"]
    env = os.environ | {"CARGO_TARGET_DIR": str(target)}
    subprocess.run(command, cwd=tree, env=env, check=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def failure(done):
    lines = done.stderr.decode(errors="replace").strip().splitlines() or ["no message"]
    said = next((line for line in lines if "error" in line.lower()), lines[0])
    return f"exit {done.returncode}: {said[:200]}"


def limited():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))


def native(work, metrics, command, **options):
    """Run a command of this machine's: its instructions, or `None` where the
    kernel will not count them, and its peak memory in KiB."""
    command = [work / "measure", str(SECONDS), metrics, *command]
    done = subprocess.run(command, stderr=subprocess.PIPE, **options)
    if done.returncode:
        return done, None, None
    instructions, memory = map(int, metrics.read_text().split())
    return done, instructions if instructions >= 0 else None, memory


def execute(work, target, image, arguments, stdin, out):
    """Run an image: how it failed, or its speed and memory."""
    # Each side's program is told the same name.
    name, folder = f"./{image.name}", image.parent
    with open(stdin, "rb") as source, open(out, "wb") as sink:
        if target == X86:
            done, speed, memory = native(
                work,
                out.with_suffix(".metrics"),
                [name, *arguments],
                cwd=folder,
                env={},
                stdin=source,
                stdout=sink,
                preexec_fn=limited,
            )
        elif target == WASM:
            command = [sys.executable, "-B", ROOT / "eval/wasm.py", name, stdin, out]
            command += [str(FUEL), str(MEMORY), *arguments]
            done = subprocess.run(command, cwd=folder, capture_output=True)
            if not done.returncode:
                done.returncode, speed, memory = map(int, done.stdout.split()[:3])
        else:
            command = [os.environ["SIM65"], "-x", str(CYCLES), name, *arguments]
            done = subprocess.run(
                command,
                cwd=folder,
                env={"SIM65_METRICS": "1"},
                stdin=source,
                stdout=sink,
                stderr=subprocess.PIPE,
            )
            told = re.search(rb"^sim65 cycles (\d+) written (\d+)\n", done.stderr, re.M)
            if not done.returncode:
                speed, memory = int(told[1]), int(told[2])
    if done.returncode:
        return failure(done), {}
    return None, {"speed": speed, "memory": memory}


def measure(work, faun, program, target):
    """Build and run a program for a target: its measures, with `image` and
    `output` the hashes of what was built and printed, or `failed`."""
    folder = Path(tempfile.mkdtemp(dir=work))
    image = folder / program.name
    command = [faun, "build", "--target", target, program.source, "-o", image]
    env = {k: v for k, v in os.environ.items() if k != "FAUN_LIBRARY"}
    done, instructions, _ = native(
        work, folder / "compile", command, stdout=subprocess.PIPE, env=env
    )
    if done.returncode:
        # A 6502 image past the machine's 64 KiB counts by where it would end.
        past = re.search(rb"image ends at \$([0-9A-F]+), past", done.stderr)
        return {"size": int(past[1], 16)} if past else {"failed": failure(done)}
    image = Path(re.search(rb"^wrote (.+)$", done.stdout, re.M)[1].decode())
    cell = {"compile": instructions, "size": image.stat().st_size}
    size, stdin, arguments = program.sizes[target], Path(os.devnull), []
    if program.reads:
        stdin = folder / "input"
        stdin.write_bytes(random.Random(size).randbytes(size))
    else:
        arguments = [str(size)]
    out = folder / "output"
    failed, measures = execute(work, target, image, arguments, stdin, out)
    if failed:
        return cell | {"failed": failed}
    cell |= measures | {"image": digest(image), "output": digest(out)}
    shutil.rmtree(folder)
    return cell


def ratio(target, metric, old, new):
    """The candidate's measure over the incumbent's, below one where it is
    better, or `None` where either has none."""
    before, after = old.get(metric), new.get(metric)
    if not before or not after:
        return None
    # The same image did the same work, whatever a count's last digits say.
    if metric != "compile" and old.get("image") == new.get("image") is not None:
        return 1.0
    if abs(after - before) <= before * NOISE.get((target, metric), 0):
        return 1.0
    if metric == "memory" and abs(after - before) <= SLACK[target]:
        return 1.0
    return after / before


def wrong(old, new):
    """What is broken about the candidate's program, if anything."""
    if "failed" in new:
        return new["failed"]
    if "output" in old and old["output"] != new.get("output"):
        return "prints other than the incumbent's" if "output" in new else "too large"
    return None


def mean(ratios):
    return exp(sum(map(log, ratios)) / len(ratios)) if ratios else None


def spreads(cells):
    """Each family's slowest spelling over its fastest, for the candidate."""
    families = {}
    for (program, target), (_, new) in cells.items():
        family, hyphen, spelling = program.name.partition("-")
        if program.kind == "probes" and hyphen and new.get("speed"):
            families.setdefault((family, target), []).append((new["speed"], spelling))
    found = []
    for (family, target), spellings in families.items():
        (best, fastest), (worst, slowest) = min(spellings), max(spellings)
        if worst > best * WORSE:
            found.append(
                (worst / best, f"{family} on {target}: {slowest} to {fastest}")
            )
    return sorted(found, reverse=True)


def report(cells):
    """The lines to print, and how many programs are broken."""
    ratios = {
        (program, target, metric): change
        for (program, target), (old, new) in cells.items()
        for metric in METRICS
        if (change := ratio(target, metric, old, new)) is not None
    }
    lines = []
    for kind in ("workloads", "probes"):
        lines.append(f"{kind:<16}" + "".join(f"{metric:>10}" for metric in METRICS))
        for target in TARGETS:
            row = f"  {target:<14}"
            for metric in METRICS:
                change = mean(
                    [
                        r
                        for (p, t, m), r in ratios.items()
                        if (p.kind, t, m) == (kind, target, metric)
                    ]
                )
                row += f"{'-':>10}" if change is None else f"{change - 1:>+10.2%}"
            lines.append(row)
    moved = sorted(
        (change, f"{program.name} on {target}, {metric}")
        for (program, target, metric), change in ratios.items()
        if change != 1
    )
    worse = [change for change in reversed(moved) if change[0] > 1]
    most = max(SHOWN, sum(change > WORSE for change, _ in worse))
    for heading, listed in (("better", moved[:SHOWN]), ("worse", worse[:most])):
        chosen = [
            change for change in listed if (change[0] < 1) == (heading == "better")
        ]
        if chosen:
            lines += ["", heading]
            lines += [f"  {change - 1:>+8.1%}  {what}" for change, what in chosen]
    apart = spreads(cells)
    if apart:
        lines += ["", "one computation, its slowest spelling to its fastest"]
        lines += [f"  {width:>7.2f}x  {what}" for width, what in apart[:SHOWN]]
    broken = [
        f"  {program.name} on {target}: {said}"
        for (program, target), (old, new) in cells.items()
        if (said := wrong(old, new))
    ]
    if broken:
        lines += ["", "broken", *broken]
    built = [
        (old["image"], new["image"])
        for old, new in cells.values()
        if "image" in old and "image" in new
    ]
    same = sum(old == new for old, new in built)
    lines += [
        "",
        f"{same} of {len(built)} images identical, {len(broken)} programs broken",
    ]
    return lines, len(broken)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", nargs="?", default=str(ROOT))
    parser.add_argument("incumbent", nargs="?", default="origin/main")
    parser.add_argument("--only", default="", help="programs whose names hold this")
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    args = parser.parse_args()
    if "SIM65" not in os.environ:
        sys.exit("run `just compare`, whose shell has the simulators")
    incumbent, candidate = compiler(args.incumbent), compiler(args.candidate)
    chosen = [program for program in programs() if args.only in program.name]
    with (
        tempfile.TemporaryDirectory() as directory,
        ThreadPoolExecutor(args.jobs) as pool,
    ):
        work = Path(directory)
        tool = ["cc", "-O2", "-o", work / "measure", ROOT / "eval/measure.c"]
        subprocess.run(tool, check=True)
        pending = {
            (program, target): [
                pool.submit(measure, work, faun, program, target)
                for faun in (incumbent, candidate)
            ]
            for program in chosen
            for target in program.sizes
        }
        cells = {
            key: [side.result() for side in sides] for key, sides in pending.items()
        }
    lines, broken = report(cells)
    print("\n".join(lines))
    sys.exit(1 if broken else 0)


if __name__ == "__main__":
    main()
