"""Estimate cycles for static x86-64 Faun images from a Callgrind profile."""

from collections import Counter
import hashlib
import os
import re
import shutil
import struct
import subprocess
from typing import NamedTuple


CACHES = {"I1": (32768, 8, 64), "D1": (32768, 8, 64), "LL": (8388608, 16, 64)}
WEIGHTS = {
    "instructions": 1,
    "data_accesses": 1,
    "l1_misses": 10,
    "last_level_misses": 100,
    "taken_jumps": 1,
    "mispredicts": 15,
}
# Rounded latency allowances for both DIV and IDIV. Ir already pays one.
DIVIDE_CYCLES = {8: 8, 16: 12, 32: 18, 64: 32}
REP_STARTUP = 40
REP_BYTES_PER_CYCLE = 64
MODEL = {
    "caches": CACHES,
    "weights": WEIGHTS,
    "divide_cycles": DIVIDE_CYCLES,
    "rep_startup_cycles": REP_STARTUP,
    "rep_bytes_per_cycle": REP_BYTES_PER_CYCLE,
}
PREFIXES = bytes((0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF2, 0xF3))
REX = bytes(range(0x40, 0x50))
REP = re.compile(rb"\xf3[" + PREFIXES + REX + rb"]*[\xa4\xa5\xaa\xab]")

WEIGHTED_EVENTS = {
    "Ir",
    "Dr",
    "Dw",
    "I1mr",
    "D1mr",
    "D1mw",
    "ILmr",
    "DLmr",
    "DLmw",
    "Bcm",
    "Bim",
}


class Profile(NamedTuple):
    counts: dict[str, int]
    taken: Counter[int]
    instructions: Counter[int]
    details: dict[int, Counter[str]]


class Estimate(NamedTuple):
    estimated_cycles: int
    rep_bytes: int
    last_level_misses: int
    branch_mispredicts: int


def may_have_rep(image):
    try:
        text, entry_offset = executable_segment(image)
    except (ValueError, struct.error):
        return True
    return REP.search(text, entry_offset) is not None


def estimate(valgrind, image, arguments, stdin, expected, seconds):
    profile = image.with_suffix(".callgrind")
    output = image.with_suffix(".sim-out")
    command = [
        shutil.which("prlimit"),
        "--as=2147483648",
        "--",
        valgrind,
        "--tool=callgrind",
        "--vgdb=no",
        "--enable-debuginfod=no",
        "--cache-sim=yes",
        "--branch-sim=yes",
        "--collect-jumps=yes",
        "--dump-instr=yes",
        "--compress-pos=no",
        "--callgrind-out-file=" + profile.name,
        *(
            f"--{name}={','.join(map(str, geometry))}"
            for name, geometry in CACHES.items()
        ),
        f"./{image.name}",
        *arguments,
    ]
    with open(stdin or os.devnull, "rb") as source, output.open("wb") as sink:
        done = subprocess.run(
            command,
            cwd=image.parent,
            env={},
            stdin=source,
            stdout=sink,
            stderr=subprocess.PIPE,
            timeout=seconds,
            check=False,
        )
    if done.returncode:
        detail = done.stderr.decode(errors="replace").strip().splitlines()
        raise ValueError(
            detail[-1] if detail else f"Callgrind exited {done.returncode}"
        )
    with output.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError("Callgrind output differs from the reference")
    with profile.open() as stream:
        return from_profile(image.read_bytes(), stream)


def from_profile(image, lines):
    text, entry_offset = executable_segment(image)
    profile = read_profile(lines, REP.search(text, entry_offset) is not None)
    counts = profile.counts
    if not profile.instructions or sum(profile.instructions.values()) != counts["Ir"]:
        raise ValueError("Callgrind instruction counts do not match the totals")
    work = {
        "instructions": counts["Ir"],
        "data_accesses": counts.get("Dr", 0) + counts.get("Dw", 0),
        "l1_misses": sum(counts.get(key, 0) for key in ("I1mr", "D1mr", "D1mw")),
        "last_level_misses": sum(
            counts.get(key, 0) for key in ("ILmr", "DLmr", "DLmw")
        ),
        "taken_jumps": sum(profile.taken.values()),
        "mispredicts": counts.get("Bcm", 0) + counts.get("Bim", 0),
    }
    baseline = sum(work[key] * weight for key, weight in WEIGHTS.items())
    extra, rep_bytes = instruction_cost(text, entry_offset, profile)
    return Estimate(
        baseline + extra, rep_bytes, work["last_level_misses"], work["mispredicts"]
    )


def read_profile(lines, collect_details):
    events, totals = [], []
    ir = None
    taken, instructions = Counter(), Counter()
    edge = None
    details = {}
    for line in lines:
        if line.startswith("positions:") and line.split()[1:] != ["instr", "line"]:
            raise ValueError("expected Callgrind instruction and line positions")
        if line.startswith("events:"):
            events = line.split()[1:]
            ir = 2 + events.index("Ir")
        elif line.startswith("totals:"):
            totals = list(map(int, line.split()[1:]))
        elif line.startswith(("calls=", "jump=", "jcnd=")):
            edge = (
                0
                if line.startswith("calls=")
                else int(line.split()[0].split("=")[1].split("/")[0])
            )
        elif line.startswith("0x"):
            row = line.split()
            address = int(row[0], 16)
            if edge is not None:
                taken[address] += edge
            elif ir is not None and len(row) > ir:
                # Call edges have inclusive counts. The next row is the call site.
                instructions[address] += int(row[ir])
                if collect_details:
                    details.setdefault(address, Counter()).update(
                        dict(zip(events, map(int, row[2:])))
                    )
            edge = None
    if not totals or not WEIGHTED_EVENTS <= set(events):
        raise ValueError("Callgrind profile lacks cache or branch counts")
    counts = dict.fromkeys(events, 0)
    counts.update(zip(events, totals, strict=False))
    return Profile(counts, taken, instructions, details)


def instruction_cost(text, entry_offset, profile):
    # Faun's entry is the first instruction in its only executable segment.
    start = min(profile.instructions) - entry_offset
    extra = rep_bytes = 0
    for address, count in profile.instructions.items():
        offset = address - start
        if not 0 <= offset < len(text):
            raise ValueError("Callgrind instruction lies outside the Faun image")
        instruction = text[offset : offset + 15]
        if profile.details and (width := rep_width(instruction)):
            counts = profile.details[address]
            rep_bytes += counts["Dw"] * width
            extra += rep_cost(counts, profile.taken[address])
        elif width := divide_width(instruction):
            extra += (DIVIDE_CYCLES[width] - 1) * count
    return extra + (
        rep_bytes + REP_BYTES_PER_CYCLE - 1
    ) // REP_BYTES_PER_CYCLE, rep_bytes


def rep_cost(counts, taken):
    # There is one instruction reference without a write at the end of each
    # repeat, including an empty one. Its loop branches are Callgrind's own.
    starts = counts["Ir"] - counts["Dw"]
    if starts <= 0 or counts["Dr"] not in (0, counts["Dw"]):
        raise ValueError("unexpected Callgrind repeat instruction counts")
    return (
        starts * REP_STARTUP
        - counts["Ir"] * WEIGHTS["instructions"]
        - (counts["Dr"] + counts["Dw"]) * WEIGHTS["data_accesses"]
        - taken * WEIGHTS["taken_jumps"]
        - counts["Bcm"] * WEIGHTS["mispredicts"]
    )


def executable_segment(image):
    if image[:6] != b"\x7fELF\x02\x01":
        raise ValueError("expected a little-endian ELF64 image")
    entry, headers = struct.unpack_from("<QQ", image, 24)
    stride, count = struct.unpack_from("<HH", image, 54)
    segments = [
        struct.unpack_from("<IIQQQQ", image, headers + i * stride) for i in range(count)
    ]
    executable = [s for s in segments if s[0] == 1 and s[1] & 1]
    if len(executable) != 1 or any(s[0] == 3 for s in segments):
        raise ValueError("expected a static ELF image with one executable segment")
    _, _, offset, address, _, size = executable[0]
    if not address <= entry < address + size:
        raise ValueError("ELF entry lies outside executable segment")
    return image[offset : offset + size], entry - address


def divide_width(instruction):
    operand_override = False
    rex = 0
    for index, byte in enumerate(instruction):
        if 0x40 <= byte <= 0x4F:
            rex = byte
        elif byte in PREFIXES:
            rex = 0
            operand_override |= byte == 0x66
        else:
            if byte in (0xF6, 0xF7) and len(instruction) > index + 1:
                if instruction[index + 1] & 0x30 == 0x30:
                    if byte == 0xF6:
                        return 8
                    if rex & 8:
                        return 64
                    return 16 if operand_override else 32
            return None
    return None


def rep_width(instruction):
    repeated = operand_override = False
    rex = 0
    for byte in instruction:
        if byte in REX:
            rex = byte
        elif byte in PREFIXES:
            rex = 0
            operand_override |= byte == 0x66
            if byte in (0xF2, 0xF3):
                repeated = byte == 0xF3
        elif repeated and byte in (0xA4, 0xA5, 0xAA, 0xAB):
            return 1 if not byte & 1 else 8 if rex & 8 else 2 if operand_override else 4
        else:
            break
    return None
