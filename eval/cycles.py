"""Estimate cycles for static x86-64 Faun images from a Callgrind profile."""

from collections import Counter
import hashlib
import os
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
MODEL = {"caches": CACHES, "weights": WEIGHTS, "divide_cycles": DIVIDE_CYCLES}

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
    taken: int
    instructions: Counter[int]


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
    profile = read_profile(lines)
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
        "taken_jumps": profile.taken,
        "mispredicts": counts.get("Bcm", 0) + counts.get("Bim", 0),
    }
    return sum(work[key] * weight for key, weight in WEIGHTS.items()) + divide_cost(
        image, profile.instructions
    )


def read_profile(lines):
    events, totals = [], []
    ir = None
    taken = 0
    edge = False
    instructions = Counter()
    for line in lines:
        if line.startswith("positions:") and line.split()[1:] != ["instr", "line"]:
            raise ValueError("expected Callgrind instruction and line positions")
        if line.startswith("events:"):
            events = line.split()[1:]
            ir = 2 + events.index("Ir")
        elif line.startswith("totals:"):
            totals = list(map(int, line.split()[1:]))
        elif line.startswith(("calls=", "jump=", "jcnd=")):
            if not line.startswith("calls="):
                taken += int(line.split()[0].split("=")[1].split("/")[0])
            edge = True
        elif line.startswith("0x"):
            row = line.split()
            # Call edges have inclusive counts. The next row is the call site.
            if not edge and ir is not None and len(row) > ir:
                instructions[int(row[0], 16)] += int(row[ir])
            edge = False
    if not totals or not WEIGHTED_EVENTS <= set(events):
        raise ValueError("Callgrind profile lacks cache or branch counts")
    counts = dict.fromkeys(events, 0)
    counts.update(zip(events, totals, strict=False))
    return Profile(counts, taken, instructions)


def divide_cost(image, instructions):
    text, entry_offset = executable_segment(image)
    # Faun's entry is the first instruction in its only executable segment.
    start = min(instructions) - entry_offset
    extra = 0
    for address, count in instructions.items():
        offset = address - start
        if not 0 <= offset < len(text):
            raise ValueError("Callgrind instruction lies outside the Faun image")
        width = divide_width(text[offset : offset + 15])
        if width:
            extra += (DIVIDE_CYCLES[width] - 1) * count
    return extra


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
        elif byte in (0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF2, 0xF3):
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
