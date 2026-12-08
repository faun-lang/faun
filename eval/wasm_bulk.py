"""Count the bytes copied or filled by a wasm32 module on a replay."""

import re
import subprocess


BYTES_PER_FUEL = 8
BULK_OPCODE = re.compile(rb"\xfc[\x0a\x0b\x8a\x8b]")
BULK_WAT = re.compile(r"^( +)(memory\.(?:copy|fill)\b.*)$", re.MULTILINE)


def instrument(image):
    if not BULK_OPCODE.search(image):
        return None
    wat = subprocess.check_output(
        ["prlimit", "--as=2147483648", "--", "wasm-tools", "print"],
        input=image,
        timeout=30,
    ).decode()
    return instrument_wat(wat)


def instrument_wat(wat):
    name = "ratchet_bulk_bytes"
    while name in wat:
        name += "_"
    body, sites = BULK_WAT.subn(rf"\1call ${name}\n\1\2", wat)
    if not sites:
        return None
    before, end = body.rstrip().rsplit(")", 1)
    return (
        before
        + f"""
  (global ${name} (export "{name}") (mut i64) (i64.const 0))
  (func ${name} (param i32) (result i32)
    global.get ${name}
    local.get 0
    i64.extend_i32_u
    i64.add
    global.set ${name}
    local.get 0)
)"""
        + end,
        name,
    )


def fuel_charge(byte_count):
    return (byte_count + BYTES_PER_FUEL - 1) // BYTES_PER_FUEL
