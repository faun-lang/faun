"""Run a WASI module and print what it took: its exit status, the fuel it
burned, the bytes of linear memory it touched, the nanoseconds `_start`
ran for, and the bytes copied or filled by bulk memory instructions when
WASM_BULK is set.

    wasm.py MODULE STDIN STDOUT FUEL MEMORY [ARGUMENT...]

Fuel counts the WebAssembly instructions run, the same every time. Memory
is the linear memory's pages the module read or wrote, counted where the
kernel says which are there: a module's memory grows a 64 KiB page at a
time, far coarser than what it uses, and never shrinks, so what is touched
at the end is the peak. A module that runs out of fuel is stopped and
answers 124, as `timeout` does. Its linear memory may grow to MEMORY bytes
and no further, so a module gone wrong fails rather than the machine.
"""

import ctypes
import hashlib
import os
from pathlib import Path
import struct
import sys
import time
from typing import NamedTuple

from wasmtime import Config, Engine, ExitTrap, Linker, Module, Store, Trap, WasiConfig
from wasm_bulk import instrument


class Measures(NamedTuple):
    status: int
    fuel: int
    memory: int
    ns: int
    bulk_bytes: int


class Run(NamedTuple):
    module: str
    stdin: str
    stdout: str
    fuel: int
    memory: int
    arguments: list[str]


def touched(start, length):
    """The bytes of a mapping in pages that are present: `/proc/self/pagemap`
    holds a word for each page, its top bit set where the page is there."""
    page = os.sysconf("SC_PAGE_SIZE")
    first = ctypes.cast(start, ctypes.c_void_p).value // page
    with open("/proc/self/pagemap", "rb") as pagemap:
        pagemap.seek(first * 8)
        words = pagemap.read(-(-length // page) * 8)
    return page * sum(word >> 63 for (word,) in struct.iter_unpack("<Q", words))


def execute(engine, image, run, counter=None):
    store = Store(engine)
    wasi = WasiConfig()
    wasi.argv = [run.module, *run.arguments]
    wasi.stdin_file = run.stdin
    wasi.stdout_file = run.stdout
    wasi.inherit_stderr()
    store.set_wasi(wasi)
    store.set_fuel(run.fuel)
    store.set_limits(memory_size=run.memory)
    linker = Linker(engine)
    linker.define_wasi()
    instance = linker.instantiate(store, Module(engine, image))
    exports = instance.exports(store)
    status = 0
    start = time.perf_counter_ns()
    try:
        exports["_start"](store)
    except ExitTrap as exit:
        status = exit.code
    except Trap as trap:
        print(trap.message, file=sys.stderr)
        status = 124 if store.get_fuel() == 0 else 134
    elapsed = time.perf_counter_ns() - start
    memory = exports.get("memory")
    held = touched(memory.data_ptr(store), memory.data_len(store)) if memory else 0
    bulk_bytes = exports[counter].value(store) if counter else 0
    return Measures(status, run.fuel - store.get_fuel(), held, elapsed, bulk_bytes)


def bulk_bytes(engine, image, run):
    counted = instrument(image)
    if counted is None:
        return 0
    wat, counter = counted
    replay = Path(run.stdout + ".bulk")
    try:
        measures = execute(engine, wat, run._replace(stdout=str(replay)), counter)
        if measures.status or digest(run.stdout) != digest(replay):
            raise ValueError("bulk memory replay differs from the measured run")
        return measures.bulk_bytes
    finally:
        replay.unlink(missing_ok=True)


def digest(path):
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").digest()


def main():
    # Huge pages would count two megabytes for a touched byte.
    ctypes.CDLL(None).prctl(41, 1, 0, 0, 0)
    module, stdin, stdout, fuel, memory, *arguments = sys.argv[1:]
    run = Run(module, stdin, stdout, int(fuel), int(memory), arguments)
    config = Config()
    config.consume_fuel = True
    engine = Engine(config)
    image = Path(module).read_bytes()
    measures = execute(engine, image, run)
    if not measures.status and os.environ.get("WASM_BULK"):
        measures = measures._replace(bulk_bytes=bulk_bytes(engine, image, run))
    print(*measures)


if __name__ == "__main__":
    main()
