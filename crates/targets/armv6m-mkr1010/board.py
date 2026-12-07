"""Run images built for armv6m-mkr1010 on an emulated Cortex-M0.

    python3 board.py [--for MS] IMAGE...

For each image, print what it did to the board's light, with the time on the
processor's timer, then `status N`, or `running` where `--for` ended it.

The processor is QEMU's, through Unicorn, and faults as the chip does on an
unaligned access or an instruction Armv6-M lacks. The chip around it is only
what the host module uses: pins, the timer, the clock's register and the
reset. Time passes as the timer is read, not as instructions run, and at the
48 MHz the board's loader leaves the processor at until the program changes it.
"""

import sys

from unicorn import UC_ARCH_ARM, UC_MODE_THUMB, Uc, UcError
from unicorn.arm_const import (
    UC_ARM_REG_PC,
    UC_ARM_REG_SP,
    UC_CPU_ARM_CORTEX_M0,
)

ORIGIN = 0x2000
MEMORY, MEMORY_SIZE = 0x2000_0000, 0x8000
STATUS = 0x2000_4000
HARD_FAULT = 3
LED = 1 << 20
LONGEST_RUN_MICROSECONDS = 20_000_000
OSCILLATOR, GENERATOR = 0x4000_0820, 0x4000_0C04
LOADER_HZ = 48_000_000


class Board:
    def __init__(self, image, for_ms):
        self.for_ms = for_ms
        self.ms = 0.0
        self.hz = LOADER_HZ
        self.led = False
        self.stopped = False
        self.said = []
        self.registers = {0x4000_0820: 0x8707_0382}
        self.vectors = image[: 4 * 16]
        # Asking for the M-profile mode would replace the Cortex-M0 with a
        # Cortex-M33, which allows unaligned accesses and has a division.
        self.uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
        self.uc.ctl_set_cpu_model(UC_CPU_ARM_CORTEX_M0)
        self.uc.mem_map(0, 0x4_0000, 5)
        self.uc.mem_map(MEMORY, MEMORY_SIZE)
        self.uc.mem_write(MEMORY, b"\xa5" * MEMORY_SIZE)
        self.uc.mem_write(ORIGIN, image)
        for start in (0x4000_0000, 0x4100_4000, 0xE000_E000):
            self.uc.mmio_map(start, 0x1000, self.read, start, self.write, start)

    def vector(self, at):
        return int.from_bytes(self.vectors[4 * at : 4 * at + 4], "little")

    def read(self, _uc, offset, size, start):
        address = start + offset
        if address == 0xE000_E010 and self.registers.get(address, 0) & 1:
            self.ms += (self.registers[0xE000_E014] + 1) * 1000 / self.hz
            if self.for_ms is not None and self.ms >= self.for_ms:
                self.uc.emu_stop()
            return self.registers[address] | 1 << 16
        return self.registers.get(address, 0)

    def write(self, _uc, offset, size, value, start):
        address = start + offset
        self.registers[address] = value
        if address == GENERATOR and value == 0x1_0600:
            self.hz = 8_000_000 >> (self.registers[OSCILLATOR] >> 8 & 3)
        if address == 0xE000_ED0C and value == 0x05FA_0004:
            self.stopped = True
            self.uc.emu_stop()
        elif address in (0x4100_4414, 0x4100_4418) and value & LED:
            lit = address == 0x4100_4418
            output = self.registers.get(0x4100_4408, 0) & LED
            if lit != self.led and output:
                self.led = lit
                self.say(f"led {'on' if lit else 'off'}")

    def say(self, what):
        self.said.append(f"{round(self.ms)} {what}")

    def run(self):
        self.uc.reg_write(UC_ARM_REG_SP, self.vector(0))
        at = self.vector(1)
        faults = 0
        while True:
            try:
                self.uc.emu_start(at, 0xFFFF_FFFF, timeout=LONGEST_RUN_MICROSECONDS)
                break
            except UcError as error:
                faults += 1
                self.said.append(
                    f"fault at {self.uc.reg_read(UC_ARM_REG_PC):#x}: {error}"
                )
                if faults > 1:
                    return
                at = self.vector(HARD_FAULT)
        if self.stopped:
            status = int.from_bytes(self.uc.mem_read(STATUS, 4), "little")
            self.said.append(f"status {status}")
        elif self.for_ms is not None and self.ms >= self.for_ms:
            self.said.append("running")
        else:
            self.said.append("timed out")


def main(arguments):
    for_ms = None
    if arguments[:1] == ["--for"]:
        for_ms, arguments = int(arguments[1]), arguments[2:]
    for path in arguments:
        with open(path, "rb") as file:
            board = Board(file.read(), for_ms)
        board.run()
        print("; ".join(board.said), flush=True)


main(sys.argv[1:])
