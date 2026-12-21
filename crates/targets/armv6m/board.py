"""Run images built for armv6m-mkr1010 on an emulated Cortex-M0.

    python3 board.py [--for MS] [--set MS:PIN=LEVEL]... IMAGE...

For each image, print what it did to the board's light, with the time on the
processor's timer, then `status N`, or `running, N waits` where `--for` ended it, with how often the
processor stopped for an interrupt.

The processor is QEMU's, through Unicorn, and faults as the chip does on an
unaligned access or an instruction Armv6-M lacks. The chip around it is only
what the host module uses: pins and their interrupts, the timer, the clock's
registers and the reset. Time passes only while the processor waits for an
interrupt, and at the 48 MHz the board's loader leaves the processor at until the
program changes it. `--set 250:d0=1` drives pin 0 high from 250 ms on.
"""

import sys

from unicorn import UC_ARCH_ARM, UC_HOOK_CODE, UC_MODE_THUMB, Uc, UcError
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
OSCILLATOR, GENERATOR, GENERATOR_USERS = 0x4000_0820, 0x4000_0C04, 0x4000_0C02
LINE_CONTROL, LINE_SENSES = 0x4000_1800, 0x4000_1818
LINE_DISABLE, LINE_ENABLE, LINE_CHANGED = 0x4000_1808, 0x4000_180C, 0x4000_1810
LINE_INTERRUPT = 1 << 4
TICK_CONTROL, TICK_RELOAD = 0xE000_E010, 0xE000_E014
INTERRUPT_ENABLE, INTERRUPT_PENDING_CLEAR = 0xE000_E100, 0xE000_E280
INTERRUPT_STATE, RESET_CONTROL = 0xE000_ED04, 0xE000_ED0C
WAIT_FOR_INTERRUPT = b"\x30\xbf"
ROUTED, READ, PULLED = 1, 2, 4
# The name printed beside each pin, with its group, number and line.
PINS = {
    "d0": (0, 22, 6),
    "d1": (0, 23, 7),
    "d4": (1, 10, 10),
    "d5": (1, 11, 11),
    "d7": (0, 21, 5),
    "d8": (0, 16, 0),
    "a1": (1, 2, 2),
    "a2": (1, 3, 3),
}
LINES = list(PINS.values())
LOADER_HZ = 48_000_000


class Port:
    """One group of 32 pins. Nothing drives a pin but what `--set` says, its
    own output or its pull."""

    def __init__(self):
        self.direction = self.output = 0
        self.settings = [0] * 32
        self.driven = {}

    def levels(self):
        level = 0
        for pin, settings in enumerate(self.settings):
            if pin in self.driven:
                high = self.driven[pin]
            elif self.direction >> pin & 1 or settings & PULLED:
                high = self.output >> pin & 1
            else:
                high = 0
            level |= high << pin
        return level

    def read(self, offset):
        if offset == 0x20:
            readable = sum(1 << n for n, s in enumerate(self.settings) if s & READ)
            return self.levels() & readable
        return self.settings[offset - 0x40] if 0x40 <= offset < 0x60 else 0

    def write(self, offset, value):
        if offset == 0x04:
            self.direction &= ~value
        elif offset == 0x08:
            self.direction |= value
        elif offset == 0x14:
            self.output &= ~value
        elif offset == 0x18:
            self.output |= value
        elif 0x40 <= offset < 0x60:
            self.settings[offset - 0x40] = value


class Board:
    def __init__(self, image, for_ms, changes):
        self.for_ms = for_ms
        self.changes = sorted(changes)
        self.ms = 0.0
        self.hz = LOADER_HZ
        self.ticks = 0
        self.ticked = False
        self.waits = 0
        self.led = False
        self.stopped = False
        self.said = []
        self.registers = {OSCILLATOR: 0x8707_0382}
        self.ports = [Port(), Port()]
        self.lines = {"changed": 0, "enabled": 0}
        self.interrupts = {"enabled": 0, "pending": 0}
        self.vectors = image[: 4 * 16]
        # Asking for the M-profile mode would replace the Cortex-M0 with a
        # Cortex-M33, which allows unaligned accesses and has a division.
        self.uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
        self.uc.ctl_set_cpu_model(UC_CPU_ARM_CORTEX_M0)
        self.uc.mem_map(0, 0x4_0000, 5)
        self.uc.mem_map(MEMORY, MEMORY_SIZE)
        self.uc.mem_write(MEMORY, b"\xa5" * MEMORY_SIZE)
        self.uc.mem_write(ORIGIN, image)
        for start in (0x4000_0000, 0x4000_1000, 0x4100_4000, 0xE000_E000):
            self.uc.mmio_map(start, 0x1000, self.read, start, self.write, start)
        # A literal can look like the instruction, and is never run.
        for at in range(0, len(image), 2):
            if image[at : at + 2] == WAIT_FOR_INTERRUPT:
                address = ORIGIN + at
                self.uc.hook_add(UC_HOOK_CODE, self.wait, begin=address, end=address)

    def vector(self, at):
        return int.from_bytes(self.vectors[4 * at : 4 * at + 4], "little")

    def read(self, _uc, offset, size, start):
        address = start + offset
        if 0x4100_4400 <= address < 0x4100_4500:
            return self.ports[address >> 7 & 1].read(address & 0x7F)
        if address == LINE_CHANGED:
            return self.lines["changed"]
        if address == TICK_CONTROL:
            counted, self.ticked = self.ticked, False
            return self.registers.get(address, 0) | counted << 16
        return self.registers.get(address, 0)

    def write(self, _uc, offset, size, value, start):
        address = start + offset
        if 0x4100_4400 <= address < 0x4100_4500:
            self.change_pins(
                lambda: self.ports[address >> 7 & 1].write(address & 0x7F, value)
            )
            self.show_led()
        elif address == LINE_CHANGED:
            self.lines["changed"] &= ~value
        elif address == LINE_ENABLE:
            self.lines["enabled"] |= value
            self.ask()
        elif address == LINE_DISABLE:
            self.lines["enabled"] &= ~value
        elif address == INTERRUPT_ENABLE:
            self.interrupts["enabled"] |= value
        elif address == INTERRUPT_PENDING_CLEAR:
            self.interrupts["pending"] &= ~value
            self.ask()
        elif address == INTERRUPT_STATE and value == 1 << 25:
            self.tick_pending = False
        elif address == RESET_CONTROL and value == 0x05FA_0004:
            self.stopped = True
            self.uc.emu_stop()
        else:
            self.registers[address] = value
            if address == GENERATOR and value == 0x1_0600:
                self.hz = 8_000_000 >> (self.registers[OSCILLATOR] >> 8 & 3)

    tick_pending = False

    def change_pins(self, change):
        """Note each line whose pin `change` moves, if it senses both ways."""
        before = [port.levels() for port in self.ports]
        change()
        running = (
            self.registers.get(GENERATOR_USERS) == 0x4005
            and self.registers.get(LINE_CONTROL) == 2
        )
        for port, number, line in LINES:
            moved = (before[port] ^ self.ports[port].levels()) >> number & 1
            sense = self.registers.get(LINE_SENSES + line // 8 * 4, 0)
            both = sense >> line % 8 * 4 & 7 == 3
            routed = self.ports[port].settings[number] & ROUTED
            if moved and both and routed and running:
                self.lines["changed"] |= 1 << line
        self.ask()

    def ask(self):
        """The pins' interrupt stays pending while an enabled line asks."""
        if self.lines["changed"] & self.lines["enabled"]:
            self.interrupts["pending"] |= LINE_INTERRUPT

    def show_led(self):
        port = self.ports[0]
        lit = bool(port.direction & port.output & LED)
        if lit != self.led:
            self.led = lit
            self.say(f"led {'on' if lit else 'off'}")

    def wait(self, uc, address, _size, _data):
        self.waits += 1
        while not (
            self.tick_pending or self.interrupts["pending"] & self.interrupts["enabled"]
        ):
            if not self.pass_time():
                self.uc.emu_stop()
                return
        uc.reg_write(UC_ARM_REG_PC, address + 2 | 1)

    def pass_time(self):
        """Go to the next tick or change, and say whether there is one."""
        control = self.registers.get(TICK_CONTROL, 0)
        tick = None
        if control & 1:
            tick = self.ms + (self.registers[TICK_RELOAD] + 1) * 1000 / self.hz
        change = self.changes[0][0] if self.changes else None
        times = [time for time in (tick, change) if time is not None]
        if not times or (self.for_ms is not None and min(times) > self.for_ms):
            self.ms = self.for_ms if self.for_ms is not None else self.ms
            return False
        self.ms = max(self.ms, min(times))
        if change is not None and change <= self.ms:
            _, port, number, high = self.changes.pop(0)
            self.change_pins(lambda: self.ports[port].driven.update({number: high}))
        if tick is not None and tick <= self.ms:
            self.ticked = True
            self.tick_pending = bool(control & 2)
        return True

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
            self.said.append(f"running, {self.waits} waits")
        else:
            self.said.append("timed out")


def main(arguments):
    for_ms, changes = None, []
    while arguments[:1] in (["--for"], ["--set"]):
        option, value, arguments = arguments[0], arguments[1], arguments[2:]
        if option == "--for":
            for_ms = int(value)
        else:
            ms, pin = value.split(":")
            name, level = pin.split("=")
            port, number, _ = PINS[name]
            changes.append((float(ms), port, number, int(level)))
    for path in arguments:
        with open(path, "rb") as file:
            board = Board(file.read(), for_ms, changes)
        board.run()
        print("; ".join(board.said), flush=True)


main(sys.argv[1:])
