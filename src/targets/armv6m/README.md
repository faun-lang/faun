# Arduino MKR WiFi 1010 target

The board has an Arm Cortex-M0+ processor, which runs Armv6-M Thumb code, and
no operating system. The crate generates that code and the parts that are
specific to this board: the interrupt vectors, the code that starts the
program, and the layout of memory.

A program can use the board's light, eight of its pins and a timer. The host
module implements them in Faun. It calls routines that read or write a
register of 8, 16 or 32 bits, sleep until an interrupt is pending, or exit.
Only the host module can call these routines.

## Other devices

Use `host.bus` for a device that the host module doesn't support. It reads and
writes the registers of the chip's devices, so an ordinary package can support
a serial port, for example, if `main!` passes it the bus.

The bus reaches only addresses from `0x40000000`, where the devices are, so a
wrong address can't overwrite the program's memory directly. A device still
can: the DMA controller writes memory and the flash controller erases flash.
The bus can also change the registers that the pins and the timer use. Pass it
only to code that you trust with all of this.

## Pins and waiting

[`button.fn`](../../../examples/mkr1010/button.fn) is an example.
`host.wait!` sleeps until one of its sources is ready and returns the value
paired with it. If a pin changes while the program is busy, the next wait
for that pin returns at once. Several changes before a wait count as one.

Interrupts stay masked, so they never run a handler. A masked interrupt still
wakes the processor, and the program then reads the device to find out what
happened. A program is therefore never interrupted partway through its work,
and shares no data with a handler. The cost is that it notices a change only
when it next calls `host.wait!`.

The eight pins are the ones that Arduino documents for interrupts, except pin
9 and the light's pin. Each has its own interrupt line, so a program can wait
for any of them together. **The pins use 3.3 volts, and 5 volts on one damages
the board.** A pin is not a resource, so a program can configure a pin as an
output while it still has an `Input` for the same pin.

## Loading a program

`bossac`, from [BOSSA](https://github.com/shumatech/BOSSA), writes a program
to the board over USB:

```sh
cargo run --release -- build --target armv6m-mkr1010 -o blink \
  examples/mkr1010/blink.fn
bossac --port=ttyACM0 -U --offset=0x2000 -w -v -R blink.bin
```

The board must be in its loader first. Press its reset button twice quickly,
and the light fades in and out. While a Faun program runs, the board doesn't
appear in the computer's list of USB devices, because the program has no USB
code.

When a program calls `host.exit!`, or runs out of heap or stack, the board
restarts in its loader, ready for the next program.

The offset keeps the loader, which is in the first 8 KiB of flash. On Linux you
need permission to use the serial port. On most distributions, members of the
group `dialout` have it.

## Memory

| Where                   | What                                     |
| ----------------------- | ---------------------------------------- |
| flash, from `0x2000`    | vectors, code, data, the globals' image  |
| memory, from its start  | the stack, which grows down to the start |
| memory, above the stack | the globals, copied from flash           |
| memory, above those     | the heap                                 |
| the last word of memory | the request for the loader to stay       |

The stack is lowest, so a program that runs out of stack faults before it can
overwrite the globals or the heap. If a program uses the heap but has no
recursion, the stack gets exactly the space that its deepest calls need. With
recursion, the stack gets a quarter of the memory that the globals leave.
Releasing a list of lists counts as recursion. If a program doesn't use the
heap, the stack gets all of that memory.

A program that runs out of heap stops with status 2, and one that runs out of
stack stops with status 3.

The loader leaves the clock at 48 MHz. The start of the program sets it to
8 MHz, which works whatever the loader did. To run at 48 MHz, the start would
have to slow down reads from flash and calibrate an oscillator itself.

## Not yet

The host module doesn't support:

- DMA, or any interrupts except those of the pins and the timer
- Wi-Fi, USB, the serial buses, analog inputs or the other pins

## Testing

`board.py` runs images on QEMU's Cortex-M0, through Unicorn. Like the chip, it
faults on an unaligned access and on an instruction that Armv6-M lacks. The
script models only the registers that the host module uses.
