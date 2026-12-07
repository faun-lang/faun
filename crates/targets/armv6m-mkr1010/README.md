# Arduino MKR WiFi 1010 target

The board's processor is an Arm Cortex-M0+, which runs Armv6-M Thumb code
with no operating system. [`faun-thumb`](../../thumb) generates the code, and
would for another board with such a processor. `src/image.rs` adds what is
this board's own: the vectors, the start of the program, and where everything
goes in memory.

A program gets the board's light and a timer. Both are Faun code in
`hosts/armv6m-mkr1010.fn`, over routines that read or write one register at
8, 16 or 32 bits. Only that module can call them.

## Loading a program

The flake's `mkr1010` shell has `bossac`, which writes a program to the
board over USB:

```sh
cargo run --release -- build --target armv6m-mkr1010 -o blink \
  crates/frontend/examples/mkr1010/blink.fn
nix develop .#mkr1010 --command \
  bossac --port=ttyACM0 -U --offset=0x2000 -w -v -R blink.bin
```

The board must be in its loader first, which it shows by fading the light in
and out. Press its reset button twice quickly. A Faun program has no USB code
of its own, so the board leaves the computer's list of devices while one
runs.

`host.exit!` restarts the board in its loader, ready for the next program. So
does a program that runs out of stack.

The offset matters: the loader is in the first 8 KiB of flash. On Linux the
serial port belongs to a group, `dialout` on most distributions.

## Memory

| Where                   | What                                     |
| ----------------------- | ---------------------------------------- |
| flash, from `0x2000`    | vectors, code, data, the globals' image  |
| memory, from its start  | the stack, which grows down to the start |
| memory, above the stack | the globals, copied from flash           |
| memory, above those     | the heap                                 |
| the last word of memory | what asks the loader to stay             |

With the stack lowest, running out of it faults rather than overwriting the
globals or the heap. A program without recursion keeps exactly the stack its
deepest calls need. One with recursion keeps a quarter of the memory, and
releasing a list of lists counts as recursion.

A program that fills the heap stops with status 2. One that runs out of stack
stops with status 3.

The loader leaves the clock at 48 MHz, and the start of the program sets it to
8 MHz, which depends on nothing the loader did. Running at 48 MHz would need
the start to slow the flash and calibrate an oscillator itself.

## Not yet

- **Interrupts and DMA.** The timer is polled.
- **Wi-Fi, USB and every other pin.**

## Testing

`board.py` runs images on QEMU's Cortex-M0, through Unicorn, which faults on
what the chip faults on. The chip around the processor is a model of only the
registers the host module uses.
