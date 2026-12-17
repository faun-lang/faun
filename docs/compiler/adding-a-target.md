# Adding a target

Each target has a Rust implementation that writes images and a Faun
package that declares the routines available to programs. A single Rust
crate can implement several targets, as [the 6502 crate](../../crates/targets/mos6502/NOTES.md)
does for sim65 and the NES.

## The Faun package

It is a directory, `std/targets/<target>`. Two modules are enough to
run a program.

`system.fn` declares what the target provides, as definitions without a body:

```ruby ignore
export {write!, exit!}

write! : (Nat, List(U8)) => Nat
exit! : U8 => []
```

Two rules divide the package:

- **A routine is one platform operation:** one system call, one memory access,
  one import call or one hook call. Anything built on top is Faun, in the
  target's host module. The exceptions keep to a protocol the platform sets:
  - Linux's clock calls the vDSO, which the kernel provides in place of a
    system call.
  - The Windows routines call its libraries, since Windows has no stable
    system calls.
  - The NES `frame_shown!` waits for the NMI handler's OAM DMA, palette, PPU
    and pad work.
  - The mkr1010 `exit!` is the fixed sequence of stores that hands control to
    the bootloader.
  - macOS's monotonic clock reads `cntvct_el0` and `cntfrq_el0` and divides,
    which is borderline.
- **`system.fn` holds exactly the routines,** so it shows the whole platform
  at a glance. A type may be declared there to give routines their parameter
  types where all its methods are routines. Every definition with a body goes
  in `host.fn`, or in a module beside it where `host.fn` would grow unwieldy,
  such as the `calls.fn` of a target with an operating system, which says
  what the system's numbers mean.

`host.fn` is the package's root. What it exports is what a program sees as
`std.host`, and `start!` runs the program:

```ruby ignore
package {}

import system {write!, exit!: system_exit!}

export {Host}

start! : (Host => []) => []
start!(main!) -> main!(Host)

Host : [Host].(
  println! : (Host, Str) => {}
  println!(_, text) -> (
    write!(1, "${text}\n".to_utf8())
    {}
  )

  exit! : (Host, U8) => []
  exit!(_, status) -> system_exit!(status)
)
```

With those two modules, this program runs. A test builds it from this page:

```ruby ignore
main!(host) -> (
  host.println!("hello from ${40 + 2}")
  host.exit!(0)
)
```

From there, copy what the target can support from a target that has it.
`targets/shared` has the types for streams and files and the functions that read or
write a whole stream. [A target's package](../language/host-effects.md#a-targets-package) says
what belongs where.

## A routine's signature

The compiler reads how to call a routine off its Faun signature:

| In the signature              | The target is passed, or returns             |
| ----------------------------- | -------------------------------------------- |
| `Nat`, `U8`, or a type of one | a word                                       |
| `U64`, where a word is less   | 64 bits, as words from the least significant |
| `List(U8)`                    | an address and a length                      |
| `List(List(U8))`              | address and length pairs, and how many: 64   |
| `{}`                          | nothing                                      |
| a result of `[]`              | it does not return                           |
| a result of `(List(U8), Nat)` | room to fill, as below                       |

A routine that returns bytes takes how many there is room for as its last parameter.
The target is passed the address of the room before that number, and returns how
many bytes it filled, or a number above the room for an error. The room is a new
buffer, or, where the parameter before the number is `List(U8)`, the room after those
bytes: the routine returns them followed by what it filled, written in place where
nothing else holds them. So `read!`, which is `(Handle, List(U8), Nat) -> (List(U8),
Nat)`, is called with a handle, an address and a size, as a kernel's `read` is, and
a read of a fresh chunk passes `[]`.

The pairs of a list of byte strings are words in the caller's frame, for its first
64 strings at most. That is what `writev` and WASI's `fd_write` read, so
`write_pieces!` passes them straight to the system.

- **A name ending in `!` is an effect.** Every call of one is made, in order. A call
  of any other routine may be dropped where nothing reads its result.
- **Whatever reads from outside the program is an effect,** and is declared with
  `!`, even when it changes nothing: the arguments, the clock, random bytes. A
  routine without `!` must answer from what it is passed alone, since the compiler
  may move its call, repeat it or drop it.
- **`close!` consumes what it is passed.** That makes the type of its parameter a
  resource, which a program must consume exactly once.
- **Nothing checks the signature against the target.** A routine declared with one
  parameter too few passes the target whatever is in that register, so read both
  together.

The compiler generates two routines from others: `argument_byte!` from
`argument_array`, and `command_unit!` from `command_line`. On Linux, macOS, WASI and
sim65 the arguments are read with `argument_count! : {} => Nat` and
`argument_byte! : (Nat, Nat) => U8`, the byte at a place in one argument, and on
Windows with `command_unit! : Nat => U16`, a unit of the command line. A target's
`Host` turns them into a list in Faun, in its effect `args! : Host => List(List(U8))`;
`start!` reads nothing before `main!` runs.

## The Rust crate

Implement [`faun_machine::targets::Target`](../../crates/machine/src/targets/mod.rs)
in [crates/targets](../../crates/targets) and register the target in
[the CLI](../../crates/cli/src/main.rs). Each system defines the following.

- **Whether the target implements a routine,** by name. It is read from the table in
  which the code generator looks a routine up, so there is one list.
- **Each routine's code.** On Linux, a routine that only passes words to the kernel is
  one line: its name and its number.
- **What every program needs**: `exit!`, and memory. A target either grows its memory
  on request or owns all of it ([memory](memory.md)).

Each target keeps its system routines in its own table, each a name and a small
function that performs the routine with the target's code generator, as
[the mkr1010's](../../crates/targets/armv6m-mkr1010/src/system/mod.rs) and
[the 6502's](../../crates/targets/mos6502/src/system/mod.rs) do. The table is the
only list of the routines: `provides` asks it, and the code generator finds each
call's routine in it.

Where the image must be settled before any code is written, an entry also says
what its routine needs, as each entry in
[wasm's](../../crates/targets/wasm32-wasi/src/system/mod.rs) names the WASI
functions it imports and says whether it ends the program, and each in the
6502's says whether the start fetches the arguments for it, whether memory keeps a
heap for it, and how many bits of its operands it reads. Where the code is
written first, the image reads it off the instructions instead, as the mkr1010
keeps a heap only where an instruction loads where the heap is. No target asks
for a routine by name outside its table: a fact about a routine comes from its
entry, its instructions or its declaration.

A target that allocates registers with
[the shared selector](../../crates/codegen/regalloc/src/selection.rs) builds each
routine where the program calls it, during selection, as the tables of
[macOS](../../crates/targets/aarch64-macos/src/system/mod.rs),
[Linux](../../crates/targets/x86-64-linux/src/system/mod.rs) and
[Windows](../../crates/targets/x86-64-windows/src/system/mod.rs) do. An entry is a
name and a function that takes the call's operands and returns what holds its
result, and it builds the routine from the same instructions selection uses for
everything else, appended with `Selector::emit_vregs` over registers from
`Selector::temporary`: constants, arithmetic, loads and stores, selects, a slot of the
frame (`Selector::routine_bytes`), and branches between blocks it adds
(`Selector::split` and `Selector::terminate`). `Selector::define_as` then reads the
call's result as what the routine left it in, so no copy is written. On x86-64 a
`Builder` wraps these for the tables of both systems.

A routine adds a target instruction only for what nothing else does, and says in
its operand constraints which registers it reads and answers in and in its clobbers
which it overwrites. The allocator places it by those as it does any instruction,
and lowering writes each in a few fixed instructions, so selection, allocation and
lowering each finish their work before the next begins:

- On macOS, the system call, `svc #0x80`, whose operands are fixed to x0 to x5 and
  its result to x0 and which overwrites x0 to x5, the `csneg` that turns the carry
  flag it sets into `-errno`, the reads of the system counter, and the address where
  the start keeps the arguments.
- On Linux, the system call, `syscall`, whose number goes in rax, its operands in
  rdi, rsi, rdx, r10, r8 and r9 and its result in rax, and which overwrites rcx and
  r11; a call under the C convention, for the vDSO's clock; the address of data the
  system keeps, such as the vDSO's clock; the count and the addresses of the
  arguments, which the start keeps; and the end of the program.
- On Windows, a call of an imported function under Windows's convention: its first
  four operands in rcx, rdx, r8 and r9 and the rest on the stack above the 32 bytes
  of shadow space, aligned wherever the frame is, answering in rax and overwriting
  what Windows lets a function overwrite. Its routines also use the address of data
  the system keeps, such as the buffer a path is copied to.

What the program's start must do and what data the image keeps are read from the
instructions selected, before registers are allocated: macOS and Linux ignore
`SIGPIPE` and Windows sets the console's code page where a routine writes, the start keeps
the arguments where an instruction asks for them, and Windows imports exactly the
functions called.

A test beside each table, `routines_match_declarations`, checks that it performs
exactly what the target's `system.fn` declares without a body and what the compiler
calls itself, and `routines_are_named_once` beside the x86-64 and macOS tables checks
that no name is listed twice. No code generator has an operation of its own for any
routine, and nothing shared between targets names one: two targets that perform the
same routine each write it in their own table.

Look in [crates/codegen](../../crates/codegen) for reusable instruction
selection, register allocation and encoding. For example, Linux and
Windows both use [x86-64](../../crates/codegen/x86-64), and macOS
uses the shared selector and allocator of
[regalloc](../../crates/codegen/regalloc) with its own lowering and encoding.
Each supplies its own startup code, system routines and executable format.

## Tests

The compiler's shared programs run on a target that includes them, with a command to
run an image. The test of the host's surface finds each target's package, and the
target is added to each tier whose methods it has. A frontend test checks that every
definition without a body is in a `system.fn`, and that a `system.fn` has no other.
