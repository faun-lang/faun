# Adding a target

A target is a Rust crate that writes images, and a Faun package that says what a
program can do there. They meet at a short list of routines. Each routine is declared
once, in Faun.

## The Faun package

It is a directory, `crates/frontend/std/targets/<target>`. Two modules are enough to
run a program.

`system.fn` declares what the target provides, as definitions without a body:

```ruby ignore
export {write!, exit!}

write! : (Nat, List(U8)) => Nat
exit! : U8 => []
```

`host.fn` is the package's root. What it exports is what a program sees as
`std.host`, and `start!` runs the program:

```ruby ignore
package {}

import system {write!, exit!}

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
  exit!(_, status) -> exit!(status)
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
write a whole stream. [A target's package](../host-effects.md#a-targets-package) says
what belongs where.

## A routine's signature

The compiler reads how to call a routine off its Faun signature:

| In the signature              | The target is passed, or returns             |
| ----------------------------- | -------------------------------------------- |
| `Nat`, `U8`, or a type of one | a word                                       |
| `U64`, where a word is less   | 64 bits, as words from the least significant |
| `List(U8)`                    | an address and a length                      |
| `{}`                          | nothing                                      |
| a result of `[]`              | it does not return                           |
| a result of `(List(U8), Nat)` | a buffer to fill, as below                   |

A routine that returns bytes takes how many there is room for as its last parameter.
The target is passed the address of a new buffer before that number, and returns how
many bytes it filled, or a number above the room for an error. So `read!`, which is
`(Handle, Nat) -> (List(U8), Nat)`, is called with a handle, an address and a size,
as a kernel's `read` is.

- **A name ending in `!` is an effect.** Every call of one is made, in order. A call
  of any other routine may be dropped where nothing reads its result.
- **`close!` consumes what it is passed.** That makes the type of its parameter a
  resource, which a program must consume exactly once.
- **Nothing checks the signature against the target.** A routine declared with one
  parameter too few passes the target whatever is in that register, so read both
  together.

The compiler generates three routines from others: `stop` from `write!` and `exit!`,
`argument` from `argument_array`, and `command_unit` from `command_line`.

## The Rust crate

Implement `faun_core::targets::Target`, and add the target to the list in
`crates/cli/src/main.rs`. Most of it is the processor. What is the system's is:

- **`provides`**: whether the target implements a routine, by name. Read it from the
  table in which the code generator looks a routine up, so there is one list.
- **Each routine's code.** On Linux, a routine that only passes words to the kernel is
  one line: its name and its number.
- **What every program needs**: `exit!`, and memory. Memory is `grow`, or `heap_start`
  and `heap_bytes` where the target owns all of it ([memory](memory.md)).

A target for a processor that already has a crate starts from that crate, as
`x86_64-windows` does from `faun-x86-64`.

## Tests

- `crates/core/tests/support/backend.rs` runs the shared programs on a target that
  includes it, with a command to run an image.
- `crates/cli/tests/host_surface.rs` finds each target's package. Add the target to
  each tier whose methods it has.
- `targets_declare_routines_in_system`, in the frontend, checks that every definition
  without a body is in a `system.fn`.
