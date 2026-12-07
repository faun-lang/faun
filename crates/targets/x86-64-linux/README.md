# x86-64 Linux target

The x86-64 Linux target reads the machine IR `faun-core` lowers, optimizes
and legalizes for every target, and implements `faun_core::targets::Target`.
Instruction selection, register allocation and encoding are `faun-x86-64`'s,
in `crates/x86-64`, which any x86-64 target can use. This crate is what is
Linux's own: `src/system.rs` starts a program and makes its system calls, and
`src/elf.rs` writes a static executable.

```sh
nix develop -c cargo build --locked --release -p faun
target/release/faun build crates/frontend/examples/hello.fn -o target/hello
target/release/faun emit target crates/frontend/examples/hello.fn
```
