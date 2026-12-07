# x86-64 Linux target

Builds a static ELF executable for x86-64 Linux. Instruction selection,
register allocation and encoding are `faun-x86-64`'s, which any x86-64
target can use. This crate is what is Linux's own: starting a program,
its system calls, and the image.

```sh
nix develop -c cargo build --locked --release -p faun
target/release/faun build crates/frontend/examples/hello.fn -o target/hello
target/release/faun emit target crates/frontend/examples/hello.fn
```
