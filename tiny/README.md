# How quickly can Faun build Hello World?

Two experimental compilers emit static Linux x86-64 executables for
[hello.fn](../examples/hello.fn) and [minimal-hello.fn](../examples/minimal-hello.fn).
They both write the program's literal bytes and machine instructions directly into
an ELF file. Neither invokes an assembler, a linker or the Faun optimizer.

- `tiny` uses Faun's parser and literal decoder. It checks the shape of one
  `main!` with a host parameter, literal writes and a final decimal exit
  status from 0 to 255. It accepts `print!`, `println!` and the discarded
  `stdout.write_some!` call in the minimal example. It skips package loading,
  general type checking and specialization.
- `tiny-barb` runs the normal frontend with Faun's built-in standard library.
  It follows the entry through unoptimized Barb, evaluating known constructors,
  matches and calls until it reaches a supported host operation. It identifies
  operations by their names and library origin. It rejects unknown values it
  needs to inspect, unsupported calls and programs beyond its evaluation limit.

A write and an exit are the only two operations needed here. A print retries
short writes and exits with status 1 on failure. The minimal example attempts
one write and ignores the result. Both compilers require a fresh output path.

## Run

From the repository root on Linux x86-64, with the Rust toolchain in
`rust-toolchain.toml` and Python 3, run the following commands.

```sh
cargo build --release --locked -p faun -p faun-tiny --features faun-tiny/barb
out=$(mktemp -d)
target/release/tiny build examples/hello.fn -o "$out/hello"
"$out/hello"
target/release/tiny-barb build examples/minimal-hello.fn -o "$out/minimal"
"$out/minimal"
```

To build only the direct compiler and its dependencies, run
`cargo build --release --locked -p faun-tiny`.

## Measure

```sh
cd target/release
python3 ../../tiny/check.py "$PWD/faun" "$PWD/tiny" "$PWD/tiny-barb"
python3 ../../tiny/bench.py ./faun ./tiny ./tiny-barb --runs 100 --csv cold.csv
python3 ../../tiny/bench.py ./faun ./tiny ./tiny-barb --runs 100 --internal --csv stages.csv
```

The benchmark pins one logical CPU, rotates the order and gives each invocation
a new process, source directory, comment and output path. It checks the output,
newline and exit status of every binary outside the timed interval. One warmup
round lets the OS keep executable pages resident. There is no reuse of compiled
user programs. The launch row runs `/bin/true` with the same arguments.

Use the first run for elapsed time from process launch to completion. The second
records the prototypes' internal timers. They start just before reading the
source, after argument handling and standard library registration. One stops when
the ELF bytes are ready and one after closing the output file. No timer waits
for durable storage. These small programs have no input-dependent control flow,
arithmetic or memory management. The results do not predict speedups on those
workloads.

## Measure the cost of process startup

To compare static builds on Linux with the GNU C static libraries installed,
run these commands from the repository root. They apply the same settings to
the final link for each compiler and replace the release binaries.

```sh
set -- -C target-feature=+crt-static -C relocation-model=static -C strip=symbols
cargo rustc --release --locked -p faun --bin faun -- "$@"
cargo rustc --release --locked -p faun-tiny --bin tiny -- "$@"
cargo rustc --release --locked -p faun-tiny --features barb --bin tiny-barb -- "$@"
```

Repeat the measurements with fresh CSV paths. The launch reference is still
the system's `/bin/true`, which can have different dynamic loader costs.

[Arithmetic, recursion and the SSA comparison](CORE.md) use the separate `tiny-core` binary.
