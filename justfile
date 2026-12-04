set dotenv-load
set lazy

# Display available recipes
default:
    just --list --unsorted

alias fmt := format

# Format the code and docs
format:
    just --fmt
    dprint fmt
    fd -e nix -X nixfmt
    # The trailing `.` is required: with no path, ripgrep reads stdin when
    # stdin is not a TTY and blocks forever instead of searching the tree.
    rg -l '[^\n]\z' --multiline . | xargs -r sed -i -e '$a\\'
    cargo fmt --all

# Check formatting and lint without changing files
check:
    just --fmt --check
    dprint check
    @fd -e md --hidden -E .git -X awk '/^[[:space:]]*[|]/ && length($0) > 80 {print FILENAME ":" FNR ": table row is " length($0) " chars (>80)"; bad=1} END {exit bad}'
    fd -e nix -X nixfmt --check
    ! rg -l '[^\n]\z' --multiline .
    cargo fmt --all -- --check
    cargo clippy --workspace --all-targets -- -D warnings
    RUSTDOCFLAGS='-D warnings' cargo doc --workspace --no-deps
    just tree-sitter-fresh

# Run the test suite: every test at once, the doc tests nextest skips, then the tree-sitter grammar's
test:
    python3 -B crates/frontend/examples/benchmarks-game/test_lab.py
    python3 -B eval/test_ratchet.py
    cargo nextest run --workspace
    cargo test --workspace --doc
    just tree-sitter

# Generate the tree-sitter grammar, run its corpus, and read every program with it
tree-sitter:
    cd editors/tree-sitter-faun && tree-sitter generate && tree-sitter test
    fd -e fn -0 | xargs -0 tree-sitter parse --quiet --stat -p editors/tree-sitter-faun

# Fail if the committed tree-sitter parser is not what grammar.js generates
[private]
tree-sitter-fresh:
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT
    cd editors/tree-sitter-faun
    tree-sitter generate -o "$out"
    if ! diff -rq -x scanner.c "$out" src; then
        echo "editors/tree-sitter-faun/src is stale: run just tree-sitter and commit it" >&2
        exit 1
    fi

# Build the tree-sitter grammar and link it, with its queries, into Helix's runtime
helix:
    #!/usr/bin/env bash
    set -euo pipefail
    runtime="${XDG_CONFIG_HOME:-$HOME/.config}/helix/runtime"
    mkdir -p "$runtime/grammars" "$runtime/queries"
    # The out-link keeps the build from garbage collection.
    nix build .#tree-sitter-faun --out-link "$runtime/tree-sitter-faun"
    ln -sfn ../tree-sitter-faun/parser "$runtime/grammars/faun.so"
    ln -sfn ../tree-sitter-faun/queries "$runtime/queries/faun"

# Score the benchmarks-game programs against the game's C programs; `--game` measures at its sizes
benchmarks-game *args:
    cargo build --release -q -p faun
    python3 crates/frontend/examples/benchmarks-game/run.py {{ args }}

# Verify and compare x86 compilers and sources; run from the trusted prep tree
codegen-lab *args:
    python3 -B crates/frontend/examples/benchmarks-game/lab.py {{ args }}

# Time the benchmark programs pinned to `cpu`; `--faun LABEL=PATH` compares compilers
bench cpu *args:
    cargo build --release -q -p faun
    python3 crates/frontend/examples/bench/run.py --cpu {{ cpu }} {{ args }}

# Score this checkout (or a revision) against origin/main, or a named incumbent; `--log` appends the row, its idea the commit's subject or `--idea TEXT`; see RATCHET.md
[positional-arguments]
eval *args:
    nix develop .#eval --command python3 eval/ratchet.py eval "$@"

# Log the newest evaluation, or a named report, as kept though not accepted: `just override "why" [report]`; an override, which is mine to make
[positional-arguments]
override why *report:
    python3 eval/ratchet.py override "$@"

# Measure the incumbent against itself: any difference is the evaluator's noise
[positional-arguments]
noise *args:
    nix develop .#eval --command python3 eval/ratchet.py noise "$@"

# On the trunk after a merge: measure origin/main against itself and write ratchet/standings.md, Faun beside C, from that report
standings:
    just noise
    python3 eval/ratchet.py standings > ratchet/standings.md

# Write every refused program's .err, and Barb's table of the standard's float code, from what the compiler says now; read the diff
bless:
    FAUN_BLESS=1 cargo nextest run -p faun --test refused
    FAUN_BLESS=1 cargo nextest run -p faun --test barb_recognition the_reference_float_table

# Run the standard library's expectations, read from its source so an edit needs no rebuild
test-std:
    FAUN_STD=crates/frontend/standard cargo run -q -- test crates/frontend/standard/standard.fn

# Play the cartridges the tests build in Mesen, without a window: what a console does with a program
test-nes:
    nix develop .#nes --command cargo nextest run -p faun --test nes --run-ignored all

# Build a program as a Nintendo cartridge and open it in Mesen: `just play crates/frontend/examples/nes/bricks/main.fn`
[positional-arguments]
play *args:
    nix develop .#nes --command cargo run -q --release -p faun -- run --target mos6502-nes "$@"

# Build the release binary
build:
    cargo build --release

# Run the project
run *args:
    cargo run -- {{ args }}
