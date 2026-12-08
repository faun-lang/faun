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
    fd -e fn -E refused_syntax -0 | xargs -0 tree-sitter parse --quiet --stat -p editors/tree-sitter-faun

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
    FAUN_BLESS=1 cargo nextest run -p faun --test barb_recognition float_table_matches_standard

# Run the standard library's expectations, read from its source so an edit needs no rebuild
test-std:
    FAUN_STD=crates/frontend/std cargo run -q -- test crates/frontend/std/std.fn

# Generate random programs and run each on the interpreter and every target; a disagreement is shrunk and written to fuzz-findings. `--seed N --count 1` replays a seed, and `--seconds`, `--jobs`, `--targets` bound the run; see crates/fuzz/README.md
[positional-arguments]
fuzz *args:
    cargo build --release -q -p faun
    cargo build --release -q -p faun-fuzz
    @echo "compiler: $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates || echo ', with changes not committed')"
    target/release/faun-fuzz run "$@"

# Build the same random programs for wasm32 with two compilers and flag each the candidate gives over `--factor` times the fuel or memory: `--candidate FAUN --incumbent FAUN`, compilers as `just eval` caches them
[positional-arguments]
fuzz-compare *args:
    cargo build --release -q -p faun-fuzz
    nix develop .#eval --command target/release/faun-fuzz compare "$@"

# Build the release binary
build:
    cargo build --release

# Run the project
run *args:
    cargo run -- {{ args }}
