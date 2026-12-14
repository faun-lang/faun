mod editor 'editors/justfile'
mod eval 'eval/justfile'
mod site 'site/justfile'

# List everyday recipes
[private]
default:
    @just --list --unsorted

# Format Rust, docs, configuration and Python
fmt:
    cargo fmt --all
    dprint fmt
    nixfmt flake.nix

# Check formatting, lint and build API docs
check:
    cargo fmt --all -- --check
    dprint check
    nixfmt --check flake.nix
    cargo clippy --locked --workspace --all-targets -- -D warnings
    RUSTDOCFLAGS='-D warnings' cargo doc --locked --workspace --no-deps

# Run all suites in the test shell
test:
    python3 -B eval/test_ratchet.py
    cargo nextest run --locked --workspace
    cargo test --locked --workspace --doc
    just editor::check
    just editor::test

# Test std from disk with the current debug binary
test-std:
    #!/usr/bin/env bash
    set -eu
    faun="${CARGO_TARGET_DIR:-target}/debug/faun"
    if [[ ! -x "$faun" ]]; then
        cargo build --locked
    fi
    FAUN_STD=std "$faun" test std/std.fn

# Update expected diagnostics and the float recognition table, then review the diff
bless:
    FAUN_BLESS=1 cargo nextest run --locked -p faun --test refused
    FAUN_BLESS=1 cargo nextest run --locked -p faun --test compiler barb_recognition::float_table_matches_standard

# Compare random programs across targets (see crates/fuzz/README.md)
[positional-arguments]
fuzz *args:
    cargo build --locked --release -q -p faun -p faun-fuzz
    @echo "compiler: $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- crates std || echo ', with changes not committed')"
    "${CARGO_TARGET_DIR:-target}/release/faun-fuzz" run "$@"
