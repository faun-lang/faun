# List the recipes
[private]
default:
    @just --list --unsorted

# Format everything
fmt:
    cargo fmt --all

# Check formatting, lint and build API docs
check:
    cargo fmt --all -- --check
    cargo clippy --locked --workspace --all-targets -- -D warnings
    cargo clippy --locked -p faun-playground --target wasm32-unknown-unknown -- -D warnings
    RUSTDOCFLAGS='-D warnings' cargo doc --locked --workspace --no-deps

# Run every test, or those of the packages given
test *packages="--workspace":
    cargo nextest run --locked {{ packages }}
    cargo test --locked {{ packages }} --doc

# Update expected diagnostics and the float recognition table, then review the diff
bless:
    FAUN_BLESS=1 cargo nextest run --locked -p faun --test refused
    FAUN_BLESS=1 cargo nextest run --locked -p faun --test compiler barb_recognition::float_table_matches_standard

# Build target/tiny/tiny-core. With musl it starts faster than with glibc.
[linux]
tiny-core:
    rustup target add {{ arch() }}-unknown-linux-musl
    cargo rustc --locked --profile tiny -p faun-tiny-cli --bin tiny-core \
        --target {{ arch() }}-unknown-linux-musl -- \
        -C target-feature=+crt-static -C relocation-model=static
    mkdir -p target/tiny
    cp target/{{ arch() }}-unknown-linux-musl/tiny/tiny-core target/tiny/

# Build target/tiny/tiny-core
[macos]
tiny-core:
    cargo build --locked --profile tiny -p faun-tiny-cli --bin tiny-core

# Compare random programs across targets (see src/fuzz/README.md)
[positional-arguments]
fuzz *args:
    cargo build --locked --release -q -p faun -p faun-fuzz
    "${CARGO_TARGET_DIR:-target}/release/faun-fuzz" run "$@"

# Compare the working compiler with a Git revision
[positional-arguments]
compare *args:
    python3 tools/compare.py "$@"
