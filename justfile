# List the recipes
[private]
default:
    @just --list --unsorted

# Format everything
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

# Run every test, or those of the packages given, and regenerate the tree-sitter parser
test *packages="--workspace":
    python3 -B eval/test_compare.py
    cargo nextest run --locked {{ packages }}
    cargo test --locked {{ packages }} --doc
    cd editors/tree-sitter-faun && tree-sitter generate && tree-sitter test
    fd -e fn -E refused_syntax -0 | xargs -0 tree-sitter parse --quiet --stat -p editors/tree-sitter-faun

# Update expected diagnostics and the float recognition table, then review the diff
bless:
    FAUN_BLESS=1 cargo nextest run --locked -p faun --test refused
    FAUN_BLESS=1 cargo nextest run --locked -p faun --test compiler barb_recognition::float_table_matches_standard

# Compare random programs across targets (see crates/fuzz/README.md)
[positional-arguments]
fuzz *args:
    cargo build --locked --release -q -p faun -p faun-fuzz
    "${CARGO_TARGET_DIR:-target}/release/faun-fuzz" run "$@"

# Compare what this compiler and origin/main's build (see eval/README.md)
[positional-arguments]
compare *args:
    nix develop .#eval --command python3 eval/compare.py "$@"

# Build the website in target/site
site base_url="https://faun-lang.org": (pages base_url)
    zola --root site build --force --output-dir target/site --base-url {{ base_url }}

# Serve the website until interrupted
serve port="3000": (pages "http://127.0.0.1:" + port)
    zola --root site serve --port {{ port }} --base-url / --no-port-append

# What Zola reads: the history's counts, from the branch that keeps them, its
# data, and the standard library's pages
[private]
pages base_url:
    #!/usr/bin/env bash
    set -euo pipefail
    if [[ ! -e target/counts ]]; then
        git fetch -q origin history
        mkdir -p target/counts
        git archive FETCH_HEAD | tar -x -C target/counts
    fi
    python3 -B site/build.py
    cargo build --locked --release -q -p faun
    rm -rf site/static/std
    FAUN_STD=std "${CARGO_TARGET_DIR:-target}/release/faun" docs std/std.fn -o site/static/std \
        --source-url "https://github.com/faun-lang/faun/blob/$(git rev-parse HEAD)/std" --home-url "{{ base_url }}/"
