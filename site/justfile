set working-directory := '..'

# The first port in 3000-3050 that nothing answers on at 127.0.0.1.
free_port := `bash -c 'for p in {3000..3050}; do (exec 3<>/dev/tcp/127.0.0.1/$p) 2>/dev/null || { echo $p; exit; }; done'`

# Build the site in target/site; GitHub Pages gives the address it is served at
build base_url="": (pages base_url)
    zola --root site build --force --output-dir target/site {{ if base_url == "" { "" } else { "--base-url " + base_url } }}

# Serve the site until interrupted, on a free port or the one given
serve port=free_port: (pages "http://127.0.0.1:" + port)
    zola --root site serve --port {{ port }} --base-url / --no-port-append

# Count what Faun does at a commit, the newest on main by default, for the history
count commit="": counts
    python3 history/history.py {{ commit }}

# The pages Zola is given, and the standard library's from `faun docs`, which
# lead back to the site at its address
[private]
pages base_url: counts
    #!/usr/bin/env bash
    set -euo pipefail
    commit=$(git rev-parse HEAD)
    home="{{ base_url }}"
    : "${home:=$(sed -n 's/^base_url = "\(.*\)"/\1/p' site/config.toml)}"
    home="${home%/}"
    python3 -B site/build.py "$commit"
    cargo build --locked --release -q -p faun
    rm -rf site/static/std
    FAUN_STD=std "${CARGO_TARGET_DIR:-target}/release/faun" docs std/std.fn -o site/static/std \
        --source-url "https://github.com/faun-lang/faun/blob/$commit/std" --home-url "$home/"

# The history's counts, from the branch that keeps them, unless already there
[private]
counts:
    #!/usr/bin/env bash
    set -euo pipefail
    if [[ ! -d target/counts/.git && ! -f target/counts/.git ]]; then
        git fetch -q origin history
        rm -rf target/counts
        mkdir -p target/counts
        git archive FETCH_HEAD | tar -x -C target/counts
    fi
