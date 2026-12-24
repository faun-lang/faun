# landrun.sh BRANCH: lint, every crate's tests and a release build of BRANCH in wt/passes
exec 7>/tmp/claude-0/s/021592350813/scratchpad/pp/tree.lock; flock -n 7 || { echo "the tree is in use"; exit 9; }
S=/tmp/claude-0/s/021592350813/scratchpad; cd $S/wt/passes; b=$1; n=${2:-land}
export CARGO_PROFILE_DEV_INCREMENTAL=false CARGO_PROFILE_TEST_INCREMENTAL=false
log() { echo "$* $(date +%T)" >> $S/pp/$n.log; }
rm -f $S/pp/$n.log; git checkout -q -- . ; git checkout -q --detach $b
cargo clippy --locked --workspace --all-targets --keep-going --color never -- -D warnings > $S/pp/$n.lint 2>&1 ; r=$?
log "lint exit $r"
cargo nextest run --locked --no-fail-fast -p faun-machine -p faun-barb -p faun-frontend -p faun-driver -p faun -p faun-x86-64 -p faun-aarch64 -p faun-wasm32 -p faun-armv6m -p faun-mos6502 > $S/pp/$n.test 2>&1; log "test exit $?"
cargo build --locked --release -p faun > $S/pp/$n.build 2>&1; log "build exit $?"
cp target/release/faun $S/pp/$n.faun; log done
b0=$(git merge-base $b claude/magical-fermi-my52ah); git checkout -q --detach $b0; cargo build --locked --release -p faun > $S/pp/$n.build0 2>&1; log "base $b0 exit $?"; cp target/release/faun $S/pp/$n.base.faun
git checkout -q --detach $b; cargo clippy --locked --workspace --all-targets --keep-going --color never -- -D warnings > $S/pp/$n.lint 2>&1; log "lint of the tip exit $?"
