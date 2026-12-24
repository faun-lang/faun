# trytest.sh BRANCH NAME: machine, Barb and frontend tests
exec 7>/tmp/claude-0/s/021592350813/scratchpad/pp/tree.lock; flock -w 600 7 || exit 9
S=/tmp/claude-0/s/021592350813/scratchpad; cd $S/wt/passes; b=$1; n=$2
export CARGO_PROFILE_DEV_INCREMENTAL=false CARGO_PROFILE_TEST_INCREMENTAL=false
log() { echo "$* $(date +%T)" >> $S/pp/$n.log; }
git checkout -q -- .; git checkout -q --detach $b
python3 $S/pp/skip.py $S/wt/passes
cargo build --locked --release -p faun > $S/pp/$n.build 2>&1; log "build exit $?"
cp target/release/faun $S/pp/$n.faun; git checkout -q -- crates
timeout 1500 cargo nextest run --locked --no-fail-fast -p faun-machine -p faun-barb -p faun-frontend > $S/pp/$n.test 2>&1; log "test exit $?"
log tests done
[ -f $S/pp/$n.mut ] && bash $S/pp/$n.mut > $S/pp/$n.mutants 2>&1; git checkout -q -- crates; log mutants done
