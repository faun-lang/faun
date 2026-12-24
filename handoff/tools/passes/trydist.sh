# trydist.sh BRANCH NAME: builds with mimalloc 2 and with the dist profile
exec 7>/tmp/claude-0/s/021592350813/scratchpad/pp/tree.lock; flock -w 600 7 || exit 9
S=/tmp/claude-0/s/021592350813/scratchpad; cd $S/wt/passes; b=$1; n=$2
export CARGO_PROFILE_DEV_INCREMENTAL=false CARGO_PROFILE_TEST_INCREMENTAL=false
log() { echo "$* $(date +%T)" >> $S/pp/$n.log; }
git checkout -q -- .; git checkout -q --detach $b
sed -i 's/features = \["no_thp"\]/features = ["no_thp", "v2"]/' Cargo.toml
cargo build --locked --release -p faun > $S/pp/$n.v2build 2>&1; log "v2 build exit $?"; cp target/release/faun $S/pp/$n.v2.faun; git checkout -q -- Cargo.toml
env -u CARGO_PROFILE_RELEASE_INCREMENTAL cargo build --locked --config 'profile.dist.inherits="release"' --config 'profile.dist.lto="fat"' --config 'profile.dist.codegen-units=1' --config 'profile.dist.incremental=false' --profile dist -p faun > $S/pp/$n.dist 2>&1; log "dist exit $?"
cp target/dist/faun $S/pp/$n.dist.faun; rm -rf target/dist
log dist done
