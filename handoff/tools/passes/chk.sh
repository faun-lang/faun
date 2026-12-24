# chk.sh BRANCH: cargo check outside the queue, one job
exec 7>/tmp/claude-0/s/021592350813/scratchpad/pp/tree.lock; flock -w 30 7 || { echo "the tree is in use"; exit 9; }
S=/tmp/claude-0/s/021592350813/scratchpad; cd $S/wt/passes; source $S/env.sh >/dev/null 2>&1; set +eu; cd $S/wt/passes
git checkout -q --detach $1
CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 nice cargo check --locked --tests --color never -p faun-barb -p faun-machine -p faun-driver -p faun 2>&1 | grep -A14 "^error\|^warning" | head -80; echo "check done $(date +%T)"
