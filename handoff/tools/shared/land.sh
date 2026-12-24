#!/usr/bin/env bash
# land.sh: from your worktree, fast-forward the integration branch to your HEAD and push it.
# Rebase first (git rebase claude/magical-fermi-my52ah) and pass the tests on the rebased tree, then: TESTED=<commit tested> land.sh
set -euo pipefail
S=/tmp/claude-0/s/021592350813/scratchpad; B=claude/magical-fermi-my52ah
exec 8>$S/land.lock; flock 8
[ -z "$(git status --porcelain)" ] || { echo "commit or stash first"; exit 1; }
me=$(git branch --show-current); [[ $me == agent/* ]] || { echo "run from an agent worktree"; exit 1; }
# A hold names the branches that may land and why the others wait.
if [[ -s $S/HOLD ]] && ! grep -qxF "$me" $S/HOLD; then echo "landing is on hold:"; cat $S/HOLD; exit 1; fi
git merge-base --is-ancestor $B HEAD || { echo "not rebased on $B: rebase, retest, land again"; exit 1; }
# What is landed is what was tested: TESTED names the commit the tests ran on, which must have the same files.
[ -n "${TESTED:-}" ] && git diff --quiet "$TESTED" HEAD || { echo "run the tests on this very tree, after the rebase, and land with TESTED=<that commit>"; exit 1; }
source $S/env.sh >/dev/null 2>&1; set -euo pipefail
cargo fmt --all -- --check
git -C /home/user/faun merge --ff-only -q "$me"
for wait in 2 4 8 16 0; do git -C /home/user/faun push -q -u origin $B && break; [ $wait = 0 ] && exit 1; sleep $wait; done
echo "$(date -u +%H:%M) $me landed $(git rev-parse --short HEAD): $(git log -1 --format=%s)" | tee -a $S/BOARD.md
