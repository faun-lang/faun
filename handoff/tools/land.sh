#!/usr/bin/env bash
# land.sh NAME OLD SEED: build merge-main's head as faun-NAME and the fuzzer, check it, push over OLD, fuzz ten minutes.
S=$(dirname "$(readlink -f "$0")"); name=$1 old=$2 seed=$3; cd /vault/repos/.worktrees/faun/merge-main || exit 1
echo "head $(git rev-parse --short HEAD)"; git ls-files src library Cargo.toml Cargo.lock | xargs touch
$S/heavy $S/in cargo build -q --release -p faun -p faun-fuzz || exit 1
cp target/release/faun $S/bin/n1 && mv $S/bin/n1 $S/bin/faun-$name; cp target/release/faun-fuzz $S/bin/n1 && mv $S/bin/n1 $S/bin/fuzz
rm -f $S/logs/test.txt; NEXTEST_TEST_THREADS=8 $S/heavy bash $S/all2.sh; e=$?; echo "exit $e"; grep -E "Summary|FAIL" $S/logs/test.txt; git status --short
if [ $e = 0 ] && grep -q Summary $S/logs/test.txt && ! grep -q FAIL $S/logs/test.txt; then
  git push --force-with-lease=claude/magical-fermi-my52ah:$old origin claude/magical-fermi-my52ah 2>&1 | tail -1
else echo "NOT PUSHED"; exit 1; fi
rm -rf $S/fz; mkdir -p $S/fz/{f,w}
$S/heavy $S/in $S/bin/fuzz run --faun $S/bin/faun-$name --known $PWD/src/fuzz/known --seed $seed --seconds 600 --jobs 10 --findings $S/fz/f --work $S/fz/w > $S/logs/fuzz-$name.txt 2>&1
echo "fuzzed $?"; grep -E "^[0-9]+ programs" -A1 $S/logs/fuzz-$name.txt | cut -c1-220
