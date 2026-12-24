cd /vault/repos/.worktrees/faun/merge-main
S=$(dirname "$(readlink -f "$0")")
cat > $S/all3.sh <<'I'
just fmt; just check > $S/logs/check.txt 2>&1; grep -A9 "^error" $S/logs/check.txt | head -30; tail -1 $S/logs/check.txt
cargo nextest run --locked --workspace --no-fail-fast > $S/logs/test.txt 2>&1; grep Summary $S/logs/test.txt; grep "panicked" -A6 $S/logs/test.txt | cut -c1-250 | head -60
cargo nextest run --locked -p faun --test nes --run-ignored all 2>&1 | grep -E "Summary|FAIL|left|right" | cut -c1-900
I
S=$S $S/in bash $S/all3.sh
git status --short
