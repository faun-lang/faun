#!/usr/bin/env bash
# Usage: same_output.sh BASE_FAUN NEW_FAUN TARGET
#
# Compiles every program in the repository that has a `main!` with both
# compilers for TARGET, at both sizes, and compares the images byte for byte.
# For a target `just eval` does not measure.
set -u
base="$1"; new="$2"; target="$3"
out="$(mktemp -d)"
same=0; differ=0; skipped=0
while IFS= read -r program; do
  for flag in "" "--small"; do
    "$base" build $flag --target="$target" -o "$out/base" "$program" >/dev/null 2>&1; a=$?
    "$new" build $flag --target="$target" -o "$out/new" "$program" >/dev/null 2>&1; b=$?
    if [ $a -ne 0 ] && [ $b -ne 0 ]; then skipped=$((skipped+1)); continue; fi
    if [ $a -eq $b ] && cmp -s "$out/base" "$out/new"; then same=$((same+1)); else differ=$((differ+1)); echo "DIFFERS: $program $flag"; fi
  done
done < <(grep -rlE '^main! *:' --include='*.fn' crates/frontend/examples eval probes 2>/dev/null | sort)
rm -rf "$out"
echo "$target: $same identical, $differ differ, $skipped built by neither"
[ "$differ" -eq 0 ]
