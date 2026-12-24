#!/usr/bin/env bash
# (samples already taken of the same images are used again)
# time.sh NAME "COMPILER..." [PROGRAM...] : a timing run through the gate, its result in results/NAME.json
S=$(dirname "$(readlink -f "$0")"); name=$1; compilers=$2; shift 2
cd /vault/repos/.worktrees/benchmarks/timing
systemctl --user reset-failed faun-time 2>/dev/null
$S/quietly bash -c "L=\$(python3 $S/arena.py $compilers) && nix develop -c just bench \$L $*" > $S/logs/$name.log 2>&1; echo "bench $?"
cp $(ls -t results/*.json | head -1) $S/results/$name.json; tail -1 $S/logs/$name.log
