#!/bin/bash
# cc.sh PROGRAM FAUN...: instructions (millions) each compiler takes to build a benchmark
p=$1; shift; o=$(mktemp); echo -n "$p "
for f in "$@"; do valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$f" build "${BENCH:-/home/user/benchmarks}/programs/$p/main.fn" -o "$o" 2>&1 | grep "I *refs" | sed 's/.*refs: *//;s/,//g' | awk '{printf "%.1fM ",$1/1e6}'; done; echo; rm -f "$o"
