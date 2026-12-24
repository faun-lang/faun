#!/bin/bash
# knob.sh BIN PROGS.. ; reads settings, one a line, on stdin: compile instructions and image bytes
# BENCHMARKS names the benchmarks checkout
bin=$1; shift; w=$(mktemp -d)
while read -r v; do printf '%-26s' "$v"; for p in "$@"; do
 r=$(env $v valgrind --tool=callgrind --callgrind-out-file=/dev/null $bin build -o $w/$p ${BENCHMARKS:-../benchmarks}/programs/$p/main.fn 2>&1 </dev/null | grep refs | sed 's/.*refs: *//;s/,//g')
 printf ' %s %.1fM %d;' $p $(echo "$r/1000000" | bc -l) $(stat -c %s $w/$p)
done; echo; done; rm -r $w
