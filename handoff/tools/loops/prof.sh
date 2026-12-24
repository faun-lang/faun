#!/usr/bin/env bash
# prof.sh FAUN PROGRAM [LINES] [TAG]: build a benchmark with symbols, count it at its quick size with callgrind, and print its
# functions. The image and counts stay in $OUT (default /tmp/prof) as PROGRAM.TAG and PROGRAM.TAG.cg, for hot.py.
B=${FAUN_BENCHMARKS:?a checkout of faun-lang/benchmarks}; O=${OUT:-/tmp/prof}; F=$(realpath "$1"); P=$2; tag=${4:-x}; mkdir -p "$O"
cd "$B/programs/$P" && "$F" build --symbols -o "$O/$P.$tag" main.fn || exit 1
CMD=$(python3 -B -c "
import sys,os;os.environ.setdefault('BENCH_BUILD','$O/build');sys.path.insert(0,'$B')
import bench;c,i=bench.invocation('$P','c','quick');print(' '.join(c[1:]));open('$O/$P.in','wb').write(i if isinstance(i,bytes) else open(i,'rb').read() if i else b'')")
valgrind --tool=callgrind --dump-instr=yes --callgrind-out-file="$O/$P.$tag.cg" "$O/$P.$tag" $CMD < "$O/$P.in" >/dev/null 2>&1
callgrind_annotate "$O/$P.$tag.cg" | sed -n "1,${3:-40}p" | cut -c1-140
