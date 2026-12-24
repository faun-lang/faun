S=/tmp/claude-0/s/021592350813/scratchpad; d=$(mktemp -d -p $S/merge)
for f in $S/contract-cases/*.fn; do n=$(basename $f .fn); $1 build $f -o $d/$n >$d/err 2>&1 || { echo "$n BUILD FAILED"; head -5 $d/err; continue; }; timeout 2 $d/$n >/dev/null 2>&1 </dev/null; echo "$n $?"; done; rm -r $d
