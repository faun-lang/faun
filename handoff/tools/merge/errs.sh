# errs.sh FAUN TREE [write]: what `faun check` says of each refused and warned program, against its .err file
F=$1; cd $2/src/cli/tests; grep -n 'join("\|"refused\|"warned' refused.rs | head -8 >/dev/null
for d in refused warned refused_syntax; do for e in $d/*.fn $d/*/main.fn; do [ -e $e ] || continue
  n=${e#$d/}; g=$d/${n%%/*}; g=${g%.fn}.err
  got=$(cd $d && env -u CLICOLOR_FORCE $F check --target x86_64-linux $n 2>&1 >/dev/null; echo "x$?"); code=${got##*x}; got=${got%x*}
  want=0; [ $d = warned ] || want=1; [ $((code!=0)) = $want ] || echo "WRONG VERDICT $e $code"
  [ "$got" = "$(cat $g 2>/dev/null; echo)" ] || [ "$got" = "$(cat $g 2>/dev/null)" ] || { [ "$(printf %s "$got")" = "$(cat $g)" ] || { echo "DIFFERS $g"; [ "$3" = write ] && printf %s "$got" > $g; }; }
done; done
