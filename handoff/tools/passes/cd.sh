# cd.sh PROGRAM [STAGE]: claims of both compilers, names of values dropped
S=/tmp/claude-0/s/021592350813/scratchpad; cd /home/user/benchmarks/programs/$1; st="${2:-claims}"
n() { sed 's/v[0-9]\+/v/g; s/\br[0-9]\+/r/g; /may_not_end/d'; }
$S/m/faun-hang5 emit $st main.fn > $S/pp/d.old; $S/pp/live2.faun emit $st main.fn > $S/pp/d.new
n < $S/pp/d.old > $S/pp/dn.old; n < $S/pp/d.new > $S/pp/dn.new; diff $S/pp/dn.old $S/pp/dn.new
