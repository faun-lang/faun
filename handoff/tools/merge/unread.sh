F=$1; d=$(mktemp -d -p /tmp/claude-0/s/021592350813/scratchpad/merge); cd $d
k(){ printf '%b\n\nmain!(host) -> if walk(host.args!().size()) %% 3 < 3 then host.exit!(0) else host.exit!(1)\n' "$2" > $1.fn; echo "$1 $($F emit --target x86_64-linux machine $1.fn 2>err | awk 'BEGIN{RS="\n\n# "} /start main!\n/' | tr -s ' \n' '\n\n' | grep -cx 'loop\|call') $(head -c200 err)"; }
k none 'walk : Nat -> Nat\nwalk(n) -> n'
k counted-down 'walk : Nat -> Nat\nwalk(n) -> down(n, 0)\n\ndown : (Nat, Nat) -> Nat\ndown(0, sum) -> sum\ndown(n, sum) -> down(n - 1, sum * n + 1)'
k counted-up 'walk : Nat -> Nat\nwalk(n) -> up(0, n, 0)\n\nup : (Nat, Nat, Nat) -> Nat\nup(at, end, sum) -> if at < end then up(at + 1, end, sum * at + 1) else sum'
k halved 'walk : Nat -> Nat\nwalk(n) -> halved(n, 1)\n\nhalved : (Nat, Nat) -> Nat\nhalved(0, sum) -> sum\nhalved(n, sum) -> halved(n / 2, sum * n + 1)'
k rows-of-columns 'walk : Nat -> Nat\nwalk(n) -> grid(n, n, 0)\n\ngrid : (Nat, Nat, Nat) -> Nat\ngrid(0, _, sum) -> sum\ngrid(row, 0, sum) -> grid(row - 1, row, sum)\ngrid(row, column, sum) -> grid(row, column - 1, sum * column + row)'
k through-a-list 'walk : Nat -> Nat\nwalk(n) -> through(List.repeat(3, n), 0)\n\nthrough : (List(Nat), Nat) -> Nat\nthrough(xs, at) -> xs.get(at) is (\n  Ok(x) then through(xs.set(at, x * x + at), at + 1)\n  Error(_) then xs.sum()\n)'
k unbounded 'walk : Nat -> Nat\nwalk(0) -> 1\nwalk(n) -> walk(n + 2)'
k one-path-stays 'walk : Nat -> Nat\nwalk(n) -> down(n, n)\n\ndown : (Nat, Nat) -> Nat\ndown(0, m) -> m\ndown(n, m) -> if m % 3 == 1 then down(n, m) else down(n - 1, m + 1)'
k undone 'walk : Nat -> Nat\nwalk(n) -> trade(n, n)\n\ntrade : (Nat, Nat) -> Nat\ntrade(0, m) -> m\ntrade(n, 0) -> trade(n - 1, n)\ntrade(n, m) -> trade(n + 1, m - 1)'
k bound-moves 'walk : Nat -> Nat\nwalk(n) -> up(0, n)\n\nup : (Nat, Nat) -> Nat\nup(at, end) -> if at < end then up(at + 1, end + 1) else at'
rm -r $d
