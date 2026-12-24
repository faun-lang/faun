#!/bin/bash
# dump_ladder.sh TESTS_RS OUT: in a clean checkout, write the code bytes that `ladder_code_size_ratchets` measures, one file a
# program in the test's order, to the empty folder OUT. TESTS_RS is crates/targets/x86-64/src/linux/tests.rs. The first is the
# program every other is measured against. Run it once with the change and once without, then compare_code.py.
set -e; f=$1; mkdir -p "$2"; o=$(cd "$2" && pwd); git diff --quiet -- "$f"; trap 'git checkout -q -- "$f"' EXIT
sed -i 's|^        crate::encode(&allocated, 0).bytes$|        let bytes = crate::encode(\&allocated, 0).bytes; let d = std::env::var("LAD").unwrap(); let n = std::fs::read_dir(\&d).unwrap().count(); std::fs::write(format!("{d}/{n:02}"), \&bytes).unwrap(); bytes|' "$f"
if git diff --quiet -- "$f"; then echo "the line to patch has changed: see the test"; exit 1; fi
LAD=$o cargo nextest run --locked -p faun-x86-64 ladder_code_size || true
ls -l "$o"
