# names: when a name may be bound again, and arithmetic between numerals

Two rules that the user decided. "Checked" below means that I ran it; "believed" means that I did not.

## 1. Binding again: `x = f(x)` gives a name its next value, in its own block. Anything else needs a new name.

State: faun `agent/names`, 09cd04d76, three commits on aa25a1067: two of renames, then the rule. It is the base of `agent/batch`, which the
coordinator lands as a whole. Checked: clippy on the workspace; the blessed messages, read; every example, workload and benchmark (04af2ff)
checks, but for 23 files that fail for other causes (other targets, or not a program's root); 300 of the fuzzer's programs. Tests of the
whole workspace: TESTS-STATE Not done: comparing images or counts with the compiler before; the batch's counts stand for it.

- **What it refuses:** a name in scope bound again by a pattern (`is`, an arm), by a lambda's parameter, by `=` in an inner block or a
  lambda's body, or by `=` whose right side does not read the earlier value. Whether a line is allowed can be told from the line and its
  block. The user turned down a version that looks at later reads, and a full ban.
- **Where:** `refused_again` in `crates/frontend/src/resolve/bindings.rs` decides, `already_bound` in `resolve/errors.rs` words it. Blocks
  are numbered as they open; a body's parameters and tested names belong to the body's block. Resolver: +225 -253 lines.
- **Docs:** "Binding again" and three Why entries in `docs/language/patterns.md`.
- **What got worse:** an arm or a branch that steps an outer value on and returns it needs another name (`next`). 14 real places in the 81
  benchmarks and std, found by a script of mine, not by the compiler.
- **Warnings:** `x = x`, and a step nothing reads, still warn. The warning for a binding lost after a branch is gone: it is an error now.

### On the merge of main
- faun: conflicts in 13 .fn files, resolve.rs and its parts, warnings.rs and the expected errors (the merge agent's count, merge.md). For
  errors, take the code and bless again: `FAUN_BLESS=1 cargo nextest run --locked -p faun --test refused`, then read the diff.
- Programs embedded in Rust tests, and `.fn` files that main added, may break the rule: the compiler says where.
- benchmarks: branch `agent/names`, 04af2ff, on 921ff97. Do not merge it: apply it to main's programs with carry.py (below). Checked on
  origin/main bfd0de9: 46 of the 47 programs are carried over and stay the same program but for local names, by comparing syntax trees.
  They were not built, and no images were compared there. By hand, in `programs/baskets/main.fn`:
  `add(totals, basket) -> basket.fold(` and `{products: totals.products + basket.size(), *totals},`

## 2. Arithmetic between numerals is exact in its type, or an error

Branch `agent/exact`, 1c6b8321c, one WIP commit on top of the rule above. +452 -52 lines in the frontend.
**Not tested.** Checked: `cargo check --tests -p faun-frontend`. Never built, never run on a program; the messages have not been seen.

- **The rule:** `+`, `-`, `*` where both sides are numerals, such arithmetic, or a definition without parameters that is one, through any
  number of names. Every step must fit: `1 - 3 + 4` is an error at a `Nat` and 2 at an `Int`. A value the program computes is as before
  (`seed * 31` wraps, `n - 1` stops at zero), and so is a named operation (`U16.wrap(…)`, `3.sub(5)`).
- **How:** elaboration (`check/elaborate.rs`) records each operator whose two sides have the form of a plain number.
  `specialize/exact.rs` evaluates it once the type is known, and asks the type's own `from_nat` whether each step fits, as numerals do.
  `check/pending.rs` remembers the use that decided a constant's type, for the second label of the error.
- **Next steps:**
  1. Build. Check std, examples, eval and the benchmarks. By a search of the text I believe that only `expect 3 - 5 == 0` in std's
     nat.fn relied on it; the branch rewrites it.
  2. Bless `--test refused` and read the nine new `.err` files; the names are in the commit. The case across packages is
     `a_use_in_another_package_decides_what_a_constant_must_fit`: its error must mark the use in the other package. This is the part I
     trust least (`find_deciding_uses`: the last use made while the type was unknown).
  3. Run the whole workspace's tests. Embedded programs in Rust tests may have numerals that no longer fit. The fuzzer now writes a
     natural's subtraction between numerals as `3.sub(5)` (`crates/fuzz/src/program.rs`), which is unverified.
  4. Image comparison: every accepted program must give the same image, since the rule only refuses.
- **Open points:**
  - A local name is not followed: `(n = 3, n - 5)` is 0, silently. The rule as decided speaks of definitions only; ask the user.
  - A definition that is generic and never used is not checked, and is checked at each type it is used at.
  - A long chain of numerals is evaluated once for each operator: quadratic, believed harmless.
- **Not decided: `/ 0` and `<<` that loses bits.** Division or remainder by a numeral zero is in std's `expect`s that document it, in
  `examples/arithmetic.fn`, and nowhere in the benchmarks. I found no `<<` between numerals that loses bits (a text search). My view: `<<`
  should follow the rule, being a multiplication, and nothing would break; leave `/ 0` as it is, since its result is defined and documented.

## 3. The warts note (branch agent/warts, a2a64cb71, `docs/language/warts.md`)

Rule 1 (once it is in):
- **"A name in a pattern never compares": delete.** `is Ok(target)` is an error now, with `==target` in the help. What it lists as
  "considered" (refusing every name in scope) is told in patterns.md.
- Every ```ruby block in the note is run by the docs test: `cargo test -p faun --test docs` finds others that the rules refuse. I have
  not run it on the note.

Rule 2 (only when it is in):
- **"A use elsewhere can change a constant's value": delete, or move to the errors at the end** as "A use elsewhere can break a constant":
  the use still decides the one type of an unsigned constant, but `64 * 1024` at a `U16` is then an error at the constant, with the use
  marked. A new use in one package can stop another from compiling. Live with it: a signature on every exported constant. Until rule 2 is
  in, the entry is true as it stands.
- **"`Nat` subtraction finds the wrong element":** the programs stay true, since `i - 1` and `after - before` are computed. In the prose,
  "`0 - 1` is `0`" must become "where `i` is 0, `i - 1` is 0", because `0 - 1` written out is an error.
- **"A missing comma can be a subtraction":** still true for `20 -5`. `[5` and `-20]` on two lines would be refused at a `Nat`.
- **Add, if rule 2 stays as it is:** a local name hides a numeral from the rule, and `1 << 8` at a `U8` is still 0 in silence.
- The opening line, "The last three are errors when compiled", needs its count checked again.

## 4. Scripts (`tools/names/`)

They need Python 3, `tree-sitter` (in faun's development shell; or set `TREE_SITTER` to the command) and a C compiler. `FAUN_GRAMMAR`
names the grammar's folder; the default is `/home/user/faun/editors/tree-sitter-faun`. Use the merged one for merged programs.

- `carry.py OLD NEW THEIRS FILE... [--write]`: give the locals in THEIRS the names that NEW gave those of OLD, though THEIRS is laid out
  otherwise. It checks that each program is the same afterwards, and prints what needs a hand. For the benchmarks:

      git archive 3edf9ee programs | tar xf - -C old      # before any rename (mkdir old new first; in the benchmarks repository)
      git archive 04af2ff programs | tar xf - -C new      # the final names
      python3 carry.py old new MERGED_BENCHMARKS $(git diff --name-only 3edf9ee 04af2ff | grep '\.fn$') --write

  It takes a few minutes. `REWRITTEN … baskets` is the one to do by hand; `UNMATCHED crc32 … n` is a name that main added. THEIRS must
  still have main's names. For faun's own .fn files the trees would be aa25a1067 and 59cf7d259; I have not tried that.
- `viol.py ROOT`: what the rule still refuses in any `.fn` under ROOT, without a compiler. `inner.py` holds the rule it applies.
- `embedded.py ROOT`, run in an empty folder with `PYTHONPATH` naming this one: takes the Faun code out of Rust strings and Markdown into
  `chunks/`; then `viol.py chunks`. Fragments that do not parse are only partly seen. On `agent/batch` at 54ff4e6f6 what it finds is
  not programs (rendered output, a grammar test), so nothing there should break the rule.
- `names.py same A B`: whether two files are one program but for the names of locals; `names.py batch FILE` renames bindings by line.
- `same_two.py FAUN_A,FAUN_B ROOT_A ROOT_B FILES`: build ROOT_A's files with one compiler and ROOT_B's with the other for x86-64, wasm
  and the 6502, and compare the images.
