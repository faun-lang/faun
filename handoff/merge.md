# Merge of main (fa2855083) into our branch

Everything is committed: nothing is pushed.

## Branches
- faun `agent/merge-main`, 863166b5c, four commits by first parent on our aa25a1067:
  5ce475574 "Merge main"; 0a71e4926 "Keep an unread loop unless its body says that it ends"; e2a63e437 "Merge the last work before the
  move" (agent/batch, 5644d0955); 863166b5c "Follow the renames and the narrower proof in the tests".
- benchmarks `agent/merge-main`, d3a1c45: bf1712f "Merge main", whose tree is exactly origin/main's (our 921ff97 held only renames, so
  every Faun program was main's version), then d3a1c45 "Name anew what is not a step of the name before it", the renames by carry.py.

## Checked on 863166b5c (the binary was built from e2a63e437; the commit after it touches only tests)
- `cargo check --locked --workspace --all-targets` passes without a warning; one release build works.
- The 18 contract programs do as they must. Main's own compiler lets one effect through (halt_line gives 7); the merge does not.
- All 81 benchmark programs build and print their expected output at the check size, on x86-64.
- `faun check` says of every program in src/cli/tests/{refused,warned,refused_syntax} exactly what its .err file holds.
- `faun test`: the library's 1407 expectations, every file of examples/syntax and the entry of each examples/libraries pass, on x86-64.
  eval/probes and eval/workloads check without errors.

## Not checked: run these first, in this order
1. `cargo clippy --locked --workspace --all-targets -- -D warnings`, then `cargo nextest run --locked --no-fail-fast --workspace`. No Rust
   test has been run on the merge, on any target. Expect recorded image sizes, ladder figures (mos6502) and barb_recognition's table to
   differ, since both sides changed code: accept one only when you can say why. Known before the merge: faun-mos6502
   passes_standard_library_expectations. New tests of mine never run: `left_unread` in src/machine/src/ir/test_support.rs and the tests
   that use it in rotate_tests, unroll_tests and byte_lanes/tests, and main's drops_unread_calls_and_loops_that_end under the turned flag.
2. Instructions of the 81 programs: the merge against main (fa2855083) and against agent/batch, with fbm.py. Nothing was counted. Name
   every program that lost; tests do not show that a list is claimed again each round.
3. What main's narrower proof costs. It finds only a count down at every call; ours also found a count up to a bound, a halved number,
   nested counts and a walk over a list set in place. Those four, unread, now stay (unending_loops.rs says so). Build a throwaway
   checkout with knob.py and run `images.py FAUN - KNOB_ALL KNOB_NONE KNOB_OLD`: a program that differs under KNOB_ALL is one that a better
   proof could help. If one matters, teach main's proof that case, from the counters the range solver has; do not bring ends.rs back.
   KNOB_OLD must change no image, or 0a71e4926 keeps a loop the compiler itself made: say `Ends` where it is made. KNOB_NONE checks the
   sentence "one of the 411 images built from `eval/` would differ" in docs/language/computation.md, which is main's figure, not ours.
4. Main's Faun formatter over library/{map,mixer,int,sorted_map}.fn, library/targets/shared/lines.fn, examples/syntax/recursion.fn and all
   programs whose names were carried over: laid out by hand, lines may be longer or shorter than it would write them.

## What main moved
crates/ is src/, std/ is library/, FAUN_STD is FAUN_LIBRARY, `import std` is `import faun`, the diagnostics are a crate, and a formatter
ran over the .fn files (88 columns).

## How the conflicts were settled
- Loops that never end: main's mechanism stays (it is the smaller): a loop's body says whether the loop may hang, and Barb takes a
  definition to return where the range solver finds that it counts down at every call (`Facts::returns`). Our ends.rs (389 lines),
  `Op::MayNotEnd`, `Effects::Unending`, `mark_unending`, `go_round` and `Facts::{ends, recursion_ends}` are gone.
  Carried over from ours: a `!` definition that reaches a recursion is not pure; `emit machine` prints `# may hang`.
- The flag is turned round in 0a71e4926: `Region.termination` is `Unsaid`, `Ends` or `MayHang`, and only a loop that says `Ends` is left
  out where nothing reads it. A pass that forgets to say keeps the loop, which costs time and not meaning. Three states, because arms
  say nothing: a body written into another loop takes the less sure of the two.
- library/int.fn, mixer.fn, sorted_map.fn, targets/shared/lines.fn: our algorithms in main's layout, laid out by hand. The formatter was
  not run on them: run it.
- Frontend: our library snapshot for each target, with main's packages threaded through. survey.rs (new on main) loads through it.
- docs/language/computation.md: our rules on what the compiler may leave out, with main's sentence on what the proof saves. Main said
  "The compiler may skip any other pure work, even work that would never have returned", which leaves out that a `!` call, or one of
  type `[]`, is never skipped; that sentence is gone.

## Moving a pending branch over the rename
In a worktree of the branch: `git -c merge.renameLimit=99999 rebase --onto agent/merge-main $(git merge-base agent/batch HEAD)`.
git follows crates/ to src/ and std/ to library/ in files that exist. Files a branch adds are placed under src/ too, but each stops the
rebase once (`UA`): look at it, `git add -A`, continue. A stop may leave a file under crates/: `git add -A` alone would commit it, so
check that `crates` and `std` are gone after each step. In new Faun code: `import faun`, and one import to a line of 88 columns.
Tried on throwaway copies, onto 0a71e4926, so before agent/batch was merged; much of these branches is in the batch now, so expect less
of what is listed and perhaps something new (conflicts in content, beyond those moves):
- agent/calls-next, data-reader: none.  agent/loops: none (2 new files placed).  agent/memory-reads: none (2 new files placed).
- agent/runtime-heap: library/mixer.fn twice, library/map.fn (layout).
- agent/passes-live2: prune.rs twice (one stop left it under crates/), calls.rs, facts.rs, interchange.rs, lift/periodic.rs, and
  deletes of files main changed (agreed, echoes, steady, unread_params: delete them, after carrying main's change to their successors).
- agent/names: 13 .fn files, resolve.rs and its parts, warnings.rs, expected errors under src/cli/tests/refused.

## The rebinding rule in main's code
- Main moved errors and warnings to src/diagnostics. The rule's error is `NameError::AlreadyBound` there. It replaces main's RepeatedName,
  RepeatedInAlternative and BoundAgainInCondition; the warnings for a name bound again in a branch, a block or a lambda are gone, since
  those are errors now. Main's help that named the list a lambda walks is gone: it suggested `|total, x|`, which the rule refuses.
- viol.py finds no refusal left in library, eval, examples or the benchmarks. Faun in Rust strings was read through with embedded.py: only
  src/frontend/src/survey.rs needed a change. The compiler has not seen those strings, so a test may still name one.
- A test on our side that set FAUN_STD (host_surface.rs) would have run against the built-in library after the rename; fixed. When you
  move a branch, grep it for FAUN_STD, `import std` and `crates/`.

## Tools (handoff/tools/merge)
- images.py FAUN - VAR @OTHER: builds eval, examples, src/cli/tests/found and the benchmark programs for three targets under each setting
  and names the images that differ. Paths at its top name this session's checkouts.
- contract.sh FAUN: the 18 programs of contract-cases; 7 is an effect that ran, 124 a hang. deep, early_stop, same_arms, unused and
  used_on_one_path may give 7; every other must give 124.
- errs.sh FAUN TREE: the refused and warned programs against their .err files, without building a test. unread.sh FAUN: whether an unread
  loop is kept; more than the first line's number means yes. chk.py: every benchmark's output at its check size.
- knob.py: patches a throwaway checkout so that KNOB_OLD, KNOB_ALL and KNOB_NONE give main's flag, a proof that finds that everything
  ends, and no proof. Not for committing.
- fbm.py: fb.py reading the merged benchmarks; a compiler whose path has "ours" in it gets the programs with `import std`.
