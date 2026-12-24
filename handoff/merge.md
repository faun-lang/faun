# Merge of main (fa2855083) into our branch

State: written while the work goes on; "not yet" marks what is not done.

## Branches
- faun `agent/merge-main`: 5ce475574 "Merge main" (our aa25a1067 with main's fa2855083), then
  0a71e4926 "Keep an unread loop unless its body says that it ends".
- benchmarks `agent/merge-main`: bf1712f "Merge main". Its tree is exactly origin/main's: our 921ff97 held only renames, which the
  renames of the names agent replace, so every Faun program is main's version, the 22 that did not conflict too.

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
In a worktree of the branch: `git -c merge.renameLimit=99999 rebase --onto agent/merge-main $(git merge-base aa25a1067 HEAD)`.
git follows crates/ to src/ and std/ to library/ in files that exist. Files a branch adds are placed under src/ too, but each stops the
rebase once (`UA`): look at it, `git add -A`, continue. A stop may leave a file under crates/: `git add -A` alone would commit it, so
check that `crates` and `std` are gone after each step. In new Faun code: `import faun`, and one import to a line of 88 columns.
Tried on copies (conflicts in content, beyond those moves):
- agent/calls-next, data-reader: none.  agent/loops: none (2 new files placed).  agent/memory-reads: none (2 new files placed).
- agent/runtime-heap: library/mixer.fn twice, library/map.fn (layout).
- agent/passes-live2: prune.rs twice (one stop left it under crates/), calls.rs, facts.rs, interchange.rs, lift/periodic.rs, and
  deletes of files main changed (agreed, echoes, steady, unread_params: delete them, after carrying main's change to their successors).
- agent/names: 13 .fn files, resolve.rs and its parts, warnings.rs, expected errors under src/cli/tests/refused.

## Checks
- `cargo check --workspace --all-targets`: passes on 0a71e4926. Build, clippy, tests, counts: not yet.

## Tools (handoff/tools/merge)
- images.py FAUN - VAR @OTHER: builds eval, examples, src/cli/tests/found and the benchmark programs for three targets under each setting
  and names the images that differ. Paths at its top name this session's checkouts.
- contract.sh FAUN: the 19 programs of contract-cases; 7 is an effect that ran, 124 a hang. deep, early_stop, same_arms, unused and
  used_on_one_path may give 7; every other must give 124.
- knob.py: patches a throwaway checkout so that KNOB_OLD, KNOB_ALL and KNOB_NONE give main's flag, a proof that finds that everything
  ends, and no proof. Not for committing.
- fbm.py: fb.py reading the merged benchmarks; a compiler whose path has "ours" in it gets the programs with `import std`.
