# Pruning comments

The repository's style guide (`docs/development/STYLE.md`, section "Comments") says the
default is no comment, and that a comment never says what the code does
or how. This guide is for going through a file and applying that. Only
comments change. `check.py` proves it.

## Decide for each comment

Read the code the comment sits on, then ask one question: **does this
comment give a reason, an unenforced rule, or a reference?**

- **A reason**: why the code is this way, what the alternative would
  cost, the case that forced it, a measurement.
- **A rule the types do not enforce**: an ordering, a range, what must
  already be true, when a value may be absent.
- **A reference**: a paper, an algorithm's name, an ABI rule, another
  compiler that does the same.

If the answer is no, delete the comment. If you are not sure, delete it.
The history keeps the old text.

If the answer is yes, keep only that part. Cut everything in the comment
that says what the code does, how it does it, what a parameter is, or
what is returned. Then cut the rest to three lines or fewer.

## By kind

- **Private functions, methods, fields, types, constants and locals**
  (anything not `pub`): no comment unless it passes the question above.
  Most do not. "Returns …", "Records …", "The X of each Y" above a
  private item are restatements: delete them.
- **Public items**: one line, only where the name and type leave
  something unsaid. Keep the `# Errors` and `# Panics` sections the
  linter requires on public functions, one line each. If deleting a
  public function's summary would leave only those sections, keep a
  one-line summary.
- **Module header (`//!`)**: at most ten lines. What the module is for,
  where to enter it, and the design reasons a reader needs first. Cut
  walkthroughs of the algorithm and descriptions of the types.
- **Inline comments**: keep one that explains a surprising line. Delete
  one that labels or narrates the next lines.
- **Tests**: delete the doc comment unless it gives a reason an expected
  value is what it is. The test's name says what it checks.

## Writing what stays

- Full sentences with a subject and a verb. One fact to a sentence.
- Standard words: returns, passes, evaluates, consumes, destructures,
  contains, needs, path. The table is in `docs/development/STYLE.md` under "Names".
- Do not change a fact, a quantifier or a condition in what you keep, and
  do not add a fact you learned from the code.
- Names from the code go in backticks, spelled as in the code.
- Wrap at 80 columns. The first paragraph of a doc comment is one
  sentence.

## Checking

Run `python3 tools/restyle/check.py ORIGINAL EDITED`. It must print
`code: unchanged`. It also lists names in backticks that the original
never mentions, comment lines still using an old word, and lines over 80
columns. Fix each.

## Report

Give three counts: comment lines before, comment lines after, and
comments kept. Then list at most five deletions a reviewer might most
want back, one line each.
