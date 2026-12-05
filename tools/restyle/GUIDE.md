# Pruning comments

The repository's style guide (`STYLE.md`) says the default is no comment:
names and types should say what the code does, and a comment is kept only
for what the code cannot say. This guide is for going through a file and
applying that. Only comments change. `check.py` proves it.

## Decide for each comment

Read the code the comment sits on. Then pick one:

**Delete it** when it

- restates the code or the name: `/// The number of values.` above
  `value_count: usize`;
- restates the signature: "Returns the blocks that a block reaches" above
  `fn successors(&self, block: BlockId) -> &[BlockId]`;
- describes, step by step, what the code below visibly does;
- tells history: "previously", "now", "no longer".

**Keep it, shortened and in plain English,** when it says

- **why**: the reason for a choice, what the alternative would cost, the
  case that forced it, a measurement;
- **a rule the types do not enforce**: an ordering, a range, what must
  already be true, which values may be absent and when;
- **a reference**: a paper, an algorithm's name, an ABI rule, another
  compiler that does the same;
- **what a name cannot carry**: a unit, an index base, which of two
  plausible meanings applies.

A comment that mixes both loses the restating part and keeps the rest.

If you cannot tell whether a comment carries a why, keep it. Deleting a
reason is worse than keeping a redundant line.

## Kinds of comment

- **Module header (`//!`).** Start with two to five lines: what the
  module is for and where to enter it. After that, keep design reasons,
  trade-offs and references, as briefly as they can be said. Cut
  walkthroughs of what the code does.
- **Public items.** One line where the name and type leave something
  unsaid. The linter requires `# Errors` on a public function that returns
  `Result` and `# Panics` on one that can panic. Keep those sections, one
  line each.
- **Private functions, fields and types.** Usually nothing. Keep the why
  and the rule.
- **Inline comments.** Keep the ones that explain a surprising line.
  Delete the ones that label the next block.
- **Tests.** A test's name says what it checks. Keep a comment that
  explains a scenario the name cannot, or why an expected value is what
  it is.

## Writing what stays

- Full sentences with a subject and a verb. One fact to a sentence.
- Standard words: returns, passes, evaluates, consumes, destructures,
  contains, needs, path. The table is in `STYLE.md` under "Names".
- State exactly the facts the old comment stated. Do not change a
  quantifier or a condition ("every", "only", "unless"), and do not add a
  fact you learned from the code.
- Names from the code go in backticks, spelled as in the code.
- Wrap at 80 columns. The first paragraph of a doc comment is one
  sentence, with an empty comment line after it if more follows.

## Checking

Run `python3 tools/restyle/check.py ORIGINAL EDITED`. It must print
`code: unchanged`. It also lists names in backticks that the original
never mentions, comment lines still using an old word, and lines over 80
columns. Fix each, or be able to say why it stays.

## Report

Give three counts: comments deleted, comments kept and rewritten, comments
left as they were. Then list every deletion you were unsure of, with the
text you removed, so a reviewer can restore it.
