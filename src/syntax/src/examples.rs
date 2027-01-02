//! Finds which `expect`s are examples of a definition.
//!
//! An `expect` directly below a definition, without a blank line between them,
//! is an example of that definition. So is an `expect` directly below another
//! of its examples. A comment or the end of a method block can come between
//! them.
//!
//! This only names an expectation. `faun test` says which definition a failing
//! example belongs to, and `faun docs` shows examples on their definition's
//! page. The parser doesn't record blank lines, so this module looks for them
//! in the source.

use crate::ast::{Item, MethodItem, Name, Span, Tree};
use crate::lex::{self, Kind};

/// An `expect` that is an example of the definition `name`. For a method,
/// `owner` is the type that contains it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Example {
    /// The `expect`'s clause.
    pub expect: Span,
    pub owner: Option<Name>,
    pub name: Name,
}

impl Example {
    /// The name a caller writes, such as `trim` or `Str.trim`.
    #[must_use]
    pub fn text(self, source: &str) -> String {
        let name = self.name.text(source);
        self.owner.map_or_else(
            || name.to_owned(),
            |owner| format!("{}.{name}", owner.text(source)),
        )
    }
}

/// The examples in a module, including those in method blocks.
#[must_use]
pub fn examples(items: &[Item], tree: &Tree, source: &str) -> Vec<Example> {
    let mut found = Vec::new();
    let top = items.iter().map(|item| match item {
        Item::Clause(clause) => Written::Definition(clause.name, clause.span),
        Item::Data(data) => {
            let methods = tree[data.methods].iter().map(|method| match method {
                MethodItem::Clause(clause) => Written::Definition(clause.name, clause.span),
                MethodItem::Expect(clause) => Written::Expect(clause.span),
                MethodItem::Signature(_) | MethodItem::Error(_) => Written::Other,
            });
            examples_in(methods, Some(data.name), source, &mut found);
            Written::Definition(data.name, data.span)
        }
        Item::Expect(clause) => Written::Expect(clause.span),
        _ => Written::Other,
    });
    // Collect first, because the iterator adds the examples of methods to
    // `found`.
    let top: Vec<_> = top.collect();
    examples_in(top.into_iter(), None, source, &mut found);
    found
}

enum Written {
    Definition(Name, Span),
    Expect(Span),
    Other,
}

fn examples_in(
    written: impl Iterator<Item = Written>,
    owner: Option<Name>,
    source: &str,
    found: &mut Vec<Example>,
) {
    // The definition that an `expect` directly below would be an example of,
    // and the end of the item above that `expect`.
    let mut above: Option<(Name, u32)> = None;
    for item in written {
        above = match item {
            Written::Definition(name, span) => Some((name, span.end)),
            Written::Expect(expect) => above
                .filter(|&(_, end)| adjacent(source, end, expect.start))
                .map(|(name, _)| {
                    found.push(Example {
                        expect,
                        owner,
                        name,
                    });
                    (name, expect.end)
                }),
            Written::Other => None,
        };
    }
}

/// Returns whether there is no blank line between `end` and `start`.
fn adjacent(source: &str, end: u32, start: u32) -> bool {
    let between = Span {
        start: end,
        end: start,
    }
    .text(source);
    let lines: Vec<&str> = between.split('\n').collect();
    // The first piece is the end of the line above. The last is the start of
    // the line with the `expect`.
    lines
        .get(1..lines.len() - 1)
        .is_some_and(|inner| inner.iter().all(|line| !line.trim().is_empty()))
}

/// Returns the code of the `expect` at `span`. If the span stops before the `)` that closes a
/// block, the code continues up to that `)`.
///
/// # Panics
/// If `usize` is smaller than 32 bits.
#[must_use]
pub fn whole_expectation(source: &str, span: Span) -> &str {
    let written = span.text(source);
    let mut open = 0_usize;
    for token in lex::lex(written).unwrap_or_default() {
        match token.kind {
            Kind::LParen | Kind::CallParen => open += 1,
            Kind::RParen => open = open.saturating_sub(1),
            _ => {}
        }
    }
    if open == 0 {
        return written;
    }
    let start = usize::try_from(span.start).expect("u32 fits usize");
    let mut in_comment = false;
    for (at, character) in source[start + written.len()..].char_indices() {
        match character {
            '#' => in_comment = true,
            '\n' => in_comment = false,
            ')' if !in_comment => {
                open -= 1;
                if open == 0 {
                    return &source[start..=start + written.len() + at];
                }
            }
            _ => {}
        }
    }
    written
}

#[cfg(test)]
mod tests {
    use super::examples;

    /// The name of the definition that each example belongs to, as a caller
    /// writes it.
    fn named(source: &str) -> Vec<String> {
        let module = crate::parse(source).unwrap_or_else(|error| panic!("{error:?}"));
        let examples = examples(&module.items, &module.tree, source);
        examples
            .iter()
            .map(|example| example.text(source))
            .collect()
    }

    #[test]
    fn names_what_stands_directly_below_a_definition() {
        let source = "double(n) -> n * 2\nexpect double(2) == 4\n# A comment joins.\nexpect double(0) == 0\n\nexpect double(3) == 6\n";
        assert_eq!(named(source), ["double", "double"]);
        let source = "Box : [Box(Nat)].(\n  get(Box(n)) -> n\n  expect Box(3).get() == 3\n\n  expect Box(4).get() == 4\n)\nexpect Box(1).get() == 1\n";
        assert_eq!(named(source), ["Box.get", "Box"]);
    }

    /// An `expect` below a signature, an import or nothing is a test, since
    /// only a definition has examples.
    #[test]
    fn declines_what_no_definition_is_directly_above() {
        assert!(named("double : Nat -> Nat\nexpect 1 == 1\n").is_empty());
        assert!(named("expect 1 == 1\n").is_empty());
        assert!(named("import a\nexpect 1 == 1\n").is_empty());
    }
}
