//! Which `expect`s are examples.
//!
//! An `expect` directly beneath a definition, or beneath another of its
//! examples, with no blank line between, is an example of that definition.
//! A comment between them does not separate them, and neither does the end
//! of a method block.
//!
//! The rule names an expectation and changes nothing else: `faun test`
//! says which definition a failing example shows, and `faun docs` shows
//! examples on their definition's page. The parser reads no blank line.

use crate::ast::{Item, MethodItem, Module, Name, Span};

/// For a method, `owner` names the type that contains it.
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

/// The examples among `module`'s `expect`s, its method blocks' included.
#[must_use]
pub fn examples(module: &Module, source: &str) -> Vec<Example> {
    let mut found = Vec::new();
    let top = module.items.iter().map(|item| match item {
        Item::Clause(clause) => Written::Definition(clause.name, clause.span),
        Item::Data(data) => {
            let methods = module.tree[data.methods].iter().map(|method| match method {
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
    // Collected first: reading a type finds its methods' examples.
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
    // The definition an `expect` directly below would be an example of, and
    // where the line above that `expect` would end.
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

/// Whether no blank line lies between `end` and `start`.
fn adjacent(source: &str, end: u32, start: u32) -> bool {
    let between = Span {
        start: end,
        end: start,
    }
    .text(source);
    let lines: Vec<&str> = between.split('\n').collect();
    // The first piece ends the line above, and the last starts the line of
    // the `expect`.
    lines
        .get(1..lines.len() - 1)
        .is_some_and(|inner| inner.iter().all(|line| !line.trim().is_empty()))
}

#[cfg(test)]
mod tests {
    use super::examples;

    /// Each `expect` that is an example, by the name a caller writes.
    fn named(source: &str) -> Vec<String> {
        let module = crate::parse(source).unwrap_or_else(|error| panic!("{error}"));
        let examples = examples(&module, source);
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

    /// Only a definition has examples: an `expect` below a signature, an
    /// import or nothing is a test.
    #[test]
    fn declines_what_no_definition_is_directly_above() {
        assert!(named("double : Nat -> Nat\nexpect 1 == 1\n").is_empty());
        assert!(named("expect 1 == 1\n").is_empty());
        assert!(named("import a\nexpect 1 == 1\n").is_empty());
    }
}
