//! Which clauses need general patterns. The build script and the compiler share it.
use faun_syntax::ast::{Clause, Pattern, PatternId, Tree};

/// Whether only `Front::cases` compiles a clause. `declared` tells the
/// constructors of a declared type from those of `Bool`, `Result` and `Nat`.
pub(crate) fn needs_cases(
    tree: &Tree,
    source: &str,
    clause: &Clause,
    declared: &dyn Fn(&str) -> bool,
) -> bool {
    // If the guards fail, the next clause can match the same value.
    let continues = clause.results.otherwise.is_none();
    tree[clause.patterns].iter().any(|&p| {
        let fails = matches!(
            tree[p],
            Pattern::List { .. } | Pattern::Number { .. } | Pattern::Constructor { .. }
        );
        continues && fails || general(tree, source, p, declared)
    })
}

/// Whether a pattern can fail in a way that only `Front::cases` compiles.
fn general(tree: &Tree, source: &str, p: PatternId, declared: &dyn Fn(&str) -> bool) -> bool {
    let inner = |p| general(tree, source, p, declared);
    match tree[p] {
        Pattern::Constructor { name, fields, .. } => {
            declared(name.text(source)) || tree[fields].iter().any(|&p| nested(tree, p) || inner(p))
        }
        Pattern::Tuple { members, .. } => tree[members]
            .iter()
            .any(|&p| !matches!(tree[p], Pattern::Bind(_) | Pattern::Wild(_)) || inner(p)),
        Pattern::As { pattern, .. } | Pattern::Paren { pattern, .. } => inner(pattern),
        // Another number can follow one that is not zero.
        Pattern::Number { span, .. } => span.text(source) != "0",
        Pattern::List { elements, rest, .. } => {
            elements.len() > 1
                || rest.is_some_and(inner)
                || tree[elements].iter().any(|&p| match tree[p] {
                    // Built-in tags in a list need these clauses too.
                    Pattern::Constructor { .. } | Pattern::Tuple { .. } => true,
                    Pattern::Number { span, .. } => rest.is_none() || !decimal(span.text(source)),
                    _ => inner(p),
                })
        }
        Pattern::Ending { last, .. } => tree[last]
            .iter()
            .any(|&p| last.len() > 1 || !matches!(tree[p], Pattern::Bind(_) | Pattern::Wild(_))),
        Pattern::Or { .. }
        | Pattern::String { .. }
        | Pattern::Range { .. }
        | Pattern::Equal { .. } => true,
        Pattern::Record { fields, .. } => tree[fields]
            .iter()
            .any(|f| !matches!(tree[f.pattern], Pattern::Bind(_) | Pattern::Wild(_))),
        Pattern::Bind(_) | Pattern::Wild(_) => false,
    }
}

/// Whether the field of a built-in constructor has a pattern that can fail.
fn nested(tree: &Tree, p: PatternId) -> bool {
    matches!(tree[p], Pattern::Number { .. } | Pattern::List { .. })
}

fn decimal(text: &str) -> bool {
    text.len() < 10 && text.bytes().all(|b| b.is_ascii_digit())
}
