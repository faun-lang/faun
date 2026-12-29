//! A simple parameter only binds names. Other patterns use the clause matcher.
use faun_syntax::ast::{Clause, Pattern, Tree};

pub(crate) fn needs_cases(tree: &Tree, clause: &Clause) -> bool {
    let binding = |p| matches!(tree[p], Pattern::Bind(_) | Pattern::Wild(_));
    tree[clause.patterns].iter().any(|&p| match tree[p] {
        Pattern::Tuple { members, .. } => tree[members].iter().any(|&p| !binding(p)),
        Pattern::Record { fields, .. } => tree[fields].iter().any(|f| !binding(f.pattern)),
        _ => !binding(p),
    })
}
