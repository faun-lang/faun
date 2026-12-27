//! Only a complete definition can stand for a library operation.
use crate::{facts::Op, recognize, standard};
use faun_syntax::ast::{Clause, Item, SignatureDecl, Tree};

pub(super) fn operation(
    text: &str,
    tree: &Tree,
    sig: Option<SignatureDecl>,
    first: Clause,
    rest: &[Item],
) -> Option<Op> {
    let [Item::Clause(second), after @ ..] = rest else {
        return None;
    };
    if matches!(after.first(), Some(Item::Clause(third)) if third.name.text(text)==first.name.text(text))
    {
        return None;
    }
    let op = recognize::sequence(text, tree, &[first, *second])?;
    if let Some(sig) = sig {
        let method = match op {
            Op::Size => "size",
            Op::IsEmpty => "is_empty",
            Op::Map => "map",
            Op::MapWithState => "map_with_state",
            Op::Any => "any",
            Op::Map2 => "map2",
            Op::KeepIf => "keep_if",
            Op::Fold => "fold",
            Op::RunningFold => "running_fold",
            _ => return None,
        };
        let entry = standard::lookup("List", method)?;
        let signature = sig.span.text(text).split_once(':')?.1;
        let expected = entry.signature().split_once(':')?.1;
        if !signature.split_whitespace().eq(expected.split_whitespace()) {
            return None;
        }
    }
    Some(op)
}

#[test]
fn require_the_complete_traversal_and_matching_signature() {
    let operation = |text: &str| {
        let (module, tokens) = faun_syntax::parse_with_tokens(text).unwrap();
        let file = super::Index::parsed(text, tokens, 0, &module).unwrap();
        file.defs[0].op
    };
    let body = "len([]) -> 0\nlen([_, *xs]) -> 1 + len(xs)";
    assert_eq!(operation(body), Some(Op::Size));
    assert_eq!(
        operation(&format!("len : List(a) -> Nat\n{body}")),
        Some(Op::Size)
    );
    assert_eq!(operation(&format!("len : List(a) -> Bool\n{body}")), None);
    assert_eq!(operation(&format!("{body}\nlen(_) -> 3")), None);
}
