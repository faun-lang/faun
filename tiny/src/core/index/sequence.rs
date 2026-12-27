//! Only a complete definition can stand for a library operation.
use crate::standard::ty;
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
    let op = recognize::sequence(text, tree, &[first, *second], ty::TRUE, ty::FALSE)?;
    if let Some(sig) = sig {
        let entry = standard::by_op(ty::LIST, op)?;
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
        let tokens = faun_syntax::lex::lex(text).unwrap();
        let file = super::Index::parsed(text, &tokens, 0, None, std::path::Path::new("")).unwrap();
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
    let prefix = "take([x, *xs], p) if p(x) then [x, *take(xs, p)]\ntake(_, _) -> []";
    assert_eq!(operation(prefix), Some(Op::KeepWhile));
    assert_eq!(operation(&prefix.replace("[]", "[1]")), None);
}
