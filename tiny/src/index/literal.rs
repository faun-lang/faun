//! Check the range of numbers in the syntax, before a caller gives the other types.
use super::{Diagnostic, Index};
use crate::{
    check::{NAT, NUM, Ty, U8, minimum},
    ssa::Bin,
    standard::{lookup, ty},
};
use faun_syntax::ast::{BinaryOp as Op, ExprId, ExprKind as E, NumeralKind, Statement, Tree};
use num_bigint::{BigInt, Sign};

impl Index<'_> {
    // A method unique to Nat settles an otherwise untyped receiver.
    pub(super) fn receiver(&self, tree: &Tree, id: ExprId) -> Result<(), Diagnostic> {
        if let E::Method { receiver, name, .. } = tree[id].kind
            && matches!(tree[tree.bare(receiver)].kind, E::Binary { .. })
            && let Ok(Some(n)) = number(self.source, tree, receiver, NAT)
            && n.sign() == Sign::Minus
            && lookup(ty::NAT, name.text(self.source)).is_some()
            && lookup(ty::INT, name.text(self.source)).is_none()
        {
            return Err(self.at(tree[receiver].span, "negative result needs Int"));
        }
        Ok(())
    }
}

/// The value of a number in the syntax, unless the type `ty` can't have it. `None`
/// if only its use can tell.
pub(crate) fn number(
    source: &str,
    tree: &Tree,
    id: ExprId,
    ty: Ty,
) -> Result<Option<BigInt>, &'static str> {
    const LARGE: &str = "integer literal too large";
    let n = match tree[tree.bare(id)].kind {
        E::Number(n) => match n.kind {
            NumeralKind::Number => faun_syntax::literal::magnitude(n, source)
                .map_err(|_| LARGE)?
                .into(),
            NumeralKind::Character => {
                let c = faun_syntax::literal::scalar(n, source).map_err(|_| LARGE)?;
                if ty == U8 && !c.is_ascii() {
                    return Err(LARGE);
                }
                BigInt::from(u32::from(c))
            }
            NumeralKind::Decimal => return Ok(None),
        },
        E::Binary { left, op, right } => {
            let shift = matches!(op, Op::ShiftLeft | Op::ShiftRight);
            let a = number(source, tree, left, ty)?;
            let amount = if shift && ty != NAT { NUM } else { ty };
            let b = number(source, tree, right, amount)?;
            let Some((a, b)) = a.zip(b) else {
                return Ok(None);
            };
            let op = Bin::from(op);
            if op.compares() {
                return Ok(None);
            }
            if ty == NAT && (a.sign() == Sign::Minus || b.sign() == Sign::Minus) {
                return Ok(Some(a.min(b)));
            }
            let Some(n) = op.exact(a, b) else {
                return Ok(None);
            };
            n
        }
        E::Block(lines) => {
            if let Some(Statement::Value(last)) = tree[lines].last() {
                return number(source, tree, *last, ty);
            }
            return Ok(None);
        }
        _ => return Ok(None),
    };
    if ty != NAT && (n.sign() == Sign::Minus || minimum(n.bits()) > ty) {
        return Err(LARGE);
    }
    Ok((n.bits() <= Bin::LONGEST || n.sign() == Sign::Minus).then_some(n))
}

#[test]
fn check_words_before_a_caller_supplies_the_type_or_callback() {
    for (signature, body, fits, large) in [
        ("a -> U8 where a.to_nat : a -> Nat", "0xff", "0xff", "0x100"),
        ("(U8 -> U8) -> U8", "x(15 * 17)", "15 * 17", "16 * 16"),
        (
            "a -> U64",
            "4294967296 * 4294967295",
            "4294967295",
            "4294967296",
        ),
    ] {
        let text = format!("f : {signature}\nf(x) -> {body}\nmain!(h) -> h.exit!(0)");
        crate::verify::build("main.fn", &text).unwrap();
        assert!(crate::verify::build("main.fn", &text.replace(fits, large)).is_err());
    }
}

#[test]
fn a_large_intermediate_still_decides_the_type_of_a_difference() {
    for result in ["0", "U8.wrap(f(0))"] {
        let text = format!(
            "f : Nat -> Nat\nf(_) -> 2305843009213693953 - (8 * 2305843009213693953)\nmain!(h) -> h.exit!({result})"
        );
        assert!(crate::verify::build("main.fn", &text).is_err());
        crate::verify::build("main.fn", &text.replace("-> Nat", "-> Int")).unwrap();
    }
}
