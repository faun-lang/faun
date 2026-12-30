//! Check the range of numbers in the syntax, before a caller gives the other types.
use super::{Diagnostic, Index};
use crate::{
    check::{NAT, NUM, Ty, U8, U64, minimum},
    ssa::Bin,
    standard::{lookup, ty},
};
use faun_syntax::ast::{BinaryOp as Op, ExprId, ExprKind as E, NumeralKind, Tree};

impl Index<'_> {
    // A method unique to Nat settles an otherwise untyped receiver.
    pub(super) fn receiver(&self, tree: &Tree, id: ExprId) -> Result<(), Diagnostic> {
        if let E::Method { receiver, name, .. } = tree[id].kind
            && matches!(tree[tree.bare(receiver)].kind, E::Binary { .. })
            && let Ok(Some(n)) = number(self.source, tree, receiver, NAT)
            && n < 0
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
) -> Result<Option<i64>, &'static str> {
    const LARGE: &str = "integer literal too large";
    let n = match tree[tree.bare(id)].kind {
        E::Number(n) => match n.kind {
            NumeralKind::Number => {
                u64::from_str_radix(n.digits(source), n.radix(source)).map_err(|_| LARGE)?
            }
            NumeralKind::Character => {
                let c = faun_syntax::literal::scalar(n, source).map_err(|_| LARGE)?;
                if ty == U8 && !c.is_ascii() {
                    return Err(LARGE);
                }
                u64::from(c)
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
            match op.fold(a, b) {
                _ if op.compares() => return Ok(None),
                // A negative operand already rules out Nat.
                _ if ty == NAT && a.min(b) < 0 => return Ok(Some(a.min(b))),
                value if ty == NAT => return Ok(value),
                Some(n) => u64::try_from(n).map_err(|_| LARGE)?,
                None if ty >= U64 || a == 0 => return Ok(None),
                None => return Err(LARGE),
            }
        }
        _ => return Ok(None),
    };
    if ty != NAT && minimum(n.bit_width().into()) > ty {
        return Err(LARGE);
    }
    Ok(i64::try_from(n).ok())
}

#[test]
fn check_words_before_a_caller_supplies_the_type_or_callback() {
    for (signature, body, fits, large) in [
        ("a -> U8 where a.to_nat : a -> Nat", "0xff", "0xff", "0x100"),
        ("(U8 -> U8) -> U8", "x(15 * 17)", "15 * 17", "16 * 16"),
    ] {
        let text = format!("f : {signature}\nf(x) -> {body}\nmain!(h) -> h.exit!(0)");
        crate::verify::build("main.fn", &text).unwrap();
        assert!(crate::verify::build("main.fn", &text.replace(fits, large)).is_err());
    }
}
