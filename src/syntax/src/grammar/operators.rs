//! How tightly each infix operator binds, and which need parentheses.
//!
//! `a | b & c` is `a | (b & c)`, as `&` binds tighter. That alone would also
//! give `a & b << 1` and `a == b == c` a meaning, which few readers would
//! guess the same. So some operators have no order with each other:
//!
//! - `^` with `&` and `|`;
//! - a shift with arithmetic, `&`, `|`, `^` and another shift;
//! - a comparison with another comparison.
//!
//! The parser reads by [`Level`], and asks [`unordered`] of each operation
//! before it builds it. Operators in parentheses, or on either side of a
//! comparison, are apart: `a + 1 == b << 1` needs none.

use crate::ast::{BinaryOp, ExprId, ExprKind, Tree};
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::expressions::{self, Ordering};

/// How tightly an operator binds, from the loosest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Level {
    Or,
    And,
    Is,
    Comparison,
    /// Looser than arithmetic only so that arithmetic on a shift's left meets
    /// it in the parser's loop, where the two are refused.
    Shift,
    Sum,
    Product,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Infix {
    pub(super) op: BinaryOp,
    pub(super) level: Level,
    pub(super) right: Right,
}

/// What an operator takes on its right.
#[derive(Clone, Copy, Debug)]
pub(super) enum Right {
    /// Operations tighter than a level.
    Above(Level),
    /// One operand. An operator after it is left for the parser's loop, where
    /// it meets the one before.
    Operand,
}

pub(super) const fn infix(kind: Kind) -> Option<Infix> {
    let (op, level) = match kind {
        Kind::Bar => (BinaryOp::Or, Level::Or),
        Kind::Caret => (BinaryOp::Xor, Level::Or),
        Kind::Amp => (BinaryOp::And, Level::And),
        Kind::EqEq => (BinaryOp::Equal, Level::Comparison),
        Kind::Ne => (BinaryOp::NotEqual, Level::Comparison),
        Kind::Lt => (BinaryOp::Less, Level::Comparison),
        Kind::Le => (BinaryOp::LessEqual, Level::Comparison),
        Kind::Gt => (BinaryOp::Greater, Level::Comparison),
        Kind::Ge => (BinaryOp::GreaterEqual, Level::Comparison),
        Kind::Shl => (BinaryOp::ShiftLeft, Level::Shift),
        Kind::Shr => (BinaryOp::ShiftRight, Level::Shift),
        Kind::Plus => (BinaryOp::Add, Level::Sum),
        Kind::Minus => (BinaryOp::Subtract, Level::Sum),
        Kind::Slash => (BinaryOp::Divide, Level::Product),
        Kind::Percent => (BinaryOp::Remainder, Level::Product),
        Kind::Star => (BinaryOp::Multiply, Level::Product),
        _ => return None,
    };
    let right = match op {
        // An `&` on either side of `^` is left for the parser's loop too.
        BinaryOp::Xor => Right::Above(Level::And),
        BinaryOp::ShiftLeft | BinaryOp::ShiftRight => Right::Operand,
        _ => Right::Above(level),
    };
    Some(Infix { op, level, right })
}

/// How tightly an operator binds, `is` among them.
#[cfg(test)]
pub(crate) fn level(kind: Kind) -> Option<Level> {
    match kind {
        Kind::KwIs => Some(Level::Is),
        _ => infix(kind).map(|infix| infix.level),
    }
}

/// Two operators side by side that have no order, as `first before second
/// after third`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Unordered {
    before: BinaryOp,
    after: BinaryOp,
    operands: [ExprId; 3],
}

/// The operators that `left op right` puts side by side without an order.
pub(super) fn unordered(
    tree: &Tree,
    left: ExprId,
    op: BinaryOp,
    right: ExprId,
) -> Option<Unordered> {
    before(tree, left, op, right).or_else(|| after(tree, left, op, right))
}

/// The operator nearest the end of `left` that has no order with the `op`
/// after it.
///
/// The operators whose right side ends there are found down the right of
/// `left`. A comparison orders what is on its right.
fn before(tree: &Tree, left: ExprId, op: BinaryOp, right: ExprId) -> Option<Unordered> {
    let mut nearest = None;
    let mut last = left;
    while let ExprKind::Binary {
        op: before,
        left: first,
        right: second,
    } = tree[last].kind
    {
        if have_no_order(before, op) {
            nearest = Some(Unordered {
                before,
                after: op,
                operands: [first, second, right],
            });
        }
        if is_comparison(before) {
            break;
        }
        last = second;
    }
    nearest
}

/// The operator of `right`, where it has no order with the `op` before it.
///
/// Only a shift is read whole on the right of what it has no order with, as
/// it binds tighter than `&`, `|` and `^`.
fn after(tree: &Tree, left: ExprId, op: BinaryOp, right: ExprId) -> Option<Unordered> {
    match tree[right].kind {
        ExprKind::Binary {
            op: after,
            left: second,
            right: third,
        } if have_no_order(op, after) => Some(Unordered {
            before: op,
            after,
            operands: [left, second, third],
        }),
        _ => None,
    }
}

impl Unordered {
    /// The operand between the two operators.
    pub(super) const fn between(&self) -> ExprId {
        self.operands[1]
    }

    pub(super) fn message(&self, tree: &Tree, source: &str) -> Message {
        let written = self.operands.map(|operand| tree[operand].span.text(source));
        let is_short = written.iter().all(|text| !text.contains('\n'))
            && written.iter().map(|text| text.len()).sum::<usize>() <= LONGEST_SHOWN;
        let shown = is_short.then_some(written);
        let (before, after) = (spelled(self.before), spelled(self.after));
        if !is_comparison(self.before) {
            return if self.before == self.after {
                expressions::repeated_shift(before, shown)
            } else {
                expressions::operators_need_parentheses(before, after, shown)
            };
        }
        match (is_ordering(self.before), is_ordering(self.after)) {
            (true, true) => expressions::comparison_of_comparison(before, after, shown),
            (true, false) => {
                expressions::ordering_beside_equality(before, after, Ordering::First, shown)
            }
            (false, true) => {
                expressions::ordering_beside_equality(before, after, Ordering::Second, shown)
            }
            (false, false) => expressions::equality_of_equality(before, after, shown),
        }
    }
}

/// Three operands longer than this together are shown as letters.
const LONGEST_SHOWN: usize = 48;

/// Whether `before` and `after`, side by side, need parentheses.
const fn have_no_order(before: BinaryOp, after: BinaryOp) -> bool {
    if is_comparison(before) || is_comparison(after) {
        return is_comparison(before) && is_comparison(after);
    }
    if is_bitwise(before) && is_bitwise(after) {
        return matches!(before, BinaryOp::Xor) != matches!(after, BinaryOp::Xor);
    }
    is_shift(before) || is_shift(after)
}

const fn is_comparison(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::Equal | BinaryOp::NotEqual) || is_ordering(op)
}

const fn is_ordering(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Less | BinaryOp::LessEqual | BinaryOp::Greater | BinaryOp::GreaterEqual
    )
}

const fn is_bitwise(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::And | BinaryOp::Or | BinaryOp::Xor)
}

const fn is_shift(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::ShiftLeft | BinaryOp::ShiftRight)
}

const fn spelled(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Or => "|",
        BinaryOp::Xor => "^",
        BinaryOp::And => "&",
        BinaryOp::Equal => "==",
        BinaryOp::NotEqual => "!=",
        BinaryOp::Less => "<",
        BinaryOp::LessEqual => "<=",
        BinaryOp::Greater => ">",
        BinaryOp::GreaterEqual => ">=",
        BinaryOp::ShiftLeft => "<<",
        BinaryOp::ShiftRight => ">>",
        BinaryOp::Add => "+",
        BinaryOp::Subtract => "-",
        BinaryOp::Multiply => "*",
        BinaryOp::Divide => "/",
        BinaryOp::Remainder => "%",
    }
}

#[cfg(test)]
mod tests {
    use crate::ast::{ExprId, ExprKind, Item, Tree};
    use crate::parse;

    /// `written` with each operation in parentheses, or its first two
    /// operators that have no order.
    #[track_caller]
    fn read(written: &str) -> String {
        let source = format!("f(a, b, c, d) -> {written}\n");
        let module = match parse(&source) {
            Ok(module) => module,
            Err(errors) => return errors[0].message.text.clone(),
        };
        let [Item::Clause(clause)] = module.items[..] else {
            panic!("{written}: one clause");
        };
        let body = clause.results.otherwise.expect("an unguarded clause");
        grouped(&module.tree, body, &source)
    }

    fn grouped(tree: &Tree, value: ExprId, source: &str) -> String {
        match tree[value].kind {
            ExprKind::Binary { op, left, right } => format!(
                "({} {} {})",
                grouped(tree, left, source),
                super::spelled(op),
                grouped(tree, right, source)
            ),
            ExprKind::Paren(inner) => grouped(tree, inner, source),
            _ => tree[value].span.text(source).to_owned(),
        }
    }

    #[test]
    fn groups_what_has_an_order() {
        for (written, meant) in [
            ("a | b & c", "(a | (b & c))"),
            ("a - b - c", "((a - b) - c)"),
            ("a + b * c == d", "((a + (b * c)) == d)"),
            ("a ^ b ^ c", "((a ^ b) ^ c)"),
            ("a + 1 == b << 1", "((a + 1) == (b << 1))"),
            ("a & b == c << d", "(a & (b == (c << d)))"),
            ("(a == b) == c", "((a == b) == c)"),
        ] {
            assert_eq!(read(written), meant, "{written}");
        }
    }

    #[test]
    fn refuses_what_has_none() {
        for (written, pair) in [
            ("a ^ b & c", "`^` beside `&`"),
            ("a & b ^ c", "`&` beside `^`"),
            ("a | b << c", "`|` beside `<<`"),
            ("a << b + c", "`<<` beside `+`"),
            ("a << b << c", "`<<` beside `<<`"),
            ("a | b * c << d", "`*` beside `<<`"),
            ("a < b == c", "`<` beside `==`"),
        ] {
            assert_eq!(read(written), format!("{pair} needs parentheses"));
        }
    }
}
