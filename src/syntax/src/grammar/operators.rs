//! Defines how tightly each infix operator binds, and which need parentheses.
//!
//! `a | b & c` is `a | (b & c)`, because `&` binds tighter. Some operators have
//! no order, and using them side by side is an error:
//!
//! - `^` with `&` or `|`, as in `a ^ b & c`
//! - `<<` or `>>` with arithmetic, `&`, `|`, `^` or another shift, as in
//!   `a << b + c`
//! - a comparison with another, as in `a == b == c`
//!
//! The parser checks `is` separately, since a pattern follows it.
//!
//! `a + 1 == b << 1` is fine: the `==` separates the `+` from the `<<`.

use crate::ast::{BinaryOp, ExprId, ExprKind, Tree};
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::expressions::{self, Ordering};

/// How tightly an operator binds, from loosest to tightest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Level {
    Or,
    And,
    Is,
    Comparison,
    /// Arithmetic beside a shift needs parentheses. Arithmetic has a tighter
    /// level so that the parser reads `a + b` in `a + b << c` before it finds the
    /// `<<`.
    Shift,
    Sum,
    Product,
}

// Keep the precedence of each token and the spelling used in errors together.
macro_rules! operators {
    ($($token:ident => $op:ident, $level:ident, $text:literal;)*) => {
        pub(super) const fn infix(kind: Kind) -> Option<(BinaryOp, Level)> {
            match kind {
                $(Kind::$token => Some((BinaryOp::$op, Level::$level)),)*
                _ => None,
            }
        }

        const fn spelled(op: BinaryOp) -> &'static str {
            match op { $(BinaryOp::$op => $text,)* }
        }
    };
}

operators! {
    Bar => Or, Or, "|";
    Caret => Xor, Or, "^";
    Amp => And, And, "&";
    EqEq => Equal, Comparison, "==";
    Ne => NotEqual, Comparison, "!=";
    Lt => Less, Comparison, "<";
    Le => LessEqual, Comparison, "<=";
    Gt => Greater, Comparison, ">";
    Ge => GreaterEqual, Comparison, ">=";
    Shl => ShiftLeft, Shift, "<<";
    Shr => ShiftRight, Shift, ">>";
    Plus => Add, Sum, "+";
    Minus => Subtract, Sum, "-";
    Slash => Divide, Product, "/";
    Percent => Remainder, Product, "%";
    Star => Multiply, Product, "*";
}

/// Returns the level of an infix operator, including `is`, which isn't a
/// [`BinaryOp`].
pub(crate) fn level(kind: Kind) -> Option<Level> {
    match kind {
        Kind::KwIs => Some(Level::Is),
        _ => infix(kind).map(|(_, level)| level),
    }
}

/// Two operators that need parentheses: `^` and `&` in `a ^ b & c`, with the
/// operands `a`, `b` and `c`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Unordered {
    before: BinaryOp,
    after: BinaryOp,
    operands: [ExprId; 3],
}

/// Returns two operators in `left op right` that need parentheses and don't
/// have them. One of the two is `op`.
pub(super) fn unordered(
    tree: &Tree,
    left: ExprId,
    op: BinaryOp,
    right: ExprId,
) -> Option<Unordered> {
    before(tree, left, op, right).or_else(|| after(tree, left, op, right))
}

/// Looks for an operator in `left` that needs parentheses beside `op`.
///
/// In `a + b * c << d`, both `+` and `*` do. The `*` is nearest to the `<<`, so
/// the error is about that one. The search stops at a comparison, which
/// separates the operators on either side of it.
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

/// Checks `op` against the operator of `right`, as in `a & b << c`. Only a
/// shift can be there: it binds tighter than `&`, so `b << c` is read first.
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
    /// Returns `b` for `a ^ b & c`.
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

/// The most bytes of operands that an error quotes. It shows longer ones as
/// `a`, `b` and `c`.
const LONGEST_SHOWN: usize = 48;

/// Whether two operators side by side need parentheses.
#[must_use]
pub const fn have_no_order(before: BinaryOp, after: BinaryOp) -> bool {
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

#[cfg(test)]
mod tests {
    use crate::ast::{ExprId, ExprKind, Item, Tree};
    use crate::parse;

    /// Returns `written` with parentheses around each operation, or its error.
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
    fn rejects_what_has_none() {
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
