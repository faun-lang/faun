//! Recognize the signatures that build records.
//!
//! A function with shape `(F(a, e), F(b, e), (a, b) -> c) -> F(c, e)` can build
//! a record. Called with one record, such as `Result.map2({x: rx, y: ry})`, it
//! is applied a field at a time: the checker types the call that way and
//! elaborates it into calls of two fields and a combining lambda.

use crate::hir as h;

/// Whether a written signature pairs two values of one shape.
pub(crate) fn pairs(signature: &h::SignatureDecl) -> bool {
    let [
        h::Type::Named(shape, first),
        h::Type::Named(other, second),
        h::Type::Function(combined, _, combined_result),
    ] = signature.parameters.as_slice()
    else {
        return false;
    };
    let h::Type::Named(result, produced) = &signature.result else {
        return false;
    };
    let (
        Some((h::Type::Variable(a), rest)),
        Some((h::Type::Variable(b), other_rest)),
        Some((h::Type::Variable(c), result_rest)),
    ) = (
        first.split_first(),
        second.split_first(),
        produced.split_first(),
    )
    else {
        return false;
    };
    shape == other
        && shape == result
        && a != b
        && rest == other_rest
        && rest == result_rest
        && combined.as_slice() == [h::Type::Variable(*a), h::Type::Variable(*b)]
        && **combined_result == h::Type::Variable(*c)
}
