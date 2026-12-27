//! Recognize a recurrence only when the recursive call uses the predecessor
//! and preserves each remaining argument.
use crate::facts::Op;
use faun_syntax::ast::{self, BinaryOp as B, ExprKind as E, Pattern as P};

pub(crate) fn classify(
    text: &str,
    tree: &ast::Tree,
    clauses: &[ast::Clause],
    zero: &str,
    succ: &str,
    builtin: bool,
) -> Option<Op> {
    let first = clauses.first()?;
    let name = first.name.text(text);
    if name.ends_with('!')
        || clauses.iter().any(|c| {
            c.name.text(text) != name
                || !c.results.guarded.is_empty()
                || c.patterns.len() != first.patterns.len()
        })
    {
        return None;
    }
    let expr = |e| tree[tree.bare(e)].kind;
    let is = |e, n: &str| matches!(expr(e), E::Name(a) if a.text(text)==n);
    let num = |e, n: &str| matches!(expr(e), E::Number(a) if a.text(text)==n);
    let call = |e, n: &str| match expr(e) {
        E::Call(f, args) if is(f, n) => Some(&tree[args]),
        _ => None,
    };
    let unary = |e, n: &str| match *call(e, n)? {
        [x] => Some(x),
        _ => None,
    };
    let binary = |e, op: B| match expr(e) {
        E::Binary { op: b, left, right } if op == b => Some((left, right)),
        _ => None,
    };
    let pattern = |p| tree[tree.bare_pattern(p)];
    let bind = |p| match pattern(p) {
        P::Bind(n) if n.text(text) != name => Some(n.text(text)),
        _ => None,
    };
    let base = first.results.otherwise?;
    if clauses.len() == 1 {
        let [p] = tree[first.patterns] else {
            return None;
        };
        let x = bind(p)?;
        if builtin && name == "to_nat" && is(base, x) {
            return Some(Op::ToNat);
        }
        let E::Method {
            receiver,
            name,
            arguments,
        } = expr(base)
        else {
            return None;
        };
        let [z, f] = tree[arguments] else { return None };
        let E::Lambda(args, body) = expr(f) else {
            return None;
        };
        let [arg] = tree[args] else { return None };
        return (is(receiver, x)
            && name.text(text) == "times"
            && is(z, zero)
            && is(unary(body, succ)?, bind(arg)?))
        .then_some(Op::FromNat);
    }
    let is_zero = |p| match pattern(p) {
        P::Constructor {
            qualifier: None,
            name,
            fields,
            ..
        } => name.text(text) == zero && fields.is_empty(),
        P::Number {
            numeral,
            negative: false,
            ..
        } => builtin && numeral.text(text) == "0",
        _ => false,
    };
    let pred = |p| match pattern(p) {
        P::Constructor {
            qualifier: None,
            name,
            fields,
            ..
        } if name.text(text) == succ && fields.len() == 1 => bind(tree[fields][0]),
        _ => None,
    };
    let [z, rest @ ..] = &tree[first.patterns] else {
        return None;
    };
    let step = clauses.last()?;
    let [s, args @ ..] = &tree[step.patterns] else {
        return None;
    };
    if !is_zero(*z) {
        return None;
    }
    let x = pred(*s)?;
    let body = step.results.otherwise?;
    let recur = |e, y: &str, op, n: &str| {
        let pair = if name == n { binary(e, op) } else { None };
        let (a, b) = pair.or_else(|| match *call(e, name)? {
            [a, b] => Some((a, b)),
            _ => None,
        })?;
        (x != y && is(a, x) && is(b, y)).then_some(())
    };
    let empty = is(base, zero) || (builtin && num(base, "0"));
    match (clauses, rest, args) {
        ([_, _], &[], &[]) if num(base, "0") => {
            let (a, b) = binary(body, B::Add)?;
            let (one, rec) = if num(a, "1") { (a, b) } else { (b, a) };
            (num(one, "1") && is(unary(rec, name)?, x)).then_some(Op::ToNat)
        }
        ([_, _], &[a], &[b]) if matches!(pattern(a), P::Bind(_)) && is(base, bind(a)?) => {
            recur(unary(body, succ)?, bind(b)?, B::Add, "add")?;
            Some(Op::Add)
        }
        ([_, _], &[a], &[b]) if empty && matches!(pattern(a), P::Wild(_)) => {
            let (left, right) = binary(body, B::Add)?;
            let y = bind(b)?;
            if !is(left, y) {
                return None;
            }
            recur(right, y, B::Multiply, "mul")?;
            Some(Op::Mul)
        }
        ([_, middle, _], &[a], &[b]) if empty && matches!(pattern(a), P::Wild(_)) => {
            let [m, z] = tree[middle.patterns] else {
                return None;
            };
            recur(body, pred(b)?, B::Subtract, "sub")?;
            (is_zero(z) && is(middle.results.otherwise?, bind(m)?)).then_some(Op::Sub)
        }
        ([_, _], &[init, wild], &[value, f]) if matches!(pattern(wild), P::Wild(_)) => {
            let [a, b, c] = *call(body, name)? else {
                return None;
            };
            let (v, f) = (bind(value)?, bind(f)?);
            (v != f
                && x != v
                && x != f
                && is(base, bind(init)?)
                && is(a, x)
                && is(unary(b, f)?, v)
                && is(c, f))
            .then_some(Op::Times)
        }
        _ => None,
    }
}
