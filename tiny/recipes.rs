use crate::facts::{Op, Step};
use faun_syntax::ast::{self, ExprKind as E, Pattern, Type};

// Primitives and compound operations with a dedicated implementation.
// Recursive list and natural operations go through structural matching first.
pub(crate) fn primitive(owner: &str, name: &str) -> Option<Op> {
    use Op::*;
    Some(match (owner, name) {
        ("List", "range") => Range,
        ("List", "repeat") => Repeat,
        ("List", "get") => Get,
        ("List", "first") => First,
        ("List", "last") => Last,
        ("List", "count") => Count,
        ("List", "with_index") => WithIndex,
        ("List", "map_with_state") => MapWithState,
        ("List", "flat_map") => FlatMap,
        ("List", "sum") => Sum,
        ("List", "try_each!") => TryEach,
        ("List", "any") => Any,
        ("List", "all") => All,
        ("U64" | "U8", "wrap") => Wrap,
        ("U64", "min") => Min,
        ("U64", "max") => Max,
        ("Int", "of_nat") => OfNat,
        ("F64", "round_of_nat" | "round_of_int") => Round,
        ("F64", "sqrt") => Sqrt,
        ("Bool", "select") => Select,
        ("Bool", "to_nat") => BoolToNat,
        ("U64" | "U8", "to_nat") => ToNat,
        _ => return None,
    })
}

pub(crate) fn compile(
    owner: &str,
    text: &str,
    tree: &ast::Tree,
    clauses: &[ast::Clause],
    signature: Option<ast::SignatureDecl>,
) -> Vec<Step> {
    let mut code = vec![];
    let [c] = clauses else { return code };
    let Some(sig) = signature else { return code };
    let same = |id| matches!(tree[id],Type::Named{name,arguments,..} if arguments.is_empty() && name.text(text)==owner);
    if !matches!(owner, "Nat" | "Int" | "U64" | "F64")
        || sig.ty.arrow() != ast::Arrow::Pure
        || !sig.constraints.is_empty()
        || !same(sig.ty.result)
        || sig.ty.parameters.len() != c.patterns.len()
        || !tree[sig.ty.parameters].iter().all(|&t| same(t))
        || !c.results.guarded.is_empty()
        || !(1..=2).contains(&c.patterns.len())
    {
        return code;
    }
    let params = &tree[c.patterns];
    if c.results
        .otherwise
        .and_then(|id| expression(text, tree, params, id, false, &mut code))
        .is_none()
    {
        code.clear();
    }
    code
}

fn expression(
    text: &str,
    tree: &ast::Tree,
    params: &[ast::PatternId],
    id: ast::ExprId,
    boolean: bool,
    out: &mut Vec<Step>,
) -> Option<()> {
    use ast::BinaryOp::{LessEqual, Subtract};
    let mut emit = |id, b| expression(text, tree, params, id, b, out);
    let step = match tree[tree.bare(id)].kind {
        E::Name(n) if !boolean => {
            let i = params
                .iter()
                .position(|&p| matches!(tree[p],Pattern::Bind(x) if x.text(text)==n.text(text)))?;
            Step::Param(u8::try_from(i).ok()?)
        }
        E::Binary { op, left, right } => {
            let step = match (boolean, op) {
                (true, LessEqual) => Step::LessEqual,
                (false, Subtract) => Step::Subtract,
                _ => return None,
            };
            emit(left, false)?;
            emit(right, false)?;
            step
        }
        E::If { condition, yes, no } if !boolean => {
            emit(condition, true)?;
            emit(yes, false)?;
            emit(no, false)?;
            Step::Choose
        }
        E::Method {
            receiver,
            name,
            arguments,
        } if !boolean && name.text(text) == "select" && arguments.len() == 2 => {
            emit(receiver, true)?;
            for &a in &tree[arguments] {
                emit(a, false)?;
            }
            Step::Choose
        }
        _ => return None,
    };
    out.push(step);
    (out.len() <= crate::facts::MAX_STEPS).then_some(())
}
