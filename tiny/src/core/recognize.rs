//! Match both clauses of a list traversal, including every recursive argument.
use crate::facts::Op;
use faun_syntax::ast::{self, BinaryOp, ExprId, ExprKind as E, Pattern as P, Statement};

pub(crate) fn sequence(
    text: &str,
    tree: &ast::Tree,
    clauses: &[ast::Clause],
    tags: Option<(&str, &str)>,
) -> Option<Op> {
    let [first, second] = clauses else {
        return None;
    };
    let name = first.name.text(text);
    let arity = first.patterns.len();
    if !(1..=3).contains(&arity)
        || second.patterns.len() != arity
        || name != second.name.text(text)
        || name.ends_with('!')
    {
        return None;
    }
    let pattern = |p| tree[tree.bare_pattern(p)];
    let expr = |e: ExprId| tree[tree.bare(e)].kind;
    let is = |e, n: &str| matches!(expr(e), E::Name(a) if a.text(text)==n);
    let call = |e, n: &str| match expr(e) {
        E::Call(f, args) if is(f, n) => Some(&tree[args]),
        _ => None,
    };
    let calls = |e, n: &str, args: &[&str]| {
        call(e, n).is_some_and(|xs| {
            xs.len() == args.len() && xs.iter().zip(args).all(|(&x, &a)| is(x, a))
        })
    };
    let nil = |e| match tags {
        None => matches!(expr(e),E::List(xs,None) if xs.is_empty()),
        Some((nil, _)) => is(e, nil),
    };
    let cons = |e| match tags {
        None => match expr(e) {
            E::List(xs, Some(t)) if xs.len() == 1 => Some((tree[xs][0], t)),
            _ => None,
        },
        Some((_, cons)) => match *call(e, cons)? {
            [x, t] => Some((x, t)),
            _ => None,
        },
    };
    let shape = |p| match pattern(p) {
        P::List { elements, rest, .. } if tags.is_none() => match (&tree[elements], rest) {
            ([], None) => Some(None),
            ([x], Some(t)) => Some(Some((*x, t))),
            _ => None,
        },
        P::Constructor {
            qualifier: None,
            name,
            fields,
            ..
        } => match &tree[fields] {
            [] if name.text(text) == tags?.0 => Some(None),
            [x, t] if name.text(text) == tags?.1 => Some(Some((*x, *t))),
            _ => None,
        },
        _ => None,
    };
    let wild = |p| matches!(pattern(p), P::Wild(_));
    let (base, step) = match shape(tree[first.patterns][0])? {
        None => (first, second),
        Some(_) => (second, first),
    };
    let (&p, extra) = tree[base.patterns].split_first()?;
    let (&q, params) = tree[step.patterns].split_first()?;
    if !base.results.guarded.is_empty() || (!wild(p) && shape(p)?.is_some()) {
        return None;
    }
    let zero = base.results.otherwise?;
    let body = step.results.otherwise?;
    let guards = &tree[step.results.guarded];
    let is_empty = arity == 1 && guards.is_empty() && is(zero, "True") && is(body, "False");
    if is_empty && wild(q) {
        return Some(Op::IsEmpty);
    }
    let (head, tail) = shape(q)??;
    // At most five bindings for the two heads, two tails and a callback.
    let mut seen = [name; 6];
    let mut used = 1;
    let mut bind = |p| match pattern(p) {
        P::Wild(_) => Some(""),
        P::Bind(n) if !seen[..used].contains(&n.text(text)) => {
            *seen.get_mut(used)? = n.text(text);
            used += 1;
            Some(n.text(text))
        }
        _ => None,
    };
    let (x, xs) = (bind(head)?, bind(tail)?);
    let unused = extra.iter().all(|&p| wild(p));
    let conditional = match guards {
        [g] => Some((g.condition, g.result, body)),
        [] => match expr(body) {
            E::If { condition, yes, no } => Some((condition, yes, no)),
            _ => None,
        },
        _ => return None,
    };
    if let Some((condition, yes, no)) = conditional {
        let [test] = *params else { return None };

        let f = bind(test)?;
        let (h, t) = cons(yes)?;
        return (unused
            && nil(zero)
            && calls(condition, f, &[x])
            && is(h, x)
            && calls(t, name, &[xs, f])
            && calls(no, name, &[xs, f]))
        .then_some(Op::KeepIf);
    }
    match *params {
        [] if is_empty => Some(Op::IsEmpty),
        [] => {
            let E::Binary {
                op: BinaryOp::Add,
                left,
                right,
            } = expr(body)
            else {
                return None;
            };
            let number = |e, s: &str| matches!(expr(e), E::Number(n) if n.text(text)==s);
            let (one, tail) = if number(left, "1") {
                (left, right)
            } else {
                (right, left)
            };
            (number(zero, "0") && number(one, "1") && calls(tail, name, &[xs])).then_some(Op::Size)
        }
        [f] if unused && nil(zero) => {
            let f = bind(f)?;
            let (h, t) = cons(body)?;
            (calls(h, f, &[x]) && calls(t, name, &[xs, f])).then_some(Op::Map)
        }
        [other, f] if wild(p) && unused && nil(zero) => {
            let (h, t) = cons(body)?;
            let (y, ys) = shape(other)??;
            let (y, ys, f) = (bind(y)?, bind(ys)?, bind(f)?);
            (calls(h, f, &[x, y]) && calls(t, name, &[xs, ys, f])).then_some(Op::Map2)
        }
        [s, f] => {
            let (s, f) = (bind(s)?, bind(f)?);
            if let E::Block(lines) = expr(body) {
                let [Statement::Binding { pattern, value }, Statement::Value(out)] = tree[lines]
                else {
                    return None;
                };
                let next = bind(pattern)?;
                let (h, t) = cons(out)?;
                return (unused
                    && nil(zero)
                    && calls(value, f, &[s, x])
                    && is(h, next)
                    && calls(t, name, &[xs, next, f]))
                .then_some(Op::RunningFold);
            }
            let P::Bind(initial) = pattern(extra[0]) else {
                return None;
            };
            let [a, b, c] = *call(body, name)? else {
                return None;
            };
            (wild(extra[1])
                && is(zero, initial.text(text))
                && is(a, xs)
                && calls(b, f, &[s, x])
                && is(c, f))
            .then_some(Op::Fold)
        }
        _ => None,
    }
}

#[test]
fn follow_the_binding_of_each_argument() {
    let classify = |src: &str, tags| {
        let m = faun_syntax::parse(src).unwrap();
        let [ast::Item::Clause(a), ast::Item::Clause(b)] = m.items[..] else {
            panic!()
        };
        sequence(src, &m.tree, &[a, b], tags)
    };
    let fold = "go([], v, _) -> v\ngo([a, *b], s, g) -> go(b, g(s, a), g)";
    assert_eq!(classify(fold, None), Some(Op::Fold));
    for wrong in [
        "go(b, g(a, s), g)",
        "go(a, g(s, a), g)",
        "go(b, g(s, a), s)",
        "other(b, g(s, a), g)",
    ] {
        assert_eq!(
            classify(&fold.replace("go(b, g(s, a), g)", wrong), None),
            None
        );
    }
    let map = "apply(End, _) -> End\napply(Link(x, xs), f) -> Link(f(x), apply(xs, f))";
    let tags = Some(("End", "Link"));
    assert_eq!(classify(map, tags), Some(Op::Map));
    assert_eq!(classify(map, None), None);
    assert_eq!(classify(&map.replace("f(x)", "f(xs)"), tags), None);
    assert_eq!(
        classify(&map.replace("Link(x, xs)", "Link(x, x)"), tags),
        None
    );
}
