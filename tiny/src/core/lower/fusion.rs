//! Compile a chain of maps and filters to one loop over a range or a literal list.

use super::{Build, Source, expression};
use crate::{Bin, Expr, Inst, Module};

pub(super) fn sum(module: &Module<'_>, mut input: usize, out: &mut impl Build) -> usize {
    if let Expr::Levels(n, fanout, a, b) = module.exprs[input] {
        let limit = expression(module, n, out, None);
        return out.fold(Source::Range(limit), |out, i, acc| {
            let k = out.bind(Inst::Num(i64::from(fanout)));
            let sub = out.bind(Inst::Binary(Bin::Mul, acc, k));
            let weight = out.bind(Inst::Num(a));
            let term = out.bind(Inst::Binary(Bin::Mul, i, weight));
            let c = out.bind(Inst::Num(a.wrapping_add(b)));
            let here = out.bind(Inst::Binary(Bin::Add, term, c));
            out.bind(Inst::Binary(Bin::Add, sub, here))
        });
    }
    // Walk from the sum to the source. The last step collected runs first.
    let mut steps = Vec::new();
    while let step @ (Expr::Map(source, _) | Expr::Filter(source, _)) = &module.exprs[input] {
        steps.push(step);
        input = *source;
    }
    let source = match module.exprs[input] {
        Expr::Items(v, length) => {
            let ptr = expression(module, v, out, None);
            if length == Some(0) {
                return out.bind(Inst::Num(0));
            }
            Source::Items(ptr, length)
        }
        _ => Source::Range(expression(module, input, out, None)),
    };
    out.fold(source, |out, item, acc| {
        accumulate(module, &steps, out, item, acc)
    })
}

fn accumulate(
    module: &Module<'_>,
    mut steps: &[&Expr<'_>],
    out: &mut impl Build,
    mut item: usize,
    acc: usize,
) -> usize {
    while let Some((step, rest)) = steps.split_last() {
        match **step {
            Expr::Map(_, body) => item = expression(module, body, out, Some(item)),
            Expr::Filter(_, body) => {
                let keep = expression(module, body, out, Some(item));
                return out.branch(keep, |out, yes| {
                    if yes {
                        accumulate(module, rest, out, item, acc)
                    } else {
                        acc
                    }
                });
            }
            _ => unreachable!("expected a list operation"),
        }
        steps = rest;
    }
    out.bind(Inst::Binary(Bin::Add, acc, item))
}
