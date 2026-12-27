//! Compile a chain of maps and filters to one loop over a range or a literal list.

use super::{Build, Source, expression};
use crate::{Bin, Expr, Inst, Module};

pub(super) fn sum(module: &Module<'_>, mut input: usize, out: &mut impl Build) -> usize {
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
