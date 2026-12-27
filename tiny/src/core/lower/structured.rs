//! Specialize each callback to its input atom, then fuse the list operations
//! into the body of a single fold.

use super::{Barb, Build, Expr, Fold, Inst, Module, Source, Ssa, Term, body, expression};
use crate::Bin;

pub(super) struct Plan {
    source: Source,
    callbacks: Barb,
    stages: Vec<Stage>,
}

// Callback bodies share one buffer. Each stage consumes its own terms and
// uses the resulting atom as the new item or as a test on the current one.
struct Stage {
    terms: usize,
    operation: Operation,
}

enum Operation {
    Map(usize),
    Filter(usize),
}

pub(super) fn prepare(module: &Module<'_>, mut input: usize, out: &mut Barb) -> usize {
    let mut calls = Vec::new();
    while let Expr::Map(source, callback) | Expr::Filter(source, callback) = module.exprs[input] {
        calls.push((&module.exprs[input], callback));
        input = source;
    }
    let source = match module.exprs[input] {
        Expr::Items(value) => Source::Items(expression(module, value, out, None)),
        _ => Source::Range(expression(module, input, out, None)),
    };
    let fold = Fold::new(out.next, source);
    let mut callbacks = Barb {
        terms: Vec::new(),
        next: fold.body_start,
    };
    let mut item = fold.item;
    let mut filters = 0;
    let mut stages = Vec::with_capacity(calls.len());
    for (call, callback) in calls.into_iter().rev() {
        let start = callbacks.terms.len();
        let result = expression(module, callback, &mut callbacks, Some(item));
        let operation = if matches!(call, Expr::Map(..)) {
            item = result;
            Operation::Map(result)
        } else {
            filters += 1;
            Operation::Filter(result)
        };
        stages.push(Stage {
            terms: callbacks.terms.len() - start,
            operation,
        });
    }
    // After the callbacks, bind the addition and a join for each filter.
    out.next = fold.end(callbacks.next + 1 + filters);
    let plan = Plan {
        source,
        callbacks,
        stages,
    };
    out.terms.push(Term::Sum(Box::new(plan)));
    fold.acc
}

impl Plan {
    fn fuse(self, mut item: usize, acc: usize) -> Barb {
        let mut code = Barb {
            terms: Vec::with_capacity(self.callbacks.terms.len() + self.stages.len() * 3 + 2),
            next: self.callbacks.next,
        };
        let mut terms = self.callbacks.terms.into_iter();
        let mut filters = 0;
        for stage in self.stages {
            code.terms.extend(terms.by_ref().take(stage.terms));
            match stage.operation {
                Operation::Map(value) => item = value,
                Operation::Filter(test) => {
                    code.terms.push(Term::Match(test));
                    filters += 1;
                }
            }
        }
        let sum = code.bind(Inst::Binary(Bin::Add, acc, item));
        code.terms.push(Term::Return(sum));
        // A failed filter skips all subsequent callbacks and keeps the old sum.
        for _ in 0..filters {
            code.terms.push(Term::Return(acc));
            code.terms.push(Term::Return(code.next));
            code.next += 1;
        }
        code
    }
}

pub(super) fn emit(plan: Plan, ssa: &mut Ssa) {
    ssa.fold(plan.source, |ssa, item, acc| {
        let code = plan.fuse(item, acc);
        let result = body(&mut code.terms.into_iter(), ssa);
        debug_assert_eq!(ssa.values, code.next);
        result
    });
}
