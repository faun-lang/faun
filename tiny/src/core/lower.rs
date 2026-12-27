mod fusion;
mod owned;

use super::{
    Expr, Fun, Module, Ssa,
    ssa::{End, Inst, id, ix},
};

pub(crate) fn lower(module: &Module, fun: &Fun) -> Ssa {
    let mut ssa = Ssa::default();
    ssa.build(module, fun);
    ssa
}

// Both children are the same recursive result. Any label is parameter zero.
fn twins(child: usize, mask: u8, count: u8, out: &mut Ssa) -> usize {
    out.retain(child);
    let fields = [0, 1, 2].map(|i| if mask & (1 << i) == 0 { 0 } else { child });
    out.alloc(&fields[..count.into()], mask)
}

pub(super) fn unpack(out: &mut Ssa, fields: u8) {
    for index in 0..usize::from(fields) {
        let id = out.field(0, index);
        debug_assert_eq!(id, ix(out.arity) + index);
    }
}

fn expression(module: &Module, id: usize, out: &mut Ssa, element: Option<usize>) -> usize {
    let mut emit = |id| expression(module, id, out, element);
    match &module.exprs[id] {
        Expr::Empty => out.num(0),
        Expr::Node(fields, mask) => {
            let fields: Vec<_> = fields.iter().copied().map(emit).collect();
            out.alloc(&fields, *mask)
        }
        Expr::Uniform(v, mask, count) => {
            let child = emit(*v);
            twins(child, *mask, *count, out)
        }
        Expr::Field(index) => ix(out.arity) + index,
        Expr::Case {
            empty,
            node,
            fields,
            ..
        } => out.branch(0, |out, present| {
            if present {
                unpack(out, *fields);
            }
            expression(module, if present { *node } else { *empty }, out, element)
        }),
        Expr::Sum(input) => fusion::sum(module, *input, out),
        Expr::Element => element.expect("inside a list callback"),
        Expr::Literal(data) => out.literal(data.iter().copied()),
        Expr::Range(limit) => emit(*limit),
        Expr::Param(n) => *n,
        Expr::Num(n) => out.num(*n),
        Expr::Bool(b) => out.num(i64::from(*b)),
        Expr::Argc => out.bind(Inst::Argc),
        Expr::Binary(op, a, b) => {
            let (a, b) = (emit(*a), emit(*b));
            out.binary(*op, a, b)
        }
        Expr::Resolved(id, args) => {
            let args: Vec<_> = args.iter().copied().map(emit).collect();
            out.call(*id, &args)
        }
        Expr::If(test, yes, no) => {
            let test = emit(*test);
            out.branch(test, |out, taken| {
                expression(module, if taken { *yes } else { *no }, out, element)
            })
        }
        _ => unreachable!("the checker resolves names and removes exit"),
    }
}

#[derive(Clone, Copy)]
enum Source {
    Range(usize),                // exclusive bound
    Items(usize, Option<usize>), // pointer to length followed by signed words
}

impl Ssa {
    pub(super) fn build(&mut self, module: &Module, fun: &Fun) {
        self.begin(fun.arity);
        let result = expression(module, fun.body, self, None);
        let pattern = match module.exprs[fun.body] {
            Expr::Case { mask, fields, .. } => Some((mask, fields)),
            _ => None,
        };
        self.finish(End::Return(id(result)), fun.owned, pattern);
    }

    pub(super) fn finish(&mut self, end: End, owners: u64, pattern: Option<(u8, u8)>) {
        self.current().end = end;
        if owners != 0 {
            owned::insert(self, owners, pattern);
        }
    }

    fn fold(
        &mut self,
        source: Source,
        body: impl FnOnce(&mut Self, usize, usize) -> usize,
    ) -> usize {
        let bound = match source {
            Source::Range(n) => n,
            Source::Items(ptr, None) => self.length(ptr),
            Source::Items(_, Some(n)) => self.num(i64::try_from(n).unwrap()),
        };
        let zero = self.num(0);
        let (header, index) = self.loop_start(bound, zero, zero, None);
        let acc = index + 1;
        let item = match source {
            Source::Items(ptr, _) => self.read(ptr, index),
            Source::Range(_) => index,
        };
        let total = body(self, item, acc);
        self.loop_end(header, index, total, None);
        acc
    }
}
