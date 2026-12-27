mod fusion;
mod owned;

use super::{Bin, Block, End, Expr, Fun, Inst, Module, Ssa};

pub(crate) fn lower(module: &Module<'_>, fun: &Fun<'_>, barb: bool) -> Ssa {
    let arity = fun.params.len();
    let mut ssa = Ssa {
        arity,
        values: arity,
        blocks: vec![],
    };
    ssa.start(None);
    let result = if barb {
        let mut ir = Barb {
            terms: Vec::with_capacity(8),
            next: arity,
            arity,
        };
        let result = expression(module, fun.body, &mut ir, None);
        ir.terms.push(Term::Return(result, 0));
        if fun.owned != 0 {
            owned::barb(&mut ir, fun.owned, &module.exprs[fun.body]);
        }
        body(&mut ir.terms.into_iter(), &mut ssa)
    } else {
        expression(module, fun.body, &mut ssa, None)
    };
    ssa.current().end = End::Return(result);
    if !barb && fun.owned != 0 {
        owned::ssa(&mut ssa, fun.owned, &module.exprs[fun.body]);
    }
    ssa
}

trait Build: Sized {
    fn arity(&self) -> usize;
    fn fold(
        &mut self,
        source: Source,
        body: impl FnOnce(&mut Self, usize, usize) -> usize,
    ) -> usize;
    fn bind(&mut self, inst: Inst) -> usize;
    fn branch(&mut self, test: usize, arm: impl FnMut(&mut Self, bool) -> usize) -> usize;
}

// Both children are the same recursive result. Any label is parameter zero.
fn twins(child: usize, mask: u8, count: u8, out: &mut impl Build) -> Inst {
    out.bind(Inst::Retain(child));
    let fields = (0..count).map(|i| if mask & (1 << i) == 0 { 0 } else { child });
    Inst::Alloc(fields.collect(), mask)
}

fn unpack(out: &mut impl Build, fields: u8) {
    for index in 0..usize::from(fields) {
        let id = out.bind(Inst::Field(0, index));
        debug_assert_eq!(id, out.arity() + index);
    }
}

fn expression(
    module: &Module<'_>,
    id: usize,
    out: &mut impl Build,
    element: Option<usize>,
) -> usize {
    let mut emit = |id| expression(module, id, out, element);
    let inst = match &module.exprs[id] {
        Expr::Empty => Inst::Num(0),
        Expr::Node(fields, mask) => Inst::Alloc(fields.iter().copied().map(emit).collect(), *mask),
        Expr::Uniform(v, mask, count) => twins(emit(*v), *mask, *count, out),
        Expr::Field(index) => return out.arity() + index,
        Expr::Case {
            empty,
            node,
            fields,
            ..
        } => {
            return out.branch(0, |out, present| {
                if present {
                    unpack(out, *fields);
                }
                expression(module, if present { *node } else { *empty }, out, element)
            });
        }
        Expr::Sum(input) => return fusion::sum(module, *input, out),
        Expr::Element => return element.expect("inside a list callback"),
        Expr::Literal(data) => Inst::Literal(data.clone()),
        Expr::Range(limit) => return emit(*limit),
        Expr::Param(n) => return *n,
        Expr::Num(n) => Inst::Num(*n),
        Expr::Bool(b) => Inst::Num(i64::from(*b)),
        Expr::Argc(_) => Inst::Argc,
        Expr::Binary(op, a, b) => Inst::Binary(*op, emit(*a), emit(*b)),
        Expr::Resolved(id, args) => Inst::Call(*id, args.iter().copied().map(emit).collect()),
        Expr::If(test, yes, no) => {
            let test = emit(*test);
            return out.branch(test, |out, taken| {
                expression(module, if taken { *yes } else { *no }, out, element)
            });
        }
        _ => unreachable!("the checker resolves names and removes exit"),
    };
    out.bind(inst)
}

// A match contains two consecutive bodies, each ending in Return. Each let
// binds the next atom. A match binds its result after both nested bodies.
enum Term {
    Fold(Source),
    Let(Inst),
    Match(usize),
    Return(usize, usize), // result and start of the body
    Effect(Inst),
}

struct Barb {
    terms: Vec<Term>,
    next: usize,
    arity: usize,
}

impl Build for Barb {
    fn arity(&self) -> usize {
        self.arity
    }

    fn fold(
        &mut self,
        source: Source,
        body: impl FnOnce(&mut Self, usize, usize) -> usize,
    ) -> usize {
        let ids = Fold::new(self.next, source);
        self.terms.push(Term::Fold(source));
        self.next = ids.body_start;
        let start = self.terms.len();
        let result = body(self, ids.item, ids.acc);
        self.terms.push(Term::Return(result, start));
        self.next = ids.end(self.next);
        ids.acc
    }

    fn bind(&mut self, inst: Inst) -> usize {
        self.terms.push(Term::Let(inst));
        self.next += 1;
        self.next - 1
    }

    fn branch(&mut self, test: usize, mut arm: impl FnMut(&mut Self, bool) -> usize) -> usize {
        self.terms.push(Term::Match(test));
        for taken in [true, false] {
            let start = self.terms.len();
            let result = arm(self, taken);
            self.terms.push(Term::Return(result, start));
        }
        self.next += 1;
        self.next - 1
    }
}

fn body(terms: &mut impl Iterator<Item = Term>, ssa: &mut Ssa) -> usize {
    loop {
        match terms.next().expect("a Barb body ends in Return") {
            Term::Fold(source) => ssa.fold(source, |out, _, _| body(terms, out)),
            Term::Let(inst) => ssa.bind(inst),
            Term::Match(test) => ssa.branch(test, |out, _| body(terms, out)),
            Term::Return(result, _) => return result,
            Term::Effect(inst) => {
                ssa.current().code.push((usize::MAX, inst));
                continue;
            }
        };
    }
}

#[derive(Clone, Copy)]
enum Source {
    Range(usize),                // exclusive bound
    Items(usize, Option<usize>), // pointer to length followed by signed words
}

// Barb numbers its bindings before lowering. Reserve the same SSA names
// for the loop's zero, two header parameters, comparison and increment.
struct Fold {
    item: usize,
    index: usize,
    acc: usize,
    body_start: usize,
}

impl Fold {
    fn new(start: usize, source: Source) -> Self {
        let load = usize::from(matches!(source, Source::Items(..)));
        let index = start + load + 1;
        Self {
            index,
            acc: index + 1,
            item: if load == 0 { index } else { index + 3 },
            body_start: index + 3 + load,
        }
    }

    const fn end(&self, body_end: usize) -> usize {
        debug_assert!(body_end > self.body_start);
        body_end + 2
    }
}

impl Ssa {
    fn start(&mut self, param: Option<usize>) -> usize {
        self.blocks.push(Block {
            param,
            code: vec![],
            end: End::Return(0),
        });
        self.blocks.len() - 1
    }

    fn current(&mut self) -> &mut Block {
        self.blocks.last_mut().unwrap()
    }
}

impl Build for Ssa {
    fn arity(&self) -> usize {
        self.arity
    }

    fn fold(
        &mut self,
        source: Source,
        body: impl FnOnce(&mut Self, usize, usize) -> usize,
    ) -> usize {
        let ids = Fold::new(self.values, source);
        let bound = match source {
            Source::Range(n) => n,
            Source::Items(ptr, None) => self.bind(Inst::Length(ptr)),
            Source::Items(_, Some(n)) => self.bind(Inst::Num(i64::try_from(n).unwrap())),
        };
        let zero = self.bind(Inst::Num(0));
        let header = self.blocks.len();
        self.current().end = End::Pair(header, zero, zero);
        self.start(Some(ids.index));
        self.values += 2;
        let test = self.bind(Inst::Binary(Bin::Lt, ids.index, bound));
        let work = self.start(None);
        if let Source::Items(ptr, _) = source {
            let item = self.bind(Inst::Read(ptr, ids.index));
            debug_assert_eq!(ids.item, item);
        }
        debug_assert_eq!(self.values, ids.body_start);
        let total = body(self, ids.item, ids.acc);
        let end = ids.end(self.values);
        let one = self.bind(Inst::Num(1));
        let next = self.bind(Inst::Binary(Bin::Add, ids.index, one));
        self.current().end = End::Pair(header, next, total);
        debug_assert_eq!(self.values, end);
        let done = self.start(None);
        self.blocks[header].end = End::Branch(test, work, done);
        ids.acc
    }

    fn bind(&mut self, inst: Inst) -> usize {
        let value = self.values;
        self.values += 1;
        self.current().code.push((value, inst));
        value
    }

    fn branch(&mut self, test: usize, mut arm: impl FnMut(&mut Self, bool) -> usize) -> usize {
        let source = self.blocks.len() - 1;
        let yes = self.start(None);
        let a = arm(self, true);
        let left = self.blocks.len() - 1;
        let no = self.start(None);
        let b = arm(self, false);
        let right = self.blocks.len() - 1;
        let result = self.values;
        self.values += 1;
        let join = self.start(Some(result));
        self.blocks[source].end = End::Branch(test, yes, no);
        self.blocks[left].end = End::Jump(join, a);
        self.blocks[right].end = End::Jump(join, b);
        result
    }
}
