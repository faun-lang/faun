use super::{Block, End, Expr, Fun, Inst, Module, Ssa};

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
        };
        let result = expression(module, fun.body, &mut ir);
        ir.terms.push(Term::Return(result));
        body(&mut ir.terms.into_iter(), &mut ssa)
    } else {
        expression(module, fun.body, &mut ssa)
    };
    ssa.current().end = End::Return(result);
    ssa
}

trait Build: Sized {
    fn bind(&mut self, inst: Inst) -> usize;
    fn branch(&mut self, test: usize, arm: impl FnMut(&mut Self, bool) -> usize) -> usize;
}

fn expression(module: &Module<'_>, id: usize, out: &mut impl Build) -> usize {
    let mut emit = |id| expression(module, id, out);
    let inst = match &module.exprs[id] {
        Expr::Param(n) => return *n,
        Expr::Num(n) => Inst::Num(*n),
        Expr::Bool(b) => Inst::Num(i64::from(*b)),
        Expr::Argc(_) => Inst::Argc,
        Expr::Binary(op, a, b) => Inst::Binary(*op, emit(*a), emit(*b)),
        Expr::Resolved(id, args) => Inst::Call(*id, args.iter().copied().map(emit).collect()),
        Expr::If(test, yes, no) => {
            let test = emit(*test);
            return out.branch(test, |out, taken| {
                expression(module, if taken { *yes } else { *no }, out)
            });
        }
        _ => unreachable!("the checker resolves names and removes exit"),
    };
    out.bind(inst)
}

// A match contains two consecutive bodies, each ending in Return. Each let
// binds the next atom. A match binds its result after both nested bodies.
enum Term {
    Let(Inst),
    Match(usize),
    Return(usize),
}

struct Barb {
    terms: Vec<Term>,
    next: usize,
}

impl Build for Barb {
    fn bind(&mut self, inst: Inst) -> usize {
        self.terms.push(Term::Let(inst));
        self.next += 1;
        self.next - 1
    }

    fn branch(&mut self, test: usize, mut arm: impl FnMut(&mut Self, bool) -> usize) -> usize {
        self.terms.push(Term::Match(test));
        for taken in [true, false] {
            let result = arm(self, taken);
            self.terms.push(Term::Return(result));
        }
        self.next += 1;
        self.next - 1
    }
}

fn body(terms: &mut impl Iterator<Item = Term>, ssa: &mut Ssa) -> usize {
    loop {
        match terms.next().expect("a Barb body ends in Return") {
            Term::Let(inst) => ssa.bind(inst),
            Term::Match(test) => ssa.branch(test, |out, _| body(terms, out)),
            Term::Return(result) => return result,
        };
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
