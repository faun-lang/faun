mod fusion;
mod owned;

use super::{Args, Bin, Block, End, Expr, Fun, Inst, Module, Ssa, wide};

pub(crate) fn lower(module: &Module, fun: &Fun) -> Ssa {
    let mut ssa = Ssa::default();
    ssa.build(module, fun);
    ssa
}

// Both children are the same recursive result. Any label is parameter zero.
fn twins(child: usize, mask: u8, count: u8, out: &mut Ssa) -> Inst {
    out.bind(Inst::Retain(child));
    let fields = (0..count).map(|i| if mask & (1 << i) == 0 { 0 } else { child });
    Inst::Alloc(out.arguments(fields), mask)
}

pub(super) fn unpack(out: &mut Ssa, fields: u8) {
    for index in 0..usize::from(fields) {
        let id = out.field(0, index);
        debug_assert_eq!(id, out.arity + index);
    }
    out.code.push((usize::MAX, Inst::Recycle(0)));
}

fn expression(module: &Module, id: usize, out: &mut Ssa, element: Option<usize>) -> usize {
    let mut emit = |id| expression(module, id, out, element);
    let inst = match &module.exprs[id] {
        Expr::Empty => Inst::Num(0),
        Expr::Node(fields, mask) => Inst::Alloc(children(module, fields, out, element), *mask),
        Expr::Uniform(v, mask, count) => twins(emit(*v), *mask, *count, out),
        Expr::Field(index) => return out.arity + index,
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
        Expr::Literal(data) => return out.literal(data.iter().copied()),
        Expr::Range(limit) => return emit(*limit),
        Expr::Param(n) => return *n,
        Expr::Num(n) => Inst::Num(*n),
        Expr::Bool(b) => Inst::Num(i64::from(*b)),
        Expr::Argc => Inst::Argc,
        Expr::Binary(op, a, b) => {
            let a = emit(*a);
            let b = emit(*b);
            return out.binary(*op, a, b);
        }
        Expr::Resolved(id, args) => Inst::Call(*id, children(module, args, out, element)),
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

// Reserve a contiguous run before nested calls append their own operands.
fn children(module: &Module, args: &[usize], out: &mut Ssa, element: Option<usize>) -> Args {
    let run = out.arguments(std::iter::repeat_n(0, args.len()));
    for (i, &id) in args.iter().enumerate() {
        out.operands[run.first() + i] = expression(module, id, out, element);
    }
    run
}

#[derive(Clone, Copy)]
enum Source {
    Range(usize),                // exclusive bound
    Items(usize, Option<usize>), // pointer to length followed by signed words
}

// Each call or constructor points at its operand count followed by the values.
impl Args {
    pub(crate) fn first(self) -> usize {
        wide(self.0) + 1
    }
    pub(crate) fn get(self, operands: &[usize]) -> &[usize] {
        &operands[self.first()..][..operands[wide(self.0)]]
    }
}

fn id(n: usize) -> u32 {
    n.try_into().unwrap()
}

impl Ssa {
    pub(crate) fn binary(&mut self, op: Bin, a: usize, b: usize) -> usize {
        self.bind(Inst::Binary(op, id(a), id(b)))
    }
    pub(crate) fn field(&mut self, base: usize, index: usize) -> usize {
        self.bind(Inst::Field(base, id(index)))
    }
    pub(crate) fn read(&mut self, base: usize, index: usize) -> usize {
        self.bind(Inst::Read(id(base), id(index)))
    }
    pub(crate) fn store(&mut self, base: usize, index: usize, value: usize) -> usize {
        self.bind(Inst::Store(id(base), id(index), id(value)))
    }

    pub(crate) fn arguments(&mut self, args: impl ExactSizeIterator<Item = usize>) -> Args {
        let at = Args(id(self.operands.len()));
        self.operands.push(args.len());
        self.operands.extend(args);
        at
    }

    pub(crate) fn call(&mut self, id: usize, values: &[usize]) -> usize {
        let args = self.arguments(values.iter().copied());
        self.bind(Inst::Call(id, args))
    }

    pub(crate) fn literal(&mut self, words: impl IntoIterator<Item = i64>) -> usize {
        let start = id(self.literals.len());
        self.literals.extend(words);
        self.bind(Inst::Literal(start, id(self.literals.len())))
    }

    pub(super) fn begin(&mut self, arity: usize) {
        self.blocks.clear();
        self.code.clear();
        self.operands.clear();
        self.literals.clear();
        self.arity = arity;
        self.copies = false;
        self.loops = 0;
        self.values = self.arity;
        self.start(None);
    }

    pub(super) fn build(&mut self, module: &Module, fun: &Fun) {
        self.begin(fun.arity);
        let result = expression(module, fun.body, self, None);
        let pattern = match module.exprs[fun.body] {
            Expr::Case { mask, fields, .. } => Some((mask, fields)),
            _ => None,
        };
        self.finish(End::Return(result), fun.owned, pattern);
    }

    pub(super) fn finish(&mut self, end: End, owners: u64, pattern: Option<(u8, u8)>) {
        self.current().end = end;
        self.current().code.end = id(self.code.len());
        if owners != 0 {
            owned::insert(self, owners, pattern);
        }
    }

    pub(super) fn start(&mut self, param: Option<usize>) -> usize {
        let start = id(self.code.len());
        if let Some(prev) = self.blocks.last_mut() {
            prev.code.end = start;
        }
        self.blocks.push(Block {
            param,
            code: start..start,
            end: End::Return(0),
        });
        self.blocks.len() - 1
    }

    fn current(&mut self) -> &mut Block {
        self.blocks.last_mut().unwrap()
    }
    fn fold(
        &mut self,
        source: Source,
        body: impl FnOnce(&mut Self, usize, usize) -> usize,
    ) -> usize {
        let bound = match source {
            Source::Range(n) => n,
            Source::Items(ptr, None) => self.bind(Inst::Length(ptr)),
            Source::Items(_, Some(n)) => self.bind(Inst::Num(i64::try_from(n).unwrap())),
        };
        let zero = self.bind(Inst::Num(0));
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

    pub(super) fn loop_start(
        &mut self,
        bound: usize,
        zero: usize,
        a: usize,
        b: Option<usize>,
    ) -> (usize, usize) {
        self.loops += 1;
        let header = self.blocks.len();
        self.current().end = edge(header, zero, a, b);
        let index = self.values;
        self.start(Some(index));
        self.values += 2 + usize::from(b.is_some());
        let test = self.binary(Bin::Lt, index, bound);
        self.start(None);
        self.blocks[header].end = End::Branch(test, header + 1, 0);
        (header, index)
    }

    pub(super) fn loop_end(&mut self, header: usize, index: usize, a: usize, b: Option<usize>) {
        let one = self.bind(Inst::Num(1));
        let next = self.binary(Bin::Add, index, one);
        self.loop_jump(header, next, a, b);
    }

    pub(super) fn loop_jump(&mut self, header: usize, next: usize, a: usize, b: Option<usize>) {
        self.current().end = edge(header, next, a, b);
        let done = self.start(None);
        let End::Branch(_, _, exit) = &mut self.blocks[header].end else {
            unreachable!()
        };
        *exit = done;
        self.loops -= 1;
    }

    pub(super) fn bind(&mut self, inst: Inst) -> usize {
        let value = self.values;
        self.values += 1;
        self.code.push((value, inst));
        value
    }

    pub(super) fn branch(
        &mut self,
        test: usize,
        mut arm: impl FnMut(&mut Self, bool) -> usize,
    ) -> usize {
        let yes = self.start(None);
        let a = arm(self, true);
        let no = self.start(None);
        let b = arm(self, false);
        self.join(test, yes, a, no, b)
    }

    pub(super) fn join_pair(
        &mut self,
        test: usize,
        yes: usize,
        a: (usize, usize),
        no: usize,
        b: (usize, usize),
    ) -> usize {
        let right = self.blocks.len() - 1;
        let result = self.values;
        self.values += 2;
        let join = self.start(Some(result));
        self.blocks[yes - 1].end = End::Branch(test, yes, no);
        self.blocks[no - 1].end = End::Pair(join, a.0, a.1);
        self.blocks[right].end = End::Pair(join, b.0, b.1);
        result
    }

    pub(super) fn join(&mut self, test: usize, yes: usize, a: usize, no: usize, b: usize) -> usize {
        let right = self.blocks.len() - 1;
        let result = self.values;
        self.values += 1;
        let join = self.start(Some(result));
        self.blocks[yes - 1].end = End::Branch(test, yes, no);
        self.blocks[no - 1].end = End::Jump(join, a);
        self.blocks[right].end = End::Jump(join, b);
        result
    }
}

fn edge(header: usize, index: usize, a: usize, b: Option<usize>) -> End {
    match b {
        Some(b) => End::Triple(header, index, a, b),
        None => End::Pair(header, index, a),
    }
}
