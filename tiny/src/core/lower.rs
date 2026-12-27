pub(crate) mod owned;

use super::{Args, Bin, Block, End, Inst, Ssa, wide};

pub(super) fn unpack(out: &mut Ssa, fields: u8) {
    for index in 0..usize::from(fields) {
        let id = out.field(0, index);
        debug_assert_eq!(id, out.arity + index);
    }
    out.code.push((usize::MAX, Inst::Recycle(0)));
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
    pub(crate) fn call_args(&self, v: usize) -> Option<(usize, &[usize])> {
        let &(_, Inst::Call(id, args)) = self.code.iter().rev().find(|&&(id, _)| id <= v)? else {
            return None;
        };
        Some((id, args.get(&self.operands)))
    }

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

    pub(super) fn finish(&mut self, end: End) {
        self.current().end = end;
        self.current().code.end = id(self.code.len());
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
