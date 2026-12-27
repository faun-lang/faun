pub(crate) mod owned;

use super::{Args, Bin, Block, End, Inst, Repr, Ssa, Ty, wide};
use super::{
    check::{BOOL, INT, LAST, U64},
    front::Data,
};

pub(super) fn unpack(out: &mut Ssa, data: Data<'_>) {
    for index in 0..usize::from(data.fields) {
        let id = out.field(0, index, data.field(index));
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

impl Repr {
    #[inline]
    pub(super) fn of(ty: Ty) -> Self {
        use crate::check::*;
        match ty {
            F64 => Self::Double,
            DOUBLES => Self::Doubles,
            DATA | FLAGS | WORDS..=RECORDS | EMPTY | RECORD | TEXT | TEXTS | TRY_WORDS => {
                Self::Pointer
            }
            _ => Self::Word,
        }
    }
}

impl Ssa {
    pub(crate) fn call_args(&self, v: usize) -> Option<(usize, &[usize])> {
        let &(_, Inst::Call(id, args)) = self.code.iter().rev().find(|&&(id, _)| id <= v)? else {
            return None;
        };
        Some((id, args.get(&self.operands)))
    }

    #[inline]
    pub(crate) fn binary(&mut self, op: Bin, a: usize, b: usize, ty: Ty) -> usize {
        self.bind(Inst::Binary(op, id(a), id(b)), ty)
    }
    #[inline]
    pub(crate) fn int(&mut self, n: i64) -> usize {
        self.bind(Inst::Num(n), INT)
    }
    #[inline]
    pub(crate) fn field(&mut self, base: usize, index: usize, ty: Ty) -> usize {
        self.bind(Inst::Field(base, id(index)), ty)
    }
    pub(crate) fn read(&mut self, base: usize, index: usize, ty: Ty) -> usize {
        self.bind(Inst::Read(id(base), id(index)), ty)
    }
    pub(crate) fn store(&mut self, base: usize, index: usize, value: usize) -> usize {
        self.bind(Inst::Store(id(base), id(index), id(value)), U64)
    }

    pub(crate) fn arguments(&mut self, args: impl ExactSizeIterator<Item = usize>) -> Args {
        let at = Args(id(self.operands.len()));
        self.operands.push(args.len());
        self.operands.extend(args);
        at
    }

    pub(crate) fn call(&mut self, id: usize, values: &[usize], ty: Ty) -> usize {
        let args = self.arguments(values.iter().copied());
        self.bind(Inst::Call(id, args), ty)
    }

    pub(crate) fn literal(&mut self, words: impl IntoIterator<Item = i64>, ty: Ty) -> usize {
        let start = id(self.literals.len());
        self.literals.extend(words);
        self.bind(Inst::Literal(start, id(self.literals.len())), ty)
    }

    pub(super) fn begin(&mut self) {
        self.blocks.clear();
        self.code.clear();
        self.operands.clear();
        self.literals.clear();
        self.arity = 0;
        self.copies = false;
        self.loops = 0;
        self.repr.clear();
        self.open.clear();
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
        (a, ty): (usize, Ty),
        b: Option<(usize, Ty)>,
    ) -> (usize, usize) {
        self.loops += 1;
        let header = self.blocks.len();
        self.current().end = edge(header, zero, a, b.map(|b| b.0));
        let index = self.value(INT);
        self.value(ty);
        if let Some((_, ty)) = b {
            self.value(ty);
        }
        self.start(Some(index));
        let test = self.binary(Bin::Lt, index, bound, BOOL);
        self.start(None);
        self.blocks[header].end = End::Branch(test, header + 1, 0);
        (header, index)
    }

    pub(super) fn loop_end(&mut self, header: usize, index: usize, a: usize, b: Option<usize>) {
        let one = self.int(1);
        let next = self.binary(Bin::Add, index, one, INT);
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

    #[inline]
    fn layout(&mut self, value: usize, ty: Ty) -> Repr {
        if ty > LAST {
            self.open.push((id(value), ty));
            Repr::Pending
        } else {
            Repr::of(ty)
        }
    }

    pub(super) fn refine(&mut self, value: usize, ty: Ty) {
        self.repr[value] = self.layout(value, ty);
    }

    #[inline]
    pub(super) fn value(&mut self, ty: Ty) -> usize {
        let value = self.repr.len();
        let repr = self.layout(value, ty);
        self.repr.push(repr);
        value
    }

    #[inline]
    pub(super) fn bind(&mut self, inst: Inst, ty: Ty) -> usize {
        let value = self.value(ty);
        self.code.push((value, inst));
        value
    }

    pub(super) fn branch(
        &mut self,
        test: usize,
        ty: Ty,
        mut arm: impl FnMut(&mut Self, bool) -> usize,
    ) -> usize {
        let yes = self.start(None);
        let a = arm(self, true);
        let no = self.start(None);
        let b = arm(self, false);
        self.join(test, yes, a, no, b, ty)
    }

    pub(super) fn join_pair(
        &mut self,
        test: usize,
        yes: usize,
        a: (usize, usize),
        no: usize,
        b: (usize, usize),
        types: (Ty, Ty),
    ) -> usize {
        let right = self.blocks.len() - 1;
        let result = self.value(types.0);
        self.value(types.1);
        let join = self.start(Some(result));
        self.blocks[yes - 1].end = End::Branch(test, yes, no);
        self.blocks[no - 1].end = End::Pair(join, a.0, a.1);
        self.blocks[right].end = End::Pair(join, b.0, b.1);
        result
    }

    pub(super) fn join(
        &mut self,
        test: usize,
        yes: usize,
        a: usize,
        no: usize,
        b: usize,
        ty: Ty,
    ) -> usize {
        let right = self.blocks.len() - 1;
        let result = self.value(ty);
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
