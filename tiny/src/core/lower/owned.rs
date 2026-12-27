//! Parameters and unpacked fields can have multiple uses. Every other
//! pointer goes straight to a constructor, a call, a join or the caller.

use super::{Barb, End, Expr, Inst, Ssa, Term};

struct Owners {
    all: u128,
    children: u128,
    fields: usize,
}

impl Owners {
    fn new(arity: usize, params: u64, body: &Expr<'_>) -> Self {
        // A case starts the function. Its fields immediately follow the parameters.
        let (children, fields) = match body {
            Expr::Case { mask, fields, .. } => (u128::from(*mask) << arity, usize::from(*fields)),
            _ => (0, 0),
        };
        Self {
            all: u128::from(params) | children,
            children,
            fields,
        }
    }

    // The final use on each path takes the reference. Earlier uses need a copy.
    fn duplicate(&self, live: &mut u128, value: usize) -> bool {
        if value >= 128 {
            return false;
        }
        let bit = (1 << value) & self.all;
        let copy = *live & bit != 0;
        *live |= bit;
        copy
    }

    fn arguments<T: Operation>(&self, code: &mut Vec<T>, at: usize, live: &mut u128) {
        let args = match code[at].instruction() {
            Inst::Alloc(args, _) | Inst::Call(_, args) => args,
            _ => return,
        };
        let mut copies = Vec::new();
        for &value in args {
            if self.duplicate(live, value) {
                copies.push(T::effect(Inst::Retain(value)));
            }
        }
        if !copies.is_empty() {
            code.splice(at..at, copies);
        }
    }

    // Recycling transfers the node's references to its fields.
    fn unpack<T: Operation>(&self, code: &mut Vec<T>, start: usize, live: &mut u128) {
        let at = start + self.fields;
        release(code, at, self.children & !*live);
        code.insert(at, T::effect(Inst::Recycle(0)));
        if self.duplicate(live, 0) {
            code.insert(at, T::effect(Inst::Retain(0)));
        }
        *live &= !self.children;
    }
}

pub(super) fn ssa(ssa: &mut Ssa, params: u64, body: &Expr<'_>) {
    let owners = Owners::new(ssa.arity, params, body);
    let mut live = vec![0; ssa.blocks.len()];
    for i in (0..ssa.blocks.len()).rev() {
        let mut needed = match ssa.blocks[i].end {
            End::Branch(_, yes, no) => {
                release(&mut ssa.blocks[yes].code, 0, live[no] & !live[yes]);
                let null = u128::from(i == 0 && owners.fields != 0);
                release(&mut ssa.blocks[no].code, 0, live[yes] & !live[no] & !null);
                live[yes] | live[no]
            }
            End::Return(_) => 0,
            End::Jump(next, _) => live[next],
            End::Pair(header, ..) => {
                // A fold cannot capture owners. Both edges into its header
                // carry the owners needed after the loop.
                let End::Branch(_, _, done) = ssa.blocks[header].end else {
                    unreachable!()
                };
                live[done]
            }
        };
        let block = &mut ssa.blocks[i];
        if let End::Return(v) | End::Jump(_, v) = block.end
            && owners.duplicate(&mut needed, v)
        {
            block.code.push((usize::MAX, Inst::Retain(v)));
        }
        for at in (0..block.code.len()).rev() {
            owners.arguments(&mut block.code, at, &mut needed);
        }
        if i == 1 && owners.fields != 0 {
            owners.unpack(&mut block.code, 0, &mut needed);
        }
        live[i] = needed;
    }
    release(&mut ssa.blocks[0].code, 0, u128::from(params) & !live[0]);
}

pub(super) fn barb(ir: &mut Barb, params: u64, body: &Expr<'_>) {
    let owners = Owners::new(ir.arity, params, body);
    let end = ir.terms.len() - 1;
    let (_, live) = owners.walk(&mut ir.terms, end, 0);
    release(&mut ir.terms, 0, u128::from(params) & !live);
}

impl Owners {
    // Walk both arms with the same continuation. A Return gives its body's
    // original start, which stays valid as we insert effects from right to left.
    fn walk(&self, terms: &mut Vec<Term>, end: usize, mut live: u128) -> (usize, u128) {
        let Term::Return(value, start) = terms[end] else {
            unreachable!()
        };
        if self.duplicate(&mut live, value) {
            terms.insert(end, Term::Effect(Inst::Retain(value)));
        }
        let mut i = end;
        while i > start {
            i -= 1;
            match terms[i] {
                Term::Let(_) => self.arguments(terms, i, &mut live),
                Term::Return(_, arm) if matches!(terms[arm - 1], Term::Fold(_)) => i = arm - 1,
                Term::Return(..) => {
                    let (right, no) = self.walk(terms, i, live);
                    let before = terms.len();
                    let (left, yes) = self.walk(terms, right - 1, live);
                    let shifted = right + (terms.len() - before);
                    i = left - 1;
                    debug_assert!(matches!(terms[i], Term::Match(_)));
                    let null = u128::from(i == 0 && self.fields != 0);
                    release(terms, shifted, yes & !no & !null);
                    release(terms, left, no & !yes);
                    live = yes | no;
                }
                _ => unreachable!("nested bodies end in Return"),
            }
        }
        if start == 1 && self.fields != 0 {
            self.unpack(terms, start, &mut live);
        }
        (start, live)
    }
}

trait Operation {
    fn effect(inst: Inst) -> Self;
    fn instruction(&self) -> &Inst;
}

impl Operation for (usize, Inst) {
    fn effect(inst: Inst) -> Self {
        (usize::MAX, inst)
    }
    fn instruction(&self) -> &Inst {
        &self.1
    }
}

impl Operation for Term {
    fn effect(inst: Inst) -> Self {
        Self::Effect(inst)
    }
    fn instruction(&self) -> &Inst {
        let Self::Let(inst) = self else {
            unreachable!()
        };
        inst
    }
}

fn release<T: Operation>(code: &mut Vec<T>, at: usize, mut dead: u128) {
    while dead != 0 {
        let value = usize::try_from(dead.trailing_zeros()).unwrap();
        code.insert(at, T::effect(Inst::Release(value)));
        dead &= dead - 1;
    }
}
