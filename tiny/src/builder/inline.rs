//! Copy a small function to where it's called. It has no loops and returns from
//! its last block, so its blocks can follow the current one in order.

use super::{Args, Block, BlockId, Builder, End, Host, Inst, Repr, Ssa, Val, narrow, wide};

/// The most blocks and instructions in such a function, except numbers.
const SMALL: usize = 8;

/// Small functions in shared arrays, so that keeping one allocates nothing.
#[derive(Default)]
pub(crate) struct Bodies {
    all: Ssa,
    /// Where each function ends in every array.
    ends: Vec<[usize; 5]>,
}

#[derive(Clone, Copy)]
pub(crate) struct Body<'a> {
    repr: &'a [Repr],
    blocks: &'a [Block],
    code: &'a [(Val, Inst)],
    operands: &'a [Val],
    literals: &'a [i64],
}

impl Bodies {
    pub(crate) fn push(&mut self, f: &Ssa) {
        let all = &mut self.all;
        if self.ends.is_empty() {
            all.code.reserve(64);
            all.repr.reserve(128);
            all.operands.reserve(64);
            all.blocks.reserve(32);
            self.ends.push([0; 5]);
        }
        all.repr.extend_from_slice(&f.repr);
        all.blocks.extend_from_slice(&f.blocks);
        all.code.extend_from_slice(&f.code);
        all.operands.extend_from_slice(&f.operands);
        all.literals.extend_from_slice(&f.literals);
        self.ends.push([
            all.repr.len(),
            all.blocks.len(),
            all.code.len(),
            all.operands.len(),
            all.literals.len(),
        ]);
    }

    pub(crate) const fn len(&self) -> usize {
        self.ends.len()
    }

    /// The function that was last when there were this many ends.
    pub(crate) fn get(&self, n: usize) -> Body<'_> {
        let all = &self.all;
        let (from, to) = (self.ends[n - 2], self.ends[n - 1]);
        Body {
            repr: &all.repr[from[0]..to[0]],
            blocks: &all.blocks[from[1]..to[1]],
            code: &all.code[from[2]..to[2]],
            operands: &all.operands[from[3]..to[3]],
            literals: &all.literals[from[4]..to[4]],
        }
    }
}

impl Body<'_> {
    /// The function on its own.
    pub(crate) fn ssa(self) -> Ssa {
        Ssa {
            repr: self.repr.to_vec(),
            blocks: self.blocks.to_vec(),
            code: self.code.to_vec(),
            operands: self.operands.to_vec(),
            literals: self.literals.to_vec(),
            constant: false,
        }
    }

    fn args(&self, args: Args) -> &[Val] {
        &self.operands[args.range()]
    }
}

impl Builder {
    /// Whether the finished function is small and has no loops.
    pub(crate) fn small(&self) -> bool {
        let Ssa { blocks, code, .. } = &self.ssa;
        let counted = |c: &&(Val, Inst)| !matches!(c.1, Inst::Num(_));
        let back = |(i, b): (usize, &Block)| matches!(b.end, End::Jump(to, _) if to.index() <= i);
        !self.ssa.constant
            && code.len() <= 2 * SMALL
            && code.iter().filter(counted).count() + blocks.len() <= SMALL
            && !blocks.iter().enumerate().any(back)
    }

    /// Add the body of a function that takes `args`. Return its results.
    /// `names` is storage for what its values are called here.
    pub(crate) fn inline(&mut self, f: Body<'_>, args: &[Val], names: &mut Vec<Val>) -> [Val; 3] {
        debug_assert_eq!(wide(f.blocks[0].params.end), args.len());
        let first = self.ssa.repr.len();
        names.clear();
        names.extend_from_slice(args);
        names.extend((first..first + f.repr.len() - args.len()).map(Val::new));
        self.ssa.repr.extend_from_slice(&f.repr[args.len()..]);
        self.ssa.code.reserve(f.code.len());
        let literals = narrow(self.ssa.literals.len());
        self.ssa.literals.extend_from_slice(f.literals);
        let base = self.block().index();
        let place = |to: BlockId| BlockId::new(base + to.index());
        // Every value after the arguments moves by the same distance.
        let moved = |p: u32| p + narrow(first) - narrow(args.len());
        for (i, block) in f.blocks.iter().enumerate() {
            if i != 0 {
                self.start();
                if !block.params.is_empty() {
                    self.current().params = moved(block.params.start)..moved(block.params.end);
                }
            }
            for &(v, inst) in &f.code[block.range()] {
                self.copy(f, names, literals, (v, inst));
            }
            self.current().end = match block.end {
                End::Return(args) => {
                    let mut results = [Val::NONE; 3];
                    for (to, &v) in results.iter_mut().zip(f.args(args)) {
                        *to = names[v.index()];
                    }
                    return results;
                }
                End::Jump(to, args) => End::Jump(place(to), self.renamed(f, names, args)),
                End::Branch(test, yes, no) => {
                    End::Branch(names[test.index()], place(yes), place(no))
                }
            };
        }
        unreachable!("the last block returns")
    }

    fn renamed(&mut self, f: Body<'_>, names: &[Val], args: Args) -> Args {
        self.arguments(f.args(args).iter().map(|v| names[v.index()]))
    }

    #[inline]
    fn copy(&mut self, f: Body<'_>, names: &mut [Val], literals: u32, (v, inst): (Val, Inst)) {
        let name = |v: Val| names[v.index()];
        let inst = match inst {
            Inst::Binary(op, a, b) => Inst::Binary(op, name(a), name(b)),
            Inst::Read(a, b) => Inst::Read(name(a), name(b)),
            Inst::Length(a) => Inst::Length(name(a)),
            Inst::Field(base, i) => {
                if let Some(fields) = self.fields(name(base))
                    && let Some(&x) = self.ssa.args(fields).get(wide(i))
                    && self.reads_as(x, f.repr[v.index()])
                {
                    names[v.index()] = x;
                    return;
                }
                self.require(name(base));
                Inst::Field(name(base), i)
            }
            Inst::Store(to, at, x) => {
                self.require(name(x));
                Inst::Store(name(to), name(at), name(x))
            }
            Inst::Record(args, _) => {
                let fields = self.ssa.arguments(f.args(args).iter().map(|&v| name(v)));
                self.place_record(name(v), fields);
                return;
            }
            Inst::Call(to, args) => Inst::Call(to, self.renamed(f, names, args)),
            Inst::Host(op, args) => {
                self.suffixes |= op == Host::Suffix;
                Inst::Host(op, self.renamed(f, names, args))
            }
            Inst::Literal(start, end) => Inst::Literal(start + literals, end + literals),
            Inst::Numeral(start, end) => Inst::Numeral(start + literals, end + literals),
            Inst::Num(_) | Inst::Argc | Inst::Global(_) | Inst::Second | Inst::Third => inst,
        };
        self.emit(names.get(v.index()).copied().unwrap_or(v), inst);
    }

    /// Whether a known field has the type that a function reads. In an arm for
    /// another constructor it can have any type.
    fn reads_as(&self, field: Val, repr: Repr) -> bool {
        let integer = |r: Repr| r.exact() || r.wraps() || r == Repr::NUMERAL || r == Repr::PENDING;
        let known = self.ssa.repr[field.index()];
        known == repr || integer(known) && integer(repr)
    }
}
