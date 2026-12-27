// A function returning a word list can take its input by value. Other
// functions borrow it. Elide a defensive copy only on a proven final use.
use super::{Arg, Front, Type};
use crate::check::{BOOL, F64, INT, LONGS, U64, WORDS};
use crate::{End, Inst, native::ARG_NAT};

const COPY: usize = ARG_NAT + 23;

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn consumes(&self, id: usize) -> bool {
        let inst = &self.instances[id];
        let [Arg::Data(WORDS..=LONGS), rest @ ..] = &self.args[inst.args.clone()] else {
            return false;
        };
        if !rest
            .iter()
            .all(|a| matches!(a, Arg::Data(INT | U64 | F64 | BOOL)))
        {
            return false;
        }
        let (file, d) = self.definition(inst.def);
        matches!(
            file.signature(d).map(|s| &s.result),
            Some(Type::Data(WORDS..=LONGS) | Type::Pair(WORDS..=LONGS, INT | U64 | BOOL | F64))
        )
    }
    pub(super) fn copy_list(&mut self, v: usize) -> usize {
        self.ssa.bind(Inst::Call(COPY, vec![v]))
    }
    pub(super) fn updates(&mut self, id: usize) {
        for i in 0..self.ssa.blocks.len() {
            for j in (0..self.ssa.blocks[i].code.len()).rev() {
                let (copy, Inst::Call(COPY, args)) = &self.ssa.blocks[i].code[j] else {
                    continue;
                };
                let v = args[0];
                if !self.unique(id, v, i, *copy) {
                    continue;
                }
                let code = &mut self.ssa.blocks[i].code;
                let Inst::Call(_, args) = &mut code[j + 1].1 else {
                    unreachable!()
                };
                args[0] = v;
                code.remove(j);
            }
        }
    }
    fn unique(&self, id: usize, v: usize, block: usize, copy: usize) -> bool {
        use End::*;
        let mut fresh = v == 0 && self.consumes(id);
        let blocks = &self.ssa.blocks;
        let mut live = vec![false; blocks.len()];
        live[block] = true;
        let mut loop_input = false;
        for (i, b) in blocks.iter().enumerate() {
            for (out, inst) in &b.code {
                if *out == v {
                    fresh = match inst {
                        Inst::Literal(xs) => xs.is_empty(),
                        Inst::Call(f, _) => *f >= ARG_NAT || self.consumes(*f),
                        _ => false,
                    };
                }
                let mut used = false;
                inst.inputs(|x| used |= x == v);
                if !used {
                    continue;
                }
                if live[i] && *out > copy {
                    return false;
                }
                if let Inst::Call(f, _) = inst
                    && *f < ARG_NAT
                {
                    let (file, d) = self.definition(self.instances[*f].def);
                    if !matches!(
                        file.signature(d).map(|s| &s.result),
                        Some(Type::Data(INT | U64 | BOOL | F64))
                    ) {
                        return false;
                    }
                }
                if matches!(inst, Inst::Store(_,_,x) if *x==v) {
                    return false;
                }
            }
            match b.end {
                Branch(_, yes, no) if live[i] => {
                    live[yes] = true;
                    live[no] = true;
                }
                Return(x) if live[i] && x == v => return false,
                ReturnPair(x, y) if live[i] && [x, y].contains(&v) => return false,
                Jump(to, _) | Pair(to, ..) | Triple(to, ..) => {
                    let first = blocks[to].param.unwrap();
                    let fields = match b.end {
                        Jump(_, x) => [x, usize::MAX, usize::MAX],
                        Pair(_, x, y) => [x, y, usize::MAX],
                        Triple(_, x, y, z) => [x, y, z],
                        _ => unreachable!(),
                    };
                    if fields.contains(&v) && (live[i] || to <= block) {
                        return false;
                    }
                    if live[i] {
                        if to > i {
                            live[to] = true
                        } else if v < first {
                            return false;
                        }
                    }
                    // A fresh empty accumulator stays unique when fed by a
                    // newly allocated or transferred list on every back edge.
                    if matches!(blocks[to].end, Branch(_, _, _))
                        && let Some(&src) = fields.get(v.wrapping_sub(first))
                    {
                        let Some((_, basis)) = b.code.iter().find(|(out, _)| *out == src) else {
                            return false;
                        };
                        if i < to {
                            loop_input = matches!(basis,Inst::Literal(xs) if xs.is_empty());
                        } else if loop_input
                            && matches!(basis,Inst::Call(f,_) if *f>=ARG_NAT||self.consumes(*f))
                            && fields.iter().filter(|&&x| x == src).count() == 1
                        {
                            fresh = true;
                        }
                    }
                }
                _ => (),
            }
        }
        fresh
    }
}
