//! Build a list from its start instead of putting items before a recursive result.
//!
//! In `f([x, *rest]) -> [x * 2, *f(rest)]` every call waits for the next one.
//! The body moves to a second function, which also takes the items so far. It
//! appends `x * 2` and then calls itself, so the call can become a jump. `f`
//! passes it an empty list, so its callers don't change.

use super::{Builder, End, Host, Inst, U64, Val, narrow};
use crate::{
    check::Types,
    ssa::{BlockId, FunId},
};

/// Where the result goes in front of something.
enum Front {
    /// The list that `Cons` makes.
    Item(Val),
    List(Val),
}

/// The recursive call that a result comes from.
struct Source {
    /// Every list from the result back to the call.
    made: Vec<Val>,
    /// What goes before the call, starting with the first item.
    front: Vec<Front>,
}

/// A block that ends with the function's result.
struct Exit {
    block: usize,
    result: Val,
    source: Option<Source>,
}

impl Builder {
    /// Move the body to `collector` if a call to `this` only gets items before
    /// its result. Return the function that calls it.
    pub(crate) fn collect(
        &mut self,
        this: FunId,
        collector: FunId,
        types: &mut Types,
    ) -> Option<Self> {
        let exits = self.exits(this)?;
        let ty = self.ty(exits[0].result);
        let arity = self.ssa.arity();
        let caller = self.caller(collector, 0, Some(ty));
        let values = self.ssa.repr.len();
        let list = self.value(ty);
        let mut exits = exits.into_iter().peekable();
        for i in 0..self.ssa.blocks.len() {
            let range = self.ssa.blocks[i].range();
            let first = narrow(self.ssa.code.len());
            let exit = exits.next_if(|e| e.block == i);
            for at in range.clone() {
                let (v, inst) = self.ssa.code[at];
                if exit.as_ref().is_none_or(|e| !e.replaces(v, inst)) {
                    self.emit(v, inst);
                }
            }
            if let Some(exit) = exit {
                let result = self.leave(&exit, collector, list, range, types);
                let args = self.arguments([result]);
                let end = &mut self.ssa.blocks[i].end;
                *end = match *end {
                    End::Jump(to, _) => End::Jump(to, args),
                    _ => End::Return(args),
                };
            }
            self.ssa.blocks[i].code = first..narrow(self.ssa.code.len());
        }
        self.add_parameters(arity, values, 1);
        Some(caller)
    }

    /// The blocks that end with the result, if any gets items before a call.
    fn exits(&self, this: FunId) -> Option<Vec<Exit>> {
        let ssa = &self.ssa;
        let mut exits = vec![];
        for (block, b) in ssa.blocks.iter().enumerate() {
            let (End::Return(args) | End::Jump(_, args)) = b.end else {
                continue;
            };
            let leaves = !matches!(b.end, End::Jump(to, _) if !self.returns(to));
            if leaves && !self.returns(BlockId::new(block)) {
                let &[result] = ssa.args(args) else {
                    return None;
                };
                let source = self.source(&ssa.code[b.range()], this, result);
                exits.push(Exit {
                    block,
                    result,
                    source,
                });
            }
        }
        let collects = |e: &Exit| e.source.as_ref().is_some_and(|s| !s.front.is_empty());
        exits.iter().any(collects).then_some(exits)
    }

    /// Whether a block only returns its parameter.
    fn returns(&self, mut to: BlockId) -> bool {
        loop {
            let block = &self.ssa.blocks[to.index()];
            if !self.ssa.forwards(block) || block.params.len() != 1 {
                return false;
            }
            match block.end {
                End::Jump(next, _) if next > to => to = next,
                End::Return(_) => return true,
                _ => return false,
            }
        }
    }

    /// Follow a result back to a call to the function itself.
    fn source(&self, code: &[(Val, Inst)], this: FunId, result: Val) -> Option<Source> {
        let (mut front, mut made) = (vec![], vec![result]);
        for (at, &(v, inst)) in code.iter().enumerate().rev() {
            let next = *made.last().unwrap();
            if v == next {
                let next = match inst {
                    Inst::Call(to, _) if to == this => {
                        let after = &code[at + 1..];
                        return self
                            .apart(after, &made, &front)
                            .then_some(Source { made, front });
                    }
                    Inst::Host(Host::Cons, args) => {
                        front.push(Front::Item(v));
                        self.ssa.args(args)[0]
                    }
                    Inst::Host(Host::Concat, args) => {
                        let args = self.ssa.args(args);
                        front.push(Front::List(args[0]));
                        args[1]
                    }
                    _ => return None,
                };
                made.push(next);
                continue;
            }
            if !moves(inst) {
                return None;
            }
        }
        None
    }

    /// Whether the code after a call can run before it. Only the lists in `made`
    /// can depend on the call.
    fn apart(&self, code: &[(Val, Inst)], made: &[Val], front: &[Front]) -> bool {
        let used = |f: &Front| matches!(f, Front::List(v) if made.contains(v));
        !front.iter().any(used)
            && code.iter().all(|&(v, inst)| {
                let mut free = true;
                let mut read = |x| free &= !made.contains(&x);
                if let Inst::Store(_, _, x, _) = inst {
                    read(x);
                } else if !made.contains(&v) {
                    inst.inputs(&self.ssa.operands, read);
                }
                free
            })
    }

    /// The result of a block, after the items in `list`.
    fn leave(
        &mut self,
        exit: &Exit,
        collector: FunId,
        mut list: Val,
        code: std::ops::Range<usize>,
        types: &mut Types,
    ) -> Val {
        let ty = self.ty(list);
        let Some(source) = &exit.source else {
            let made = self.ssa.code.iter().find(|c| c.0 == exit.result);
            if matches!(made, Some((_, Inst::Literal(from, to))) if from == to) {
                return list;
            }
            return self.host(Host::Concat, &[list, exit.result], ty);
        };
        let layout = types.layout(ty);
        let words = crate::check::item(layout).and_then(|t| types.width(t));
        for front in &source.front {
            let made = match *front {
                Front::List(first) => {
                    list = self.host(Host::Concat, &[list, first], ty);
                    continue;
                }
                Front::Item(made) => made,
            };
            let end = self.bind(Inst::Length(list), U64);
            list = self.host(Host::Append, &[list, end], ty);
            let first = self.first_word(end, words.unwrap_or(1));
            for at in code.clone() {
                if let (_, Inst::Store(to, _, x, field)) = self.ssa.code[at]
                    && to == made
                {
                    self.store_field(list, first, field, x);
                }
            }
        }
        let call = source.made.last();
        let at = code
            .into_iter()
            .find(|&at| Some(&self.ssa.code[at].0) == call);
        let (_, Inst::Call(_, args)) = self.ssa.code[at.unwrap()] else {
            unreachable!()
        };
        let mut values = self.ssa.args(args).to_vec();
        values.push(list);
        let args = self.arguments(values);
        self.bind(Inst::Call(collector, args), ty)
    }
}

/// Whether an instruction can run before a call that comes first.
const fn moves(inst: Inst) -> bool {
    matches!(
        inst,
        Inst::Num(_)
            | Inst::Binary(..)
            | Inst::Length(_)
            | Inst::Store(..)
            | Inst::Host(Host::Array, _)
            | Inst::Read(..)
            | Inst::Field(..)
            | Inst::Record(_)
            | Inst::Literal(..)
            | Inst::Numeral(..)
            | Inst::Global(_)
    )
}

impl Exit {
    /// Whether the items so far make an instruction unnecessary.
    fn replaces(&self, v: Val, inst: Inst) -> bool {
        self.source.as_ref().is_some_and(|Source { made, .. }| {
            made.contains(&v) || matches!(inst, Inst::Store(list, ..) if made.contains(&list))
        })
    }
}
