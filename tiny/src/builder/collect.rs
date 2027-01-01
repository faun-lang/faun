//! Build a list from its start instead of putting items before a recursive result.
//!
//! In `f([x, *rest]) -> [x * 2, *f(rest)]` every call waits for the next one.
//! The body moves to a second function, which also takes the items so far. It
//! appends `x * 2` and then calls itself, so the call can become a jump. `f`
//! passes it an empty list, so its callers don't change.

use super::{Builder, End, Host, Inst, Ty, U64, Val, narrow};
use crate::{
    check::Types,
    ssa::{Bin, BlockId, FunId},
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

/// A result that gets the same number of items at every step, until a list ends.
struct Room {
    /// The lists that the function walks.
    lists: Vec<Val>,
    /// The position in each of them, which starts at zero.
    start: Val,
    items: u8,
}

/// A block that ends with the function's result.
struct Exit {
    block: usize,
    result: Val,
    source: Option<Source>,
}

impl Builder {
    /// Move the body to `collector` if a call to `this` only gets items before
    /// its result. Return the function that calls it. The last `starts` parameters
    /// are positions in lists, and each is zero at first.
    pub(crate) fn collect(
        &mut self,
        this: FunId,
        collector: FunId,
        starts: usize,
        types: &mut Types,
    ) -> Option<Self> {
        let exits = self.exits(this)?;
        let ty = self.ty(exits[0].result);
        let arity = self.ssa.arity();
        let room = self.room(this, starts, &exits);
        let caller = self.calls(collector, |caller, args| {
            let list = match &room {
                Some(room) => caller.make(room, args, ty),
                None => caller.literal([], ty),
            };
            args.push(list);
        });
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
                // An index from another block doesn't count here.
                self.word = None;
                let result = self.leave((&exit, room.as_ref()), collector, list, range, types);
                let args = self.arguments([result]);
                let end = &mut self.ssa.blocks[i].end;
                *end = match *end {
                    End::Jump(to, _) => End::Jump(to, args),
                    _ => End::Return(args),
                };
            }
            self.ssa.blocks[i].code = first..narrow(self.ssa.code.len());
        }
        self.add_parameters(arity, &[values]);
        Some(caller)
    }

    /// Find out how many items the result gets, if the only other results are empty
    /// lists where one of the lists ends.
    fn room(&self, this: FunId, starts: usize, exits: &[Exit]) -> Option<Room> {
        let calls = exits.iter().filter_map(|e| e.source.as_ref());
        let items = calls.clone().next()?.front.len();
        let fills = |s: &Source| {
            s.front.len() == items && s.front.iter().all(|f| matches!(f, Front::Item(_)))
        };
        if starts == 0 || !calls.clone().all(fills) {
            return None;
        }
        let (lists, start) = self.ends(exits)?;
        let fixed = self.ssa.arity() - starts;
        if start.index() < fixed || lists.iter().any(|l| l.index() >= fixed) {
            return None;
        }
        // Every call to the function moves one item along each list.
        let (mut count, mut moves) = (0, true);
        for &(_, inst) in self
            .ssa
            .blocks
            .iter()
            .flat_map(|b| &self.ssa.code[b.range()])
        {
            if let Inst::Call(to, args) = inst
                && to == this
            {
                let args = self.ssa.args(args);
                moves &= self.moved(args[start.index()], start) == Some(1)
                    && lists.iter().all(|&l| args[l.index()] == l);
                count += 1;
            }
        }
        let items = u8::try_from(items).ok()?;
        (moves && count == calls.count()).then_some(Room {
            lists,
            start,
            items,
        })
    }

    /// The lists that the function tests for an end before anything else, and the
    /// position in all of them, if every result without a call is from there.
    fn ends(&self, exits: &[Exit]) -> Option<(Vec<Val>, Val)> {
        let blocks = &self.ssa.blocks;
        let mut ends = vec![false; blocks.len()];
        let (mut lists, mut start, mut at) = (vec![], None, 0);
        while let Some((list, from, mut end, next)) = self.end(at)
            && *start.get_or_insert(from) == from
            && next.index() > at
        {
            ends[at] = true;
            ends[end.index()] = true;
            while let End::Jump(to, _) = blocks[end.index()].end
                && to > end
                && !self.returns(to)
            {
                end = to;
                ends[end.index()] = true;
            }
            let exit = exits.iter().find(|e| e.block == end.index())?;
            if exit.source.is_some() || !self.is_empty(exit.result) {
                return None;
            }
            lists.push(list);
            at = next.index();
        }
        let mut others = (0..blocks.len()).filter(|&i| !ends[i]);
        let start = start.filter(|v| v.index() < self.ssa.arity())?;
        others
            .all(|i| {
                let (mut end, mut apart) = (blocks[i].end, true);
                end.each_target(|to| apart &= !ends[to.index()]);
                apart && exits.iter().all(|e| e.block != i || e.source.is_some())
            })
            .then_some((lists, start))
    }

    /// Whether a block tests if a list ends at a position. Return both, where the
    /// block goes then, and where it goes otherwise.
    fn end(&self, block: usize) -> Option<(Val, Val, BlockId, BlockId)> {
        let (op, length, start, yes, no) = self.ssa.blocks[block].test(&self.ssa.code)?;
        let Inst::Length(list) = self.made(length)? else {
            return None;
        };
        let (end, next) = match op {
            Bin::Eq => (yes, no),
            Bin::Ne => (no, yes),
            _ => return None,
        };
        Some((list, start, end, next))
    }

    fn is_empty(&self, v: Val) -> bool {
        matches!(self.made(v), Some(Inst::Literal(from, to)) if from == to)
    }

    fn items_before(&mut self, steps: Val, items: u8) -> Val {
        if items == 1 {
            return steps;
        }
        let count = self.int(i64::from(items));
        self.bind(Inst::Binary(Bin::Mul, steps, count), crate::check::NUM)
    }

    /// The list that the calls fill.
    fn make(&mut self, room: &Room, args: &[Val], ty: Ty) -> Val {
        let mut size = Val::NONE;
        for list in &room.lists {
            let length = self.bind(Inst::Length(args[list.index()]), U64);
            size = if size == Val::NONE {
                length
            } else {
                self.binary(Bin::Min, size, length, U64)
            };
        }
        let size = self.items_before(size, room.items);
        self.host(Host::Array, &[size], ty)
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

    /// Where the next item goes in `list`, after the first `i` of this step.
    fn place(&mut self, list: &mut Val, room: Option<&Room>, i: usize) -> Val {
        let Some(room) = room else {
            let end = self.bind(Inst::Length(*list), U64);
            *list = self.host(Host::Append, &[*list, end], self.ty(*list));
            return end;
        };
        let first = self.items_before(room.start, room.items);
        if i == 0 {
            return first;
        }
        let i = self.int(i64::from(narrow(i)));
        self.bind(Inst::Binary(Bin::Add, first, i), U64)
    }

    /// The result of a block, after the items in `list`.
    fn leave(
        &mut self,
        (exit, room): (&Exit, Option<&Room>),
        collector: FunId,
        mut list: Val,
        code: std::ops::Range<usize>,
        types: &mut Types,
    ) -> Val {
        let ty = self.ty(list);
        let Some(source) = &exit.source else {
            if self.is_empty(exit.result) {
                return list;
            }
            return self.host(Host::Concat, &[list, exit.result], ty);
        };
        let layout = types.layout(ty);
        let words = crate::check::item(layout).and_then(|t| types.width(t));
        for (i, front) in source.front.iter().enumerate() {
            let made = match *front {
                Front::List(first) => {
                    list = self.host(Host::Concat, &[list, first], ty);
                    continue;
                }
                Front::Item(made) => made,
            };
            let end = self.place(&mut list, room, i);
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
            | Inst::Words(..)
            | Inst::Binary(..)
            | Inst::Length(_)
            | Inst::Store(..)
            | Inst::Host(Host::Array | Host::Append | Host::Concat, _)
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

#[test]
fn fill_a_list_of_known_length() {
    let appends = |clauses: &str| {
        let text = format!(
            "{clauses}\nmain!(h) -> h.exit!(U8.wrap(f(List.range(3).map(|i| i * 2), [4, h.args!().size()]).size()))"
        );
        let program = crate::verify::build("main.fn", &text).unwrap();
        let mut code = program.functions.values().flat_map(|f| &f.code);
        code.any(|c| matches!(c.1, Inst::Host(Host::Append, _)))
    };
    for fills in [
        "f([x, *xs], ys) -> [x + 1, *f(xs, ys)]\nf([], _) -> []",
        "f([x, *xs], [y, *ys]) -> [x, x + y, *f(xs, ys)]\nf(_, _) -> []",
        "f(xs, ys) -> ys is ([y, *rest] then [if y > 2 then y else 1, *f(xs, rest)] _ then [])",
    ] {
        assert!(!appends(fills), "{fills}");
    }
    for grows in [
        "f([x, *xs], ys) -> if x > 2 then [x, *f(xs, ys)] else f(xs, ys)\nf([], _) -> []",
        "f([x, *xs], ys) -> if x > 2 then [] else [x, *f(xs, ys)]\nf([], _) -> []",
        "f([x, *xs], ys) -> [x + f(xs, ys).size(), *f(xs, ys)]\nf([], _) -> []",
    ] {
        assert!(appends(grows), "{grows}");
    }
}
