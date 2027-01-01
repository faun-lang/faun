//! When a recursive result only goes into a field of the record that the caller
//! returns, make the record first and let the callee fill in the field.
//!
//! In `merge(...) -> Link(x, merge(...))` the call then comes last, so it can
//! jump. Each step passes the address of the field that the next one fills.
use super::{Body, Function, Functions, State, Writer, results_after};
use crate::{
    Emitter,
    ssa::{
        Args, Bin, Block, BlockId, End, FunId, Inst, REGISTER_ARGUMENTS, RESULTS, Repr, Tagged,
        Val, narrow,
    },
};

/// A recursive call at the end of a block, and what happens to its results.
struct Site {
    /// Where the call is in the code of the function.
    at: usize,
    /// The record and the field that take a result, unless all go to the caller.
    hole: Option<(Val, u32)>,
}

/// The function that fills a field, and the result that it stores there.
#[derive(Clone, Copy)]
struct Filler {
    tagged: Tagged,
    id: FunId,
    result: usize,
}

impl Body<'_> {
    /// What a jump makes the function return, if nothing else happens on the way.
    fn returned(self, mut end: End) -> Option<[Val; RESULTS]> {
        let mut values = [Val::NONE; RESULTS];
        let mut last = None::<BlockId>;
        loop {
            let (End::Jump(_, args) | End::Return(args)) = end else {
                return None;
            };
            let mut next = [Val::NONE; RESULTS];
            for (i, &x) in self.args(args).iter().enumerate() {
                *next.get_mut(i)? = match last {
                    None => x,
                    Some(b) => {
                        let mut params = self.blocks[b.index()].params();
                        values[params.position(|p| p == x)?]
                    }
                };
            }
            values = next;
            let End::Jump(to, _) = end else {
                return Some(values);
            };
            let block = &self.blocks[to.index()];
            if self.code[block.range()]
                .iter()
                .any(|c| !matches!(c.1, Inst::Num(_)))
                || last.is_some_and(|b| b >= to)
            {
                return None;
            }
            (last, end) = (Some(to), block.end);
        }
    }

    /// Look for a call to `id` that the rest of this block doesn't depend on, except
    /// for one result in a new record. Return which result that is, too.
    fn site(self, id: usize, block: usize) -> Option<(Site, usize)> {
        let block = &self.blocks[block];
        let range = block.range();
        let calls = |c: &(Val, Inst)| matches!(c.1, Inst::Call(to, _) if to.index() == id);
        let at = range.start + self.code[range.clone()].iter().rposition(calls)?;
        let v = self.code[at].0;
        let more = results_after(&self.code[at + 1..range.end]);
        let returned = self.returned(block.end)?;
        let mut holes = (0..=more).filter(|&i| returned[i] != v + i);
        let Some(result) = holes.next() else {
            return (at + more + 1 == range.end).then_some((Site { at, hole: None }, usize::MAX));
        };
        if holes.next().is_some() || !self.repr[v.index() + result].owned().pointer() {
            return None;
        }
        let mut inner = v + result;
        let mut hole = None;
        for &(x, inst) in &self.code[at + more + 1..range.end] {
            let mut reads = 0;
            inst.inputs(self.operands, |y| {
                reads += usize::from(y == inner || (v..=v + more).contains(&y));
            });
            match inst {
                Inst::Record(args) if reads == 1 => {
                    let field = self.args(args).iter().position(|&y| y == inner)?;
                    hole = hole.or_else(|| Some((x, narrow(field))));
                    inner = x;
                }
                Inst::Record(_)
                | Inst::Num(_)
                | Inst::Literal(..)
                | Inst::Field(..)
                | Inst::Read(..)
                | Inst::Length(_)
                | Inst::Binary(..)
                    if reads == 0 => {}
                _ => return None,
            }
        }
        // The other results of the call and the record go only to the caller.
        let once = returned.iter().filter(|&&x| x == inner).count() == 1;
        (once && returned[result] == inner && hole.is_some()).then_some((Site { at, hole }, result))
    }

    /// Where each block goes and where the filler returns. A join that only calls
    /// led to is left out, since those now return directly.
    fn places(self, sites: &[Option<Site>], inside: bool) -> (Vec<BlockId>, BlockId) {
        let mut reached = vec![false; self.blocks.len()];
        let mut places = vec![BlockId::default(); self.blocks.len()];
        reached[0] = true;
        let mut next = 0;
        for (i, block) in self.blocks.iter().enumerate() {
            if reached[i] {
                places[i] = BlockId::new(next);
                next += 1;
                if !inside || sites[i].is_none() {
                    let mut end = block.end;
                    end.each_target(|to| reached[to.index()] = true);
                }
            }
        }
        (places, BlockId::new(next))
    }
}

impl Functions {
    /// Emit the function that fills a field, and call it from the one just written.
    pub(super) fn fill_holes(&mut self, id: usize, body: u32, emitter: &mut dyn Emitter) {
        let f = self.table[id];
        if !f.recursive || f.framed || self.out.ssa.arity() >= REGISTER_ARGUMENTS {
            return;
        }
        let old = Body::of(&self.out.ssa);
        let mut sites = vec![];
        let mut result = usize::MAX;
        for i in 0..old.blocks.len() {
            let site = old
                .site(id, i)
                .filter(|s| s.1 == usize::MAX || result == usize::MAX || s.1 == result);
            if let Some((_, r)) = site
                && r != usize::MAX
            {
                result = r;
            }
            sites.push(site.map(|s| s.0));
        }
        if result == usize::MAX {
            return;
        }
        let filler = Filler {
            tagged: self.tagged,
            id: FunId::new(self.table.len()),
            result,
        };
        std::mem::swap(&mut self.out.ssa, &mut self.spare);
        let old = Body::of(&self.spare);
        self.out.filled(old, &sites, filler, true);
        self.table.push(Function {
            state: State::Done,
            ..f
        });
        self.pass_on(filler.id.index(), body, emitter);
        self.out
            .filled(Body::of(&self.spare), &sites, filler, false);
    }
}

impl Writer {
    /// Write a function with its calls at `sites` changed. The filler itself takes
    /// the address of a field as its last argument.
    fn filled(&mut self, f: Body<'_>, sites: &[Option<Site>], filler: Filler, inside: bool) {
        self.clear();
        self.names = vec![Val::NONE; f.repr.len()];
        self.ssa.literals.extend_from_slice(f.literals);
        let (places, exit) = f.places(sites, inside);
        let mut address = None;
        for (i, block) in f.blocks.iter().enumerate() {
            if i != 0 && places[i] == BlockId::default() {
                continue;
            }
            let entry = inside && i == 0;
            let next = self.open(f, block, entry.then_some(Repr::WORD));
            address = entry.then_some(next).or(address);
            let code = block.range();
            if let Some(site) = sites[i].as_ref().filter(|s| inside || s.hole.is_some()) {
                self.code(f, 0, 0, &f.code[code.start..site.at], None);
                let results = self.site(f, &f.code[site.at..code.end], site.hole, filler, address);
                if inside {
                    self.end(End::Jump(exit, results), true);
                    continue;
                }
            } else {
                self.code(f, 0, 0, &f.code[code], None);
            }
            let mut end = match block.end {
                End::Jump(to, args) => End::Jump(to, self.renamed(f, 0, args)),
                End::Branch(v, yes, no) => End::Branch(self.names[v.index()], yes, no),
                End::Return(args) => End::Return(self.renamed(f, 0, args)),
            };
            end.each_target(|to| *to = places[to.index()]);
            if let (Some(address), End::Return(args)) = (address, end) {
                self.fill(address, self.ssa.args(args)[filler.result]);
                end = End::Jump(exit, self.others(args, filler.result));
            }
            self.end(end, !block.code.is_empty());
        }
        if inside {
            self.exit(f, filler.result);
        }
        self.close();
    }

    /// Start a block with its parameters and maybe one more. Return where that is.
    fn open(&mut self, f: Body<'_>, block: &Block, extra: Option<Repr>) -> Val {
        let own = block.params().map(|p| f.repr[p.index()]);
        let first = self.start(own.chain(extra));
        for (k, p) in block.params().enumerate() {
            self.names[p.index()] = first + k;
        }
        first + block.params.len()
    }

    /// The last block of a filler returns the other results, or any word if there are none.
    fn exit(&mut self, f: Body<'_>, result: usize) {
        let Some(&End::Return(args)) = f.blocks.last().map(|b| &b.end) else {
            unreachable!("a function returns from its last block")
        };
        let mut others: Vec<_> = f.args(args).iter().map(|v| f.repr[v.index()]).collect();
        others.remove(result);
        if others.is_empty() {
            others.push(Repr::WORD);
        }
        let first = self.start(others.iter().copied());
        let args = self.ssa.arguments((0..others.len()).map(|i| first + i));
        self.ssa.blocks.last_mut().unwrap().end = End::Return(args);
    }

    /// Make the record with an empty field, then call the filler. `code` starts at
    /// the old call. Return the new results.
    fn site(
        &mut self,
        f: Body<'_>,
        code: &[(Val, Inst)],
        hole: Option<(Val, u32)>,
        filler: Filler,
        address: Option<Val>,
    ) -> Args {
        let (v, Inst::Call(_, args)) = code[0] else {
            unreachable!()
        };
        let (results, rest) = code.split_at(1 + results_after(&code[1..]));
        let to = hole.map(|(record, field)| {
            let empty = (v + filler.result).index();
            self.names[empty] = self.push(Inst::Num(0), f.repr[empty].owned());
            self.code(f, 0, 0, rest, None);
            // Items follow a length, but fields start at the pointer.
            let before = 1 + i64::from(filler.tagged.has(f.repr[record.index()]));
            let offset = self.push(Inst::Num(8 * (i64::from(field) - before)), Repr::WORD);
            let at = Inst::Binary(Bin::Add, self.names[record.index()], offset);
            self.push(at, Repr::WORD)
        });
        if let (Some(address), Some((mut outer, _))) = (address, hole) {
            for &(x, inst) in rest {
                if matches!(inst, Inst::Record(args) if f.args(args).contains(&outer)) {
                    outer = x;
                }
            }
            self.fill(address, self.names[outer.index()]);
        }
        let args = f.args(args).iter().map(|x| self.names[x.index()]);
        let args = self.ssa.arguments(args.chain(to.or(address)));
        let mut inst = Inst::Call(filler.id, args);
        if results.len() == 1 {
            let done = self.push(inst, Repr::WORD);
            return self.ssa.arguments([done]);
        }
        let first = Val::new(self.ssa.repr.len());
        for i in (0..results.len()).filter(|&i| i != filler.result) {
            let (x, count) = ((v + i).index(), self.ssa.repr.len() - first.index());
            self.names[x] = self.push(inst, f.repr[x]);
            inst = Inst::Result(narrow(count + 1));
        }
        self.ssa
            .arguments((1..results.len()).map(|i| first + (i - 1)))
    }

    fn fill(&mut self, address: Val, value: Val) {
        let start = self.push(Inst::Num(0), Repr::WORD);
        self.push(Inst::Store(address, start, value, 0), Repr::WORD);
    }

    /// The results without the one that a field takes.
    fn others(&mut self, args: Args, result: usize) -> Args {
        let mut others = self.ssa.args(args).to_vec();
        others.remove(result);
        if others.is_empty() {
            others.push(self.push(Inst::Num(0), Repr::WORD));
        }
        self.ssa.arguments(others)
    }
}
