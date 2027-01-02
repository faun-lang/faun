//! Find the lists of a tagged union whose items all have its first constructor.
//!
//! A map marks the entries that a program removes. If it removes none, each entry is
//! `Filled`, and the lists don't need the tag that says so.
use super::{Body, Functions, Inst, Repr, Val, wide};
use crate::ssa::{Bin, End};

/// Give up after this many values.
const MOST: usize = 256;

/// A value that should be zero, or a record whose first field should be.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Source {
    /// The function, as a number for `Bodies::get`, and the value.
    body: usize,
    v: Val,
    record: bool,
    /// The block that passes it on.
    block: usize,
}

struct Tags<'a> {
    fs: &'a Functions,
    list: Repr,
    /// Each source so far. They all hold if none of them leads to another number.
    found: Vec<Source>,
    /// The functions that call each function, with the blocks and the arguments.
    calls: Vec<(usize, usize, usize, super::Args)>,
}

impl Body<'_> {
    pub(super) fn block(self, at: usize) -> usize {
        self.blocks.partition_point(|b| b.range().end <= at)
    }

    fn definition(self, v: Val) -> Option<(usize, Inst)> {
        let at = self.code.iter().position(|c| c.0 == v)?;
        Some((at, self.code[at].1))
    }

    /// Whether the program can't get to a block if `tested` is zero in the branch at the
    /// end of another one.
    fn avoids(self, block: usize, test: usize, tested: Val) -> bool {
        let Some((op, a, b, yes, no)) = self.blocks[test].test(self.code) else {
            return false;
        };
        let Some((_, Inst::Num(n))) = self.definition(b) else {
            return false;
        };
        let taken = match op {
            Bin::Eq => n == 0,
            Bin::Ne => n != 0,
            _ => return false,
        };
        if a != tested {
            return false;
        }
        let taken = if taken { yes } else { no };
        let mut reached = vec![false; self.blocks.len()];
        reached[0] = true;
        for (i, b) in self.blocks.iter().enumerate() {
            if !reached[i] {
                continue;
            }
            match b.end {
                _ if i == test => reached[taken.index()] = true,
                End::Jump(to, _) => reached[to.index()] = true,
                End::Branch(_, yes, no) => {
                    reached[yes.index()] = true;
                    reached[no.index()] = true;
                }
                End::Return(_) => {}
            }
        }
        !reached[block]
    }
}

impl Functions {
    /// Whether all of these are the tag of the first constructor, or can only come from
    /// such a list. Each has the block that stores it.
    pub(super) fn first_tag(&self, list: Repr, stored: Vec<(usize, usize)>) -> bool {
        let mut tags = Tags {
            fs: self,
            list,
            found: vec![],
            calls: vec![],
        };
        for (v, block) in stored {
            let body = self.all.ends.partition_point(|end| end[0] <= v);
            tags.add(Source {
                body,
                v: Val::new(v - self.all.start(body)[0]),
                record: false,
                block,
            });
        }
        let mut next = 0;
        while let Some(&source) = tags.found.get(next) {
            if next == MOST || tags.follow(source).is_none() {
                return false;
            }
            next += 1;
        }
        true
    }
}

impl Tags<'_> {
    fn add(&mut self, source: Source) {
        if !self.found.contains(&source) {
            self.found.push(source);
        }
    }

    /// Add what gives a value, unless that can be another number.
    fn follow(&mut self, source: Source) -> Option<()> {
        let f = self.fs.all.get(source.body);
        let Some((at, inst)) = f.definition(source.v) else {
            return self.arguments(f, source);
        };
        let block = f.block(at);
        let (v, record) = match inst {
            Inst::Num(0) => return Some(()),
            // In place of a record it's an error.
            Inst::Num(..0) if source.record => return Some(()),
            Inst::Read(x, _, 0) if !source.record && f.repr[x.index()].ty() == self.list.ty() => {
                return Some(());
            }
            Inst::Num(_) => return self.guard(f, source),
            Inst::Literal(from, _) if source.record => {
                if f.literals[wide(from)] == 0 {
                    return Some(());
                }
                return self.guard(f, source);
            }
            Inst::Field(r, 0) if !source.record => (r, true),
            Inst::Record(args) if source.record => (*f.args(args).first()?, false),
            Inst::Call(to, _) => return self.result(to.index(), 0, source.record),
            Inst::Result(i) => {
                let call = f.code[..at].iter().rev().find_map(|c| match c.1 {
                    Inst::Call(to, _) => Some(to.index()),
                    _ => None,
                });
                return self.result(call?, wide(i), source.record);
            }
            _ => return None,
        };
        self.add(Source {
            v,
            record,
            block,
            ..source
        });
        Some(())
    }

    fn result(&mut self, id: usize, i: usize, record: bool) -> Option<()> {
        let body = wide(self.fs.table[id].body);
        let (_, results) = self.fs.all.results(body);
        self.add(Source {
            body,
            v: *results.get(i)?,
            record,
            block: self.fs.all.get(body).blocks.len() - 1,
        });
        Some(())
    }

    /// Add what each jump to a block or each call of a function passes.
    fn arguments(&mut self, f: Body<'_>, source: Source) -> Option<()> {
        let to = f
            .blocks
            .iter()
            .position(|b| b.params().any(|p| p == source.v))?;
        let place = f.blocks[to].params().take_while(|&p| p != source.v).count();
        if to == 0 {
            return self.callers(source, place);
        }
        for (block, b) in f.blocks.iter().enumerate() {
            if let End::Jump(next, args) = b.end
                && next.index() == to
            {
                self.add(Source {
                    v: f.args(args)[place],
                    block,
                    ..source
                });
            }
        }
        Some(())
    }

    fn callers(&mut self, source: Source, place: usize) -> Option<()> {
        let fs = self.fs;
        let id = fs.table.iter().position(|t| wide(t.body) == source.body)?;
        if id == 0 || fs.table[id].constant || fs.table[id].framed {
            return None;
        }
        if self.calls.is_empty() {
            for entry in &fs.table {
                let body = wide(entry.body);
                let f = fs.all.get(body);
                for (at, c) in f.code.iter().enumerate() {
                    if let Inst::Call(to, args) = c.1 {
                        self.calls.push((to.index(), body, f.block(at), args));
                    }
                }
            }
        }
        for i in 0..self.calls.len() {
            let (to, body, block, args) = self.calls[i];
            if to == id {
                self.add(Source {
                    body,
                    v: fs.all.get(body).args(args)[place],
                    block,
                    ..source
                });
            }
        }
        Some(())
    }

    /// Another tag is fine in an arm that the program takes only if a tag from such a
    /// list isn't zero either, as in `Removed then Removed`.
    fn guard(&mut self, f: Body<'_>, source: Source) -> Option<()> {
        for (test, b) in f.blocks.iter().enumerate() {
            let Some((_, a, ..)) = b.test(f.code) else {
                continue;
            };
            if f.repr[a.index()] == Repr::HALF && f.avoids(source.block, test, a) {
                self.add(Source {
                    v: a,
                    record: false,
                    block: test,
                    ..source
                });
                return Some(());
            }
        }
        None
    }
}
