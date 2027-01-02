//! Write short rows of a `flat_map` and counted appends straight into their result.
//!
//! `xs.flat_map(|x| if f(x) then [x, x] else [])` makes a list for every step, a list
//! of those, and then copies them all. If each row is a new list of a known length,
//! the loop counts the words so far instead, and a row's items go after them. Any other
//! row is added to the result in its own step, which [`joined`](super::joined) can do
//! without making the row.
use super::Body;
use crate::ssa::{Args, Bin, BlockId, End, Host, Inst, Repr, Ssa, Val};

/// The most items in a row. The result has room for that many per step.
const ITEMS: i64 = 8;

/// What to change for one `flat_map`, as places in the code of the function.
struct Flat {
    /// The list of rows, and where it gets one.
    rows: Val,
    store: usize,
    /// The state of the loop that counts words.
    count: Val,
    /// Where the next count goes in the operands, and the row that becomes it.
    next: usize,
    row: Val,
    /// Each new list, with the number that is its length.
    lists: Vec<(usize, usize)>,
    /// Each operand that is an empty list.
    empty: Vec<usize>,
    /// Parameters that get a row from either arm of a branch.
    joins: Vec<Val>,
    /// The length of the longest row, or 0 if it isn't known.
    most: i64,
}

pub(super) fn flatten(ssa: &mut Ssa) {
    let mut end = ssa.code.len();
    let mut joins = false;
    let grows = |&(_, op): &(Val, Inst)| {
        matches!(
            op,
            Inst::Host(Host::Flatten | Host::Append | Host::Concat, _)
        )
    };
    while let Some(at) = ssa.code[..end].iter().rposition(grows) {
        let before = ssa.code.len();
        if matches!(ssa.code[at].1, Inst::Host(Host::Concat, _)) {
            joins = true;
        } else if matches!(ssa.code[at].1, Inst::Host(Host::Append, _)) {
            grow(ssa, at);
        } else if let Some(flat) = Flat::find(ssa, at) {
            // The ranges are those of the last function.
            ssa.ranges.clear();
            if flat.most == 0 {
                flat.join(ssa, at);
            } else {
                flat.write(ssa, at);
            }
        }
        end = at + ssa.code.len() - before;
    }
    if joins {
        super::joined::join(ssa);
    }
}

/// The block with this place in its code.
pub(super) fn block(ssa: &Ssa, at: usize) -> Option<usize> {
    ssa.blocks.iter().position(|b| b.range().contains(&at))
}

pub(super) fn defined(ssa: &Ssa, v: Val) -> Option<usize> {
    ssa.code.iter().position(|c| c.0 == v)
}

pub(super) fn empty(ssa: &Ssa, v: Val) -> bool {
    let made = defined(ssa, v).map(|at| ssa.code[at].1);
    matches!(made, Some(Inst::Literal(from, to)) if from == to)
}

impl Flat {
    fn find(ssa: &Ssa, at: usize) -> Option<Self> {
        // A join can have something between the rows.
        if !matches!(ssa.code[at].1, Inst::Host(_, args) if empty(ssa, ssa.args(args)[1])) {
            return None;
        }
        let uses = Body::of(ssa).read_counts();
        let (mut flat, last, header) = Self::of_loop(ssa, &uses, at)?;
        if !flat.source(ssa, &uses, flat.row, (last, None), header) {
            flat.most = 0;
        }
        Some(flat)
    }

    /// The loop that makes the rows, with its last block and its header.
    fn of_loop(ssa: &Ssa, uses: &[u32], at: usize) -> Option<(Self, usize, usize)> {
        let (_, Inst::Host(_, args)) = ssa.code[at] else {
            return None;
        };
        let rows = ssa.args(args)[0];
        let store = |c: &(Val, Inst)| matches!(c.1, Inst::Store(list, ..) if list == rows);
        let store = ssa.code.iter().position(store)?;
        let Inst::Store(_, index, row, 0) = ssa.code[store].1 else {
            return None;
        };
        let last = block(ssa, store)?;
        let End::Jump(header, args) = ssa.blocks[last].end else {
            return None;
        };
        let made = ssa.code[defined(ssa, rows)?].1;
        let params = || ssa.blocks[header.index()].params();
        if uses[rows.index()] != 2
            || !matches!(made, Inst::Host(Host::Array, _))
            || header.index() > last
            || params().next() != Some(index)
            || block(ssa, at)? <= last
        {
            return None;
        }
        // The loop has a state that nothing reads, because `flat_map` has none.
        let next = args.range().zip(params());
        let (next, count) = next
            .skip(1)
            .find(|&(i, p)| ssa.operands[i] == p && uses[p.index()] == 1)?;
        let flat = Self {
            rows,
            store,
            count,
            next,
            row,
            lists: vec![],
            empty: vec![],
            joins: vec![],
            most: 0,
        };
        flat.starts(ssa, header, last)
            .then_some((flat, last, header.index()))
    }

    /// Whether the count starts at zero.
    fn starts(&self, ssa: &Ssa, header: BlockId, last: usize) -> bool {
        let place = self.count.index()
            - ssa.blocks[header.index()]
                .params()
                .next()
                .map_or(0, Val::index);
        ssa.blocks.iter().enumerate().all(|(i, b)| match b.end {
            End::Jump(to, args) if to == header && i != last => {
                let first = defined(ssa, ssa.args(args)[place]);
                first.is_some_and(|at| matches!(ssa.code[at].1, Inst::Num(0)))
            }
            _ => true,
        })
    }

    /// Follow a row back to the lists that it can be. `reader` is the block that reads it,
    /// and where a jump passes it. The block must also make it, because another block
    /// could be reached without reading it, and then its items would need a release.
    fn source(
        &mut self,
        ssa: &Ssa,
        uses: &[u32],
        row: Val,
        reader: (usize, Option<usize>),
        header: usize,
    ) -> bool {
        if let Some(at) = defined(ssa, row) {
            return match (ssa.code[at].1, reader.1) {
                (Inst::Literal(from, to), Some(operand)) if from == to => {
                    self.empty.push(operand);
                    true
                }
                (Inst::Host(Host::Array, args), _) if block(ssa, at) == Some(reader.0) => {
                    self.list(ssa, uses, at, ssa.args(args)[0]).is_some()
                }
                _ => false,
            };
        }
        let Some(join) = ssa.blocks.iter().position(|b| b.params().any(|p| p == row)) else {
            return false;
        };
        if join <= header || join != reader.0 || uses[row.index()] != 1 {
            return false;
        }
        self.joins.push(row);
        let place = ssa.blocks[join].params().take_while(|&p| p != row).count();
        ssa.blocks.iter().enumerate().all(|(i, b)| match b.end {
            End::Jump(to, args) if to.index() == join => {
                let operand = args.range().start + place;
                let from = (i, Some(operand));
                i < join && self.source(ssa, uses, ssa.operands[operand], from, header)
            }
            _ => true,
        })
    }

    /// Take a new list whose items all go to known places in the same block.
    fn list(&mut self, ssa: &Ssa, uses: &[u32], at: usize, length: Val) -> Option<()> {
        let number = defined(ssa, length)?;
        let Inst::Num(n @ 1..=ITEMS) = ssa.code[number].1 else {
            return None;
        };
        let row = ssa.code[at].0;
        let end = ssa.blocks[block(ssa, at)?].range().end;
        let places = ssa.code[at..end].iter().filter_map(|c| match c.1 {
            Inst::Store(list, index, ..) if list == row => Some(index),
            _ => None,
        });
        let places: Vec<_> = places.collect();
        let known = places.iter().all(|&index| {
            let number = defined(ssa, index).filter(|&place| place > at);
            let reads = places.iter().filter(|&&i| i == index).count();
            number.is_some_and(|i| matches!(ssa.code[i].1, Inst::Num(0..)))
                && Ok(uses[index.index()]) == u32::try_from(reads)
        });
        let reads = u32::try_from(places.len() + 1);
        if !known || Ok(uses[row.index()]) != reads || uses[length.index()] != 1 {
            return None;
        }
        self.lists.push((at, number));
        self.most = self.most.max(n);
        Some(())
    }

    /// Add each row to the end of the result in the loop.
    fn join(self, ssa: &mut Ssa, at: usize) {
        let (result, Inst::Host(_, args)) = ssa.code[at] else {
            unreachable!()
        };
        let empty = ssa.args(args)[1];
        let repr = ssa.repr[result.index()];
        let (joined, made) = (ssa.code[self.store].0, defined(ssa, self.rows).unwrap());
        let args = ssa.arguments([self.count, self.row]);
        ssa.code[self.store].1 = Inst::Host(Host::Concat, args);
        ssa.operands[self.next] = joined;
        ssa.repr[joined.index()] = repr;
        ssa.repr[self.count.index()] = repr;
        ssa.rename(|v| if v == result { self.count } else { v });
        ssa.forget(at);
        // The loop starts with the empty list that `flat_map` joins the rows with.
        ssa.code[made].1 = ssa.code[defined(ssa, empty).unwrap()].1;
        ssa.repr[self.rows.index()] = ssa.repr[empty.index()];
        let (header, place) = ssa.parameter(self.count).unwrap();
        for i in 0..header {
            if let End::Jump(to, args) = ssa.blocks[i].end
                && to.index() == header
            {
                ssa.operands[args.range().start + place] = self.rows;
            }
        }
    }

    fn write(self, ssa: &mut Ssa, at: usize) {
        let result = ssa.code[at].0;
        let words = match ssa.repr[result.index()] {
            r if r.packed() => i64::from(r.stride() / 8),
            _ => 1,
        };
        ssa.repr[self.rows.index()] = ssa.repr[result.index()].owned();
        for v in self.joins.iter().chain([&self.count]) {
            ssa.repr[v.index()] = Repr::WORD;
        }
        ssa.operands[self.next] = self.row;
        for &i in &self.empty {
            ssa.operands[i] = self.count;
        }
        ssa.forget(self.store);
        self.move_items(ssa, at, words);
        let at = defined(ssa, self.rows).unwrap();
        let Inst::Host(_, args) = ssa.code[at].1 else {
            unreachable!()
        };
        let most = number(ssa, at, self.most);
        let steps = ssa.args(args)[0];
        let size = insert(ssa, at + 1, Inst::Binary(Bin::Mul, steps, most));
        ssa.operands[args.range().start] = size;
    }

    /// Count words where the code makes a list, and store its items in the result.
    fn move_items(&self, ssa: &mut Ssa, at: usize, words: i64) {
        // Insert from the end, so that the earlier places stay the same.
        let mut places = vec![];
        for &(at, number) in &self.lists {
            places.extend(self.place_items(ssa, at));
            let (row, length) = (ssa.code[at].0, ssa.code[number].0);
            if let Inst::Num(n) = &mut ssa.code[number].1 {
                *n *= words;
            }
            ssa.code[at].1 = Inst::Binary(Bin::Add, self.count, length);
            ssa.repr[row.index()] = Repr::WORD;
        }
        self.end(ssa, at, words);
        places.sort_unstable();
        for &at in places.iter().rev() {
            let Inst::Num(n) = ssa.code[at].1 else {
                unreachable!()
            };
            let index = number(ssa, at, n);
            ssa.code[at + 1].1 = Inst::Binary(Bin::Add, self.count, index);
            let v = ssa.code[at + 1].0;
            ssa.repr[v.index()] = Repr::WORD;
        }
    }

    /// Store the items of a new list in the result. Return where the numbers of their
    /// places are, except for the first.
    fn place_items(&self, ssa: &mut Ssa, at: usize) -> Vec<usize> {
        let row = ssa.code[at].0;
        let mut places = vec![];
        for i in at..ssa.blocks[block(ssa, at).unwrap()].range().end {
            if let Inst::Store(list, index, x, field) = ssa.code[i].1
                && list == row
            {
                let place = defined(ssa, index).unwrap();
                let first = matches!(ssa.code[place].1, Inst::Num(0));
                let index = if first { self.count } else { index };
                ssa.code[i].1 = Inst::Store(self.rows, index, x, field);
                if !first && !places.contains(&place) {
                    places.push(place);
                }
            }
        }
        places
    }

    /// The result has as many items as the loop counted.
    fn end(&self, ssa: &mut Ssa, mut at: usize, words: i64) {
        let result = ssa.code[at].0;
        ssa.rename(|v| if v == result { self.rows } else { v });
        let mut length = self.count;
        if words > 1 {
            let words = number(ssa, at, words);
            length = insert(ssa, at + 1, Inst::Binary(Bin::Div, length, words));
            at += 2;
        }
        let start = number(ssa, at, -1);
        let (v, inst) = &mut ssa.code[at + 1];
        *inst = Inst::Store(self.rows, start, length, 0);
        ssa.repr[v.index()] = Repr::WORD;
    }
}

pub(super) fn number(ssa: &mut Ssa, at: usize, n: i64) -> Val {
    let v = insert(ssa, at, Inst::Num(n));
    ssa.repr[v.index()] = Repr::NUMERAL;
    v
}

/// Put an instruction that gives a word in front of the one at `at`.
pub(super) fn insert(ssa: &mut Ssa, at: usize, inst: Inst) -> Val {
    let i = block(ssa, at).unwrap();
    let v = ssa.make_room(i, at);
    ssa.code[at].1 = inst;
    v
}

/// A counted loop that appends one scalar per step can fill the new slots
/// directly. Its counter becomes the length so far, including the seed.
fn grow(f: &mut Ssa, at: usize) -> Option<()> {
    let last = block(f, at)?;
    let End::Jump(to, back) = f.blocks[last].end else {
        return None;
    };
    let head = to.index();
    let (offset, count, start) = counted(f, head, last)?;
    let [
        (new, Inst::Host(_, args)),
        (_, Inst::Store(base, index, item, 0)),
        (one, Inst::Num(1)),
        (step, Inst::Binary(Bin::Add, current, unit)),
    ] = f.code[at..f.blocks[last].range().end]
    else {
        return None;
    };
    let (&[next, out], &[state, end]) = (f.args(back), f.args(args)) else {
        return None;
    };
    let repr = f.repr[new.index()];
    if repr.stride() >= 8
        || !f.blocks[head].params().eq([offset, state])
        || (new, base, index, step, current, unit) != (out, new, end, next, offset, one)
        || !matches!(f.code[defined(f, end)?].1, Inst::Length(x) if x == state)
    {
        return None;
    }
    let uses = Body::of(f).read_counts();
    if uses[offset.index()] != 2 || uses[new.index()] != 2 || uses[next.index()] != 1 {
        return None;
    }
    reaches_append(f, head, last, state)?;
    let from = f.blocks[head].range().end;
    let lengths = lengths(&f.code[from..at], state)?;
    f.code[at].1 = Inst::Num(0);
    f.repr[new.index()] = Repr::NUMERAL;
    f.code[at + 1].1 = Inst::Store(state, offset, item, 0);
    f.operands[back.range().start + 1] = state;
    f.rename(|v| if lengths.contains(&v) { offset } else { v });
    reserve(f, head, start, count, repr);
    Some(())
}

/// The index and bound of a loop counting from zero, and its initial arguments.
fn counted(f: &Ssa, head: usize, last: usize) -> Option<(Val, Val, Args)> {
    let prior = head.checked_sub(1)?;
    let header = &f.blocks[head];
    let (Bin::Lt, offset, count, yes, no) = header.test(&f.code)? else {
        return None;
    };
    let End::Jump(entry, start) = f.blocks[prior].end else {
        return None;
    };
    let [zero, _] = *f.args(start) else {
        return None;
    };
    if head >= last
        || entry.index() != head
        || yes.index() != head + 1
        || no.index() != last + 1
        || header.range().len() != 1
        || count >= offset
        || f.repr[offset.index()] != Repr::WORD
        || !matches!(f.code[defined(f, zero)?].1, Inst::Num(0))
    {
        return None;
    }
    Some((offset, count, start))
}

/// Reads can only see the prefix already filled. Replace its length with the
/// counter wherever the body uses it.
fn lengths(body: &[(Val, Inst)], state: Val) -> Option<Vec<Val>> {
    let mut lengths = Vec::new();
    for &(v, inst) in body {
        match inst {
            Inst::Length(x) if x == state => lengths.push(v),
            Inst::Length(_) | Inst::Read(..) | Inst::Num(_) => (),
            Inst::Binary(_, a, b) if a != state && b != state => (),
            _ => return None,
        }
    }
    Some(lengths)
}

/// Grow the seed once and count from its old length to its new length.
fn reserve(f: &mut Ssa, head: usize, start: Args, count: Val, repr: Repr) {
    let prior = head - 1;
    let seed = f.args(start)[1];
    f.ranges.clear();
    let args = f.arguments([seed, count]);
    let mut before = |inst| {
        let pos = f.blocks[prior].range().end;
        let v = f.make_room(prior, pos);
        f.code[pos].1 = inst;
        v
    };
    let first = before(Inst::Length(seed));
    let dst = before(Inst::Host(Host::Grow, args));
    let limit = before(Inst::Length(dst));
    f.repr[dst.index()] = repr;
    f.operands[start.range()].copy_from_slice(&[first, dst]);
    let test = f.blocks[head].range().start;
    let counter = f.blocks[head].params().next().unwrap();
    f.code[test].1 = Inst::Binary(Bin::Lt, counter, limit);
}

/// Each path reaches the append once, without passing the state on.
fn reaches_append(f: &Ssa, head: usize, last: usize, state: Val) -> Option<()> {
    for (b, block) in f.blocks.iter().enumerate() {
        if head < b && b < last {
            let valid = |x: BlockId| b < x.index() && x.index() <= last;
            match block.end {
                End::Jump(t, a) if valid(t) && !f.args(a).contains(&state) => (),
                End::Branch(_, a, c) if valid(a) && valid(c) => (),
                _ => return None,
            }
        } else if b + 1 < head || b > last {
            let mut other = false;
            let mut end = block.end;
            end.each_target(|x| other |= (head..=last).contains(&x.index()));
            if other {
                return None;
            }
        }
    }
    Some(())
}
