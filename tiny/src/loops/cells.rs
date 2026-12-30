//! A loop over the cells of a grid often divides its counter by the width, for
//! the row and the column. Count those too, which needs no division.
use crate::ssa::{Args, Bin, Block, BlockId, End, Inst, Repr, Ssa, Val, narrow, wide};

/// A loop that counts from 0, and what divides its counter.
struct Cells {
    header: usize,
    last: usize,
    counter: Val,
    width: Val,
    /// The 1 that the last block adds to the counter.
    one: Val,
}

pub(super) fn count(f: &mut Ssa) {
    for at in 0..f.code.len() {
        if let Some((counter, width, _)) = division(f, f.code[at])
            && let Some(cells) = find(f, counter, width)
        {
            replace(f, &cells);
        }
    }
}

/// The operands of a division of a word that can't be negative, and whether it
/// gives the quotient.
fn division(f: &Ssa, (v, inst): (Val, Inst)) -> Option<(Val, Val, bool)> {
    let Inst::Binary(op @ (Bin::Div | Bin::Rem), a, b) = inst else {
        return None;
    };
    let word = f.repr[a.index()] == Repr::WORD;
    (word && [Repr::NAT, Repr::WORD].contains(&f.repr[v.index()])).then_some((a, b, op == Bin::Div))
}

fn find(f: &Ssa, counter: Val, width: Val) -> Option<Cells> {
    let header = f
        .blocks
        .iter()
        .position(|b| b.params().any(|p| p == counter))?;
    let first = f.blocks[header].params().next()?;
    // A value from outside the loop has a smaller number.
    if width >= first {
        return None;
    }
    let define = |v: Val| f.code.iter().find(|c| c.0 == v).map(|c| c.1);
    let mut back = None;
    for (i, block) in f.blocks.iter().enumerate() {
        if let End::Jump(to, args) = block.end
            && to.index() == header
        {
            match define(f.args(args)[counter.index() - first.index()])? {
                Inst::Num(0) if i < header => {}
                Inst::Binary(Bin::Add, x, one)
                    if i >= header
                        && back.is_none()
                        && x == counter
                        && matches!(define(one), Some(Inst::Num(1))) =>
                {
                    back = Some((i, one));
                }
                _ => return None,
            }
        }
    }
    let (last, one) = back?;
    Some(Cells {
        header,
        last,
        counter,
        width,
        one,
    })
}

/// Give the loop two more parameters, for the row and the column.
fn replace(f: &mut Ssa, cells: &Cells) {
    let header = cells.header;
    // Parameters have consecutive numbers, so all of them get new ones.
    let old = f.blocks[header].params.clone();
    let old = wide(old.start)..wide(old.end);
    let first = f.repr.len();
    f.repr.extend_from_within(old.clone());
    let [row, column] = [(); 2].map(|()| new(f, Repr::WORD));
    f.blocks[header].params = narrow(first)..narrow(f.repr.len());

    let mut divisions = Vec::new();
    for at in 0..f.code.len() {
        if let Some((a, b, quotient)) = division(f, f.code[at])
            && (a, b) == (cells.counter, cells.width)
        {
            divisions.push((f.code[at].0, if quotient { row } else { column }));
            f.code[at].1 = Inst::Num(0);
        }
    }
    let rename = |x: Val| {
        if old.contains(&x.index()) {
            return Val::new(first + x.index() - old.start);
        }
        divisions.iter().find(|d| d.0 == x).map_or(x, |d| d.1)
    };
    rename_all(f, rename);
    let next = step(f, cells, [row, column]);
    for (i, block) in f.blocks.iter_mut().enumerate() {
        if let End::Jump(to, args) = &mut block.end
            && to.index() == header
        {
            // Both start at 0, like the counter.
            let start = f.operands[args.range()][cells.counter.index() - old.start];
            let from = f.operands.len();
            f.operands.extend_from_within(args.range());
            f.operands
                .extend(if i < header { [start; 2] } else { next });
            *args = Args::new(from..f.operands.len());
        }
    }
}

/// Compute the next row and column in three new blocks at the end of the loop.
///
/// Add 1 to the column. If that gives the width, the next row starts at column 0.
/// It never gives a width of 0, so the row stays 0 and the column equals the
/// counter, as if they were divided by 0.
fn step(f: &mut Ssa, cells: &Cells, [row, column]: [Val; 2]) -> [Val; 2] {
    let &Cells {
        last, width, one, ..
    } = cells;
    make_room(f, last, 3);
    let [added, below] = [(); 2].map(|()| new(f, Repr::WORD));
    let (zero, full) = (new(f, Repr::NUMERAL), new(f, Repr::BOOL));
    let next = [(); 2].map(|()| new(f, Repr::WORD));
    let start = narrow(f.code.len());
    f.code.extend_from_within(f.blocks[last].range());
    f.code.extend([
        (added, Inst::Binary(Bin::Add, column, one)),
        (full, Inst::Binary(Bin::Eq, added, width)),
    ]);
    let tested = narrow(f.code.len());
    f.code.extend([
        (below, Inst::Binary(Bin::Add, row, one)),
        (zero, Inst::Num(0)),
    ]);
    let end = narrow(f.code.len());
    let [turn, same, join] = [1, 2, 3].map(|n| BlockId::new(last + n));
    let below = End::Jump(join, f.arguments([below, zero]));
    let beside = End::Jump(join, f.arguments([row, added]));
    let block = &mut f.blocks[last];
    block.code = start..tested;
    let back = std::mem::replace(&mut block.end, End::Branch(full, turn, same));
    let joined = narrow(next[0].index())..narrow(f.repr.len());
    f.blocks.splice(
        last + 1..=last,
        [
            (0..0, tested..end, below),
            (0..0, end..end, beside),
            (joined, end..end, back),
        ]
        .map(|(params, code, end)| Block { params, code, end }),
    );
    next
}

fn new(f: &mut Ssa, repr: Repr) -> Val {
    f.repr.push(repr);
    Val::new(f.repr.len() - 1)
}

fn rename_all(f: &mut Ssa, rename: impl Fn(Val) -> Val) {
    for (_, inst) in &mut f.code {
        if inst.args().is_none() {
            inst.rename(&rename);
        }
    }
    for x in &mut f.operands {
        *x = rename(*x);
    }
    for block in &mut f.blocks {
        if let End::Branch(v, ..) = &mut block.end {
            *v = rename(*v);
        }
    }
}

/// Point jumps past the block `last` as many blocks further.
fn make_room(f: &mut Ssa, last: usize, count: usize) {
    for block in &mut f.blocks {
        let shift = |to: &mut BlockId| {
            if to.index() > last {
                *to = BlockId::new(to.index() + count);
            }
        };
        match &mut block.end {
            End::Branch(_, yes, no) => {
                shift(yes);
                shift(no);
            }
            End::Jump(to, _) => shift(to),
            End::Return(_) => {}
        }
    }
}
