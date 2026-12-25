//! Of two writes to one place of a list, the second need not wait for the
//! first, since it has the effect of the last alone, even out of bounds.
//!
//! ```text
//! first = replace(list, at, a)          first = replace(list, at, a)
//! replace(first, at, b)           =>    replace(list, at, b)
//! ```
//!
//! The second then reads `list`, which the first would have used up. It pays
//! only where no path runs both: where nothing else reads `first`, which
//! goes, or where one arm of a match holds every other read of it, which
//! cleanup sinks it into. Otherwise `list` outlives the first write, which
//! has to copy it.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::Recognised;
use crate::vacate::exprs;
use crate::walk::{nested, operands};
use crate::{Atom, Body, Expr, ExprId, FnId, Local, Program, SequenceOperation};

/// Write to the list before the first write in `body`, whose first binding
/// takes level `base`, wherever a second is better off for it.
pub(super) fn skip(
    program: &mut Program,
    recognised: &Recognised,
    body: Body,
    base: usize,
) -> Body {
    let mut finder = Finder {
        program,
        recognised,
        unread: HashSet::default(),
        seen: HashSet::default(),
        shared: HashSet::default(),
        lists: HashMap::default(),
    };
    finder.read(body, base, &mut vec![]);
    finder.body(body, base);
    let lists = finder.lists;
    if lists.is_empty() {
        return body;
    }
    program.terms.rewrite(body, &mut |terms, id| {
        let &list = lists.get(&id)?;
        let Expr::Call(replace, args) = terms.expr(id) else {
            unreachable!("only calls write over");
        };
        let mut args = terms.atoms(args).to_vec();
        args[0] = list;
        Some(Expr::Call(replace, terms.store_atoms(args.into_iter())))
    })
}

struct Finder<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    /// What cleanup will remove, whose reads do not count.
    unread: HashSet<ExprId>,
    seen: HashSet<ExprId>,
    /// Expressions that stand in more than one place.
    shared: HashSet<ExprId>,
    /// The list each second write is to write instead.
    lists: HashMap<ExprId, Atom>,
}

/// A call writing one element of a list.
#[derive(Clone, Copy)]
struct Write {
    replace: FnId,
    list: Atom,
    at: Atom,
}

/// How expressions read the list a first write returned.
#[derive(Default)]
struct Uses {
    /// Whether any does more than write the same place over.
    others: bool,
    /// The second writes that no path runs with one of those.
    writes: Vec<ExprId>,
}

impl Uses {
    /// The uses of all `parts`, of which a path runs one if they are `arms`,
    /// and otherwise every one.
    fn of(parts: impl Iterator<Item = Self>, arms: bool) -> Self {
        let parts: Vec<_> = parts.collect();
        let others = parts.iter().filter(|part| part.others).count();
        let apart = |part: &Self| others == 0 || others == 1 && (arms || part.others);
        Self {
            others: others > 0,
            writes: (parts.into_iter().filter(apart))
                .flat_map(|part| part.writes)
                .collect(),
        }
    }
}

impl Finder<'_> {
    /// Find what of `body` is unread. `read` says so of each level, and may
    /// be left with what sibling arms read of theirs.
    fn read(&mut self, body: Body, base: usize, read: &mut Vec<bool>) {
        let program = self.program;
        let exprs = exprs(program, body);
        let tail = exprs.len() - 1;
        read.resize(read.len().max(base + tail), false);
        read[base..].fill(false);
        for (at, &expr) in exprs.iter().enumerate().rev() {
            if at < tail && !read[base + at] && self.is_quiet(expr) {
                self.unread.insert(expr);
                continue;
            }
            if !self.seen.insert(expr) {
                self.shared.insert(expr);
            }
            for atom in operands(program, expr) {
                read[atom.0.index()] = true;
            }
            if let Expr::Match(_, arms) = program.expr(expr) {
                for arm in program.arms(arms) {
                    let fields = program.fields(arm.ctor).len();
                    self.read(arm.body, base + at + fields, read);
                }
            }
        }
    }

    fn is_quiet(&self, expr: ExprId) -> bool {
        nested(self.program, [expr]).all(|inner| match self.program.expr(inner) {
            Expr::Call(callee, _) => self.recognised.is_recognised(callee),
            _ => true,
        })
    }

    fn body(&mut self, body: Body, base: usize) {
        let program = self.program;
        let exprs = exprs(program, body);
        for (at, &expr) in exprs.iter().enumerate() {
            if let Some(write) = self.write(expr) {
                let written = Write {
                    list: Atom(Local::at(base + at)),
                    ..write
                };
                // The first may itself be the second of another.
                let list = self.lists.get(&expr).copied().unwrap_or(write.list);
                let uses = self.uses(written, &exprs[at + 1..]);
                self.lists
                    .extend(uses.writes.into_iter().map(|second| (second, list)));
            }
            if let Expr::Match(_, arms) = program.expr(expr) {
                for arm in program.arms(arms) {
                    self.body(arm.body, base + at + program.fields(arm.ctor).len());
                }
            }
        }
    }

    fn write(&self, expr: ExprId) -> Option<Write> {
        let Expr::Call(replace, args) = self.program.expr(expr) else {
            return None;
        };
        let &[list, at, _] = self.program.atoms(args) else {
            return None;
        };
        (self.recognised.sequences[replace.index()] == Some(SequenceOperation::Replace))
            .then_some(Write { replace, list, at })
    }

    /// How `exprs`, which follow each other, read what `first` returned,
    /// which is its `list`.
    fn uses(&self, first: Write, exprs: &[ExprId]) -> Uses {
        let read = exprs.iter().filter(|expr| !self.unread.contains(expr));
        Uses::of(read.map(|&expr| self.uses_in(first, expr)), false)
    }

    fn uses_in(&self, first: Write, expr: ExprId) -> Uses {
        let program = self.program;
        if operands(program, expr).any(|atom| atom == first.list) {
            let again = self.write(expr).is_some_and(|second| {
                (second.replace, second.list, second.at) == (first.replace, first.list, first.at)
            });
            let skips = again && !self.shared.contains(&expr);
            return Uses {
                others: !skips,
                writes: if skips { vec![expr] } else { vec![] },
            };
        }
        let Expr::Match(_, arms) = program.expr(expr) else {
            return Uses::default();
        };
        let arms = program.arms(arms).iter();
        Uses::of(
            arms.map(|arm| self.uses(first, &exprs(program, arm.body))),
            true,
        )
    }
}
