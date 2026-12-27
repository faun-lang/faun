//! Turn each builder into a scalar function by replacing its constructors
//! with the reader's combining operation. Keep its branches and calls.

use super::{Bin, DATA, Data, Front, INT, Ssa};
use crate::{Inst, wide};
use Inst::{Alloc, Binary, Call, Field, Num};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, PartialEq)]
enum Join {
    Call(usize),
    Add(usize, usize),
}

#[derive(Default)]
pub(super) struct Folds {
    builders: FxHashMap<usize, Ssa>,
    readers: FxHashMap<usize, Join>,
    views: FxHashMap<usize, Vec<Inst>>,
}

impl Front<'_, '_> {
    pub(super) fn summarize(&mut self, id: usize, body: usize, owned: u64, arity: usize) {
        let s = &self.ssa;
        let result = self.types.root(self.instances[id].result);
        if result == DATA
            && owned == 0
            && s.repr.len() <= 24
            && s.blocks.len() <= 16
            && s.code
                .iter()
                .all(|&(_, i)| matches!(i, Alloc(..) | Call(..) | Num(_) | Binary(..)))
        {
            self.folds.builders.insert(id, s.clone());
        }
        if !matches!(result, INT | super::NAT) || arity != 1 || owned != 1 || s.code.len() > 12 {
            return;
        }
        if let Some(join) = reader(s, self.data.unwrap(), id, body) {
            self.folds.readers.insert(id, join);
        } else if s.blocks.len() == 1
            && body == s.code.len()
            && s.code.iter().all(|&(_, i)| match i {
                Num(_) => true,
                Binary(_, a, b) => a != 0 && b != 0,
                Call(_, args) => args.get(&s.operands) == [0],
                _ => false,
            })
        {
            self.folds
                .views
                .insert(id, s.code.iter().map(|&(_, i)| i).collect());
        }
    }

    pub(super) fn reduce(&mut self, body: usize) -> Option<usize> {
        let s = &mut self.ssa;
        let &[.., (tree, Call(builder, inputs)), (ret, Call(target, args))] = s.code.as_slice()
        else {
            return None;
        };
        if s.blocks.len() != 1 || ret != body || args.get(&s.operands) != [tree] {
            return None;
        }

        // The view's first instruction replaces the builder in main.
        let mut view = self
            .folds
            .views
            .get(&target)
            .cloned()
            .unwrap_or_else(|| vec![Call(target, args)]);
        let mut plan = Plan {
            folds: &self.folds,
            base: self.instances.len(),
            keys: vec![],
            funs: vec![],
        };
        for inst in &mut view {
            if let Call(f, _) = *inst {
                let join = *self.folds.readers.get(&f)?;
                *inst = Call(plan.apply(builder, join)?, inputs);
            }
        }
        if plan.funs.is_empty() {
            return None;
        }
        for (id, fun) in plan.funs {
            (self.sink)(id, &fun);
        }
        s.code.truncate(s.code.len() - 2);
        s.operands.truncate(wide(args.0));
        s.repr.truncate(tree);
        let rename = |v| tree + wide(v) - 1;
        for inst in view {
            match inst {
                Binary(op, a, b) => s.binary(op, rename(a), rename(b), INT),
                _ => s.bind(inst, INT),
            };
        }
        Some(s.repr.len() - 1)
    }
}

fn reader(s: &Ssa, data: Data<'_>, id: usize, body: usize) -> Option<Join> {
    let (empty, node) = s.case(body)?;
    let Num(0) = s.inst(empty)? else { return None };
    let fields = usize::from(data.fields);
    let mut expected = fields + 3; // recycle, combine and empty
    let mut field = |v| {
        let (value, ty) = if let Some((f, &[x])) = s.call_args(v) {
            (f == id).then_some(())?;
            expected += 1;
            (x, DATA)
        } else {
            (v, INT)
        };
        let Field(0, i) = s.inst(value)? else {
            return None;
        };
        (data.field(wide(i)) == ty).then_some(wide(i))
    };
    let join = match s.inst(node)? {
        Call(f, args) => {
            let args = args.get(&s.operands);
            if args.len() != fields || args.iter().enumerate().any(|(i, &v)| field(v) != Some(i)) {
                return None;
            }
            Join::Call(f)
        }
        Binary(Bin::Add, a, b) => {
            let (i, j) = (field(wide(a))?, field(wide(b))?);
            (i != j).then_some(Join::Add(i, j))?
        }
        _ => return None,
    };
    (expected == s.code.len()).then_some(join)
}

struct Plan<'s> {
    folds: &'s Folds,
    base: usize,
    keys: Vec<(usize, Join)>,
    funs: Vec<(usize, Ssa)>,
}

impl Plan<'_> {
    fn apply(&mut self, builder: usize, join: Join) -> Option<usize> {
        let key = (builder, join);
        if let Some(i) = self.keys.iter().position(|&k| k == key) {
            return Some(self.base + i);
        }
        if self.keys.len() >= 16 {
            return None;
        }
        let mut s = self.folds.builders.get(&builder)?.clone();
        let id = self.base + self.keys.len();
        self.keys.push(key);
        for (_, inst) in &mut s.code {
            *inst = match *inst {
                Call(f, args) => Call(self.apply(f, join)?, args),
                Alloc(args, _) => match join {
                    Join::Call(f) => Call(f, args),
                    Join::Add(i, j) => {
                        let fields = args.get(&s.operands);
                        Binary(
                            Bin::Add,
                            fields[i].try_into().ok()?,
                            fields[j].try_into().ok()?,
                        )
                    }
                },
                _ => continue,
            };
        }
        // The reader replaces every tree built here with a scalar.
        for repr in &mut s.repr[s.arity..] {
            if *repr == crate::Repr::Pointer {
                *repr = crate::Repr::Word;
            }
        }
        self.funs.push((id, s));
        Some(id)
    }
}
