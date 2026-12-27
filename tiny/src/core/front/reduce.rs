//! Interpret a small constructor-only builder directly in a reader's
//! algebra. A split need not produce equal children or even equal depths.

use super::{Bin, DATA, Expr, Front, Fun, INT};
use Expr::{Binary, Empty, Field, If, Node, Num, Param, Resolved};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Join {
    Call(usize),
    Add(usize, usize),
}

#[derive(Default)]
pub(super) struct Folds {
    builders: HashMap<usize, (usize, Term)>,
    readers: HashMap<usize, Join>,
    views: HashMap<usize, Term>,
}

// Only small trees of pure arithmetic and constructor calls are retained.
enum Term {
    Num(i64),
    Param(usize),
    Binary(Bin, Box<Self>, Box<Self>),
    If(Box<Self>, Box<Self>, Box<Self>),
    Make(Vec<Self>),
    Call(usize, Vec<Self>),
}

fn term(e: &[Expr<'_>], v: usize, left: &mut usize) -> Option<Term> {
    *left = left.checked_sub(1)?;
    let mut sub = |i| term(e, i, left);
    Some(match &e[v] {
        Num(n) => Term::Num(*n),
        Empty => Term::Num(0),
        Param(i) => Term::Param(*i),
        Binary(op, a, b) => Term::Binary(*op, Box::new(sub(*a)?), Box::new(sub(*b)?)),
        If(test, a, b) => Term::If(
            Box::new(sub(*test)?),
            Box::new(sub(*a)?),
            Box::new(sub(*b)?),
        ),
        Resolved(f, args) => Term::Call(*f, args.iter().copied().map(sub).collect::<Option<_>>()?),
        Node(args, _) => Term::Make(args.iter().copied().map(sub).collect::<Option<_>>()?),
        _ => return None,
    })
}

impl Front<'_, '_> {
    pub(super) fn summarize(&mut self, id: usize, body: usize, owned: u64, arity: usize) {
        self.instances[id].fact = self.fact(id, arity, body);
        let e = &self.out.exprs;
        let result = self.types.root(self.instances[id].result);
        if result == DATA
            && owned == 0
            && let Some(rule) = term(e, body, &mut 24)
        {
            self.folds.builders.insert(id, (arity, rule));
        }
        if arity != 1 || owned != 1 || result != INT {
            return;
        }
        if let Expr::Case {
            empty,
            node,
            mask,
            fields,
        } = e[body]
        {
            if matches!(e[empty], Num(0))
                && let Some(join) = reader(e, id, node, mask, fields)
            {
                self.folds.readers.insert(id, join);
            }
        } else if let Some(rule) = term(e, body, &mut 12) {
            self.folds.views.insert(id, rule);
        }
    }

    pub(super) fn reduce(&mut self, body: usize) -> Option<usize> {
        let Resolved(target, args) = &self.out.exprs[body] else {
            return None;
        };
        let Resolved(builder, inputs) = &self.out.exprs[*args.first()?] else {
            return None;
        };
        if !inputs
            .iter()
            .all(|&v| matches!(self.out.exprs[v], Num(_) | Expr::Argc(_)))
        {
            return None;
        }
        let (inputs, target, builder) = (inputs.clone(), *target, *builder);
        let base = self.instances.len();
        let mut plan = Plan::new(&self.folds, base, &mut self.out.exprs);
        let result = if let Some(&join) = self.folds.readers.get(&target) {
            plan.apply(builder, &inputs, join)?
        } else {
            plan.view(self.folds.views.get(&target)?, builder, &inputs)?
        };
        // At least one traversal must visit every child. Otherwise
        // discarding a branch could change termination.
        plan.ids
            .keys()
            .find(|(_, join)| matches!(join, Join::Call(_)))?;
        for (i, fun) in plan.funs.into_iter().enumerate() {
            if let Some(send) = &mut self.sink {
                send(base + i, &self.out, &fun);
            } else {
                self.out.funs.push(fun);
            }
        }
        Some(result)
    }
}

fn reader(e: &[Expr<'_>], id: usize, node: usize, mask: u8, fields: u8) -> Option<Join> {
    let field = |v: usize| match &e[v] {
        Field(i) if mask & (1 << i) == 0 => Some(*i),
        Resolved(f, args)
            if *f == id
                && let Field(i) = e[args[0]] =>
        {
            Some(i)
        }
        _ => None,
    };
    match &e[node] {
        Resolved(f, args)
            if args.len() == usize::from(fields)
                && args
                    .iter()
                    .enumerate()
                    .all(|(i, &arg)| field(arg) == Some(i)) =>
        {
            Some(Join::Call(*f))
        }
        Binary(Bin::Add, a, b) => {
            let (left, right) = (field(*a)?, field(*b)?);
            (left != right).then_some(Join::Add(left, right))
        }
        _ => None,
    }
}

struct Plan<'s, 'a> {
    folds: &'s Folds,
    base: usize,
    ids: HashMap<(usize, Join), usize>,
    funs: Vec<Fun<'a>>,
    e: &'s mut Vec<Expr<'a>>,
}

impl<'s, 'a> Plan<'s, 'a> {
    fn new(folds: &'s Folds, base: usize, e: &'s mut Vec<Expr<'a>>) -> Self {
        Self {
            folds,
            base,
            e,
            ids: HashMap::new(),
            funs: vec![],
        }
    }

    fn add(&mut self, expr: Expr<'a>) -> usize {
        self.e.push(expr);
        self.e.len() - 1
    }

    fn view(&mut self, term: &Term, builder: usize, inputs: &[usize]) -> Option<usize> {
        let expr = match term {
            Term::Num(n) => Num(*n),
            Term::Binary(op, l, r) => Binary(
                *op,
                self.view(l, builder, inputs)?,
                self.view(r, builder, inputs)?,
            ),
            Term::Call(f, args) if matches!(args.as_slice(), [Term::Param(0)]) => {
                return self.apply(builder, inputs, *self.folds.readers.get(f)?);
            }
            _ => return None,
        };
        Some(self.add(expr))
    }

    fn apply(&mut self, builder: usize, inputs: &[usize], join: Join) -> Option<usize> {
        let key = (builder, join);
        let id = if let Some(&id) = self.ids.get(&key) {
            id
        } else {
            if self.ids.len() >= 16 {
                return None;
            }
            let (arity, rule) = self.folds.builders.get(&builder)?;
            let slot = self.funs.len();
            let id = self.base + slot;
            self.ids.insert(key, id);
            self.funs.push(Fun {
                name: "fold",
                params: vec![""; *arity],
                body: 0,
                owned: 0,
            });
            self.funs[slot].body = self.build(rule, join)?;
            id
        };
        Some(self.add(Resolved(id, inputs.to_vec())))
    }

    fn build(&mut self, term: &Term, join: Join) -> Option<usize> {
        let mut sub = |node: &Term| self.build(node, join);
        let expr = match term {
            Term::Num(n) => Num(*n),
            Term::Param(i) => Param(*i),
            Term::If(p, l, r) => If(sub(p)?, sub(l)?, sub(r)?),
            Term::Binary(op, l, r) => Binary(*op, sub(l)?, sub(r)?),
            Term::Call(f, args) => {
                let inputs = args.iter().map(sub).collect::<Option<Vec<_>>>()?;
                return self.apply(*f, &inputs, join);
            }
            Term::Make(fields) => match join {
                Join::Call(f) => Resolved(f, fields.iter().map(sub).collect::<Option<_>>()?),
                Join::Add(i, j) => Binary(Bin::Add, sub(&fields[i])?, sub(&fields[j])?),
            },
        };
        Some(self.add(expr))
    }
}
