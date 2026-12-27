//! Summaries for uniform trees. A reader can add a constant and a multiple
//! of the label at every node. All children of a builder at depth d have
//! the same value at depth d - 1, so one scalar per level suffices.

use super::{Bin, Data, Expr, Front};
use Bin::{Add, Eq, Mul, Sub};
use Expr::{Binary, Empty, Field, Node, Num, Param, Resolved};

#[derive(Clone, Copy)]
pub(super) enum Fact {
    Repeat,
    Uniform,
    Offset,
    Fold(u32, i64, i64), // child traversals, label coefficient, constant
    Select(usize, usize),
    Chain,
    Progression(i64),
    Head,
    Accumulate,
}
use Fact::{Accumulate, Chain, Fold, Head, Offset, Progression, Repeat, Select, Uniform};

impl<'a> Front<'a, '_> {
    pub(super) fn fact(&self, id: usize, arity: usize, body: usize) -> Option<Fact> {
        let data = self.data?;
        let e = &self.out.exprs;
        match e[body] {
            Expr::If(test, base, step) => {
                let Binary(Eq, n, z) = e[test] else {
                    return None;
                };
                if !matches!((&e[n], &e[z]), (Param(0), Num(0))) {
                    return None;
                }
                match (arity, &e[base]) {
                    (1, Empty) if self.uniform(id, step) => Some(Uniform),
                    (2, Param(1)) if self.chain(id, step) => Some(Chain),
                    (3, Param(2)) => progression(e, id, step),
                    _ => None,
                }
            }
            Node(ref args, _) if arity == 1 && args.iter().all(|&v| matches!(e[v], Param(0))) => {
                Some(Repeat)
            }
            Expr::Case { empty, node, .. } => case(e, data, id, arity, empty, node),
            _ if arity == 1 => self.compose(body),
            _ => None,
        }
    }

    // Preserve sharing when a tree escapes fusion. An additive reader can
    // visit equal child pointers once, even on a partially rebuilt path.
    pub(super) fn share(&mut self, id: usize, body: usize) {
        let Some(data) = self.data else { return };
        let (left, right, label) = match data.mask {
            0b011 => (0, 1, 2),
            0b101 => (0, 2, 1),
            0b110 => (1, 2, 0),
            _ => return,
        };
        let e = &mut self.out.exprs;
        match (self.instances[id].fact, &e[body]) {
            (Some(Uniform), Expr::If(_, _, step)) => {
                let step = *step;
                if let Node(fields, _) = &e[step] {
                    e[step] = Expr::Uniform(fields[left], data.mask, data.fields);
                }
            }
            (Some(Fold(2, weight, bias)), Expr::Case { node, .. }) => {
                let slow = *node;
                let a = self.add(Field(left));
                let b = self.add(Field(right));
                let same = self.add(Binary(Eq, a, b));
                let once = self.add(Resolved(id, vec![a]));
                let two = self.add(Num(2));
                let twice = self.add(Binary(Mul, once, two));
                let mut value = self.add(Num(bias));
                if weight != 0 {
                    let label = self.add(Field(label));
                    let w = self.add(Num(weight));
                    let term = self.add(Binary(Mul, label, w));
                    value = self.add(Binary(Add, value, term));
                }
                let fast = self.add(Binary(Add, value, twice));
                let choice = self.add(Expr::If(same, fast, slow));
                if let Expr::Case { node, .. } = &mut self.out.exprs[body] {
                    *node = choice;
                }
            }
            _ => {}
        }
    }

    fn uniform(&self, id: usize, step: usize) -> bool {
        let e = &self.out.exprs;
        let child = |v: usize| matches!(&e[v],Resolved(f,args) if *f==id && decrement(e,args[0]));
        match &e[step] {
            Resolved(f, args) => matches!(self.instances[*f].fact, Some(Repeat)) && child(args[0]),
            Node(args, mask) => args.iter().enumerate().all(|(i, &v)| {
                if mask & (1 << i) == 0 {
                    matches!(e[v], Param(0))
                } else {
                    child(v)
                }
            }),
            _ => false,
        }
    }

    fn chain(&self, id: usize, step: usize) -> bool {
        let e = &self.out.exprs;
        let Resolved(f, args) = &e[step] else {
            return false;
        };
        *f == id
            && decrement(e, args[0])
            && matches!(&e[args[1]], Node(fields,mask)
            if mask.is_power_of_two() && fields.iter().enumerate().all(|(i,&v)|
                matches!(e[v],Param(p) if p==usize::from(mask & (1<<i)!=0))))
    }

    // Combine traversals of the same parameter, including a uniform change
    // to every label. Refuse any additional work we cannot account for.
    fn compose(&self, v: usize) -> Option<Fact> {
        let e = &self.out.exprs;
        if let Binary(Add, left, right) = e[v] {
            let Fold(width, a, b) = self.compose(left)? else {
                return None;
            };
            let Fold(other, weight, bias) = self.compose(right)? else {
                return None;
            };
            return (width == other).then_some(Fold(
                width,
                a.wrapping_add(weight),
                b.wrapping_add(bias),
            ));
        }
        let Resolved(target, args) = &e[v] else {
            return None;
        };
        let Fold(width, a, b) = self.instances[*target].fact? else {
            return None;
        };
        match &e[args[0]] {
            Param(0) => Some(Fold(width, a, b)),
            Resolved(map, fields)
                if matches!(self.instances[*map].fact, Some(Offset))
                    && matches!(e[fields[0]], Param(0)) =>
            {
                let Num(shift) = e[fields[1]] else {
                    return None;
                };
                Some(Fold(width, a, b.wrapping_add(shift.wrapping_mul(a))))
            }
            _ => None,
        }
    }

    // Duplicating a count is cheap and safe for simple scalar operands.
    fn depth(&self, value: usize) -> Option<usize> {
        let e = &self.out.exprs;
        let Resolved(builder, inputs) = &e[value] else {
            return None;
        };
        let Uniform = self.instances[*builder].fact? else {
            return None;
        };
        let atom = |i: usize| matches!(e[i], Param(_) | Num(_) | Expr::Argc(_));
        let n = inputs[0];
        (atom(n) || matches!(e[n],Binary(_,a,b) if atom(a)&&atom(b))).then_some(n)
    }

    pub(super) fn fuse(&mut self, target: usize, args: &[usize]) -> Option<Expr<'a>> {
        let action = self.instances[target].fact?;
        let e = &self.out.exprs;
        let Resolved(builder, inputs) = &e[*args.first()?] else {
            return None;
        };
        let builder = self.instances[*builder].fact?;
        if let (Fold(width, weight, bias), Select(left, right)) = (action, builder) {
            let Node(fields, _) = &e[inputs[0]] else {
                return None;
            };
            let yes = self.depth(fields[left])?;
            let no = self.depth(fields[right])?;
            let test = inputs[1];
            // The source evaluates both children. Preserve that behavior
            // when either count could fail to reach zero.
            let depth = self.add(Expr::If(test, yes, no));
            let levels = self.add(Expr::Levels(depth, width, weight, bias));
            let sum = self.add(Expr::Sum(levels));
            let zero = self.add(Num(0));
            let slow = self.add(Resolved(target, args.to_vec()));
            let first = self.add(Binary(Bin::Ge, yes, zero));
            let second = self.add(Binary(Bin::Ge, no, zero));
            let guarded = self.add(Expr::If(second, sum, slow));
            return Some(Expr::If(first, guarded, slow));
        }
        self.series(action, builder, args)
    }

    fn series(&mut self, action: Fact, builder: Fact, args: &[usize]) -> Option<Expr<'a>> {
        let e = &self.out.exprs;
        let Resolved(_, inputs) = &e[args[0]] else {
            return None;
        };
        let n = inputs[0];
        if !positive(e, n) {
            return None;
        }
        let (fanout, weight, bias) = match (action, builder) {
            (Fold(width, a, b), Uniform) => (width, a, b),
            (Accumulate, Chain)
                if matches!(e[inputs[1]], Empty) && matches!(e[args[1]], Num(0)) =>
            {
                (1, 1, 0)
            }
            (Head, Progression(step)) if matches!(e[inputs[2]], Empty) => {
                // After n prepends the last value produced is the head.
                let first = inputs[1];
                let one = self.add(Num(1));
                let last = self.add(Binary(Sub, n, one));
                let stride = self.add(Num(step));
                let delta = self.add(Binary(Mul, last, stride));
                return Some(Binary(Add, first, delta));
            }
            _ => return None,
        };
        let levels = self.add(Expr::Levels(n, fanout, weight, bias));
        Some(Expr::Sum(levels))
    }
}

const fn decrement(e: &[Expr<'_>], v: usize) -> bool {
    matches!(e[v], Binary(Sub,n,one) if matches!((&e[n],&e[one]),(Param(0),Num(1))))
}

fn reader(e: &[Expr<'_>], v: usize, id: usize, seen: &mut u8) -> Option<(i64, i64)> {
    match &e[v] {
        Binary(Add, left, right) => {
            let (a, b) = reader(e, *left, id, seen)?;
            let (weight, bias) = reader(e, *right, id, seen)?;
            Some((a.wrapping_add(weight), b.wrapping_add(bias)))
        }
        Field(_) => Some((1, 0)),
        Num(k) => Some((0, *k)),
        Resolved(f, args) if *f == id => {
            let Field(i) = e[args[0]] else { return None };
            if *seen & (1 << i) != 0 {
                return None;
            }
            *seen |= 1 << i;
            Some((0, 0))
        }
        _ => None,
    }
}

fn offset(e: &[Expr<'_>], id: usize, node: usize, data: Data<'_>) -> bool {
    let Node(args, _) = &e[node] else {
        return false;
    };
    args.iter().enumerate().all(|(i, &v)| {
        let (field, by) = match &e[v] {
            Binary(Add, f, k) if data.mask & (1 << i) == 0 => (*f, *k),
            Resolved(target, children) if *target == id => (children[0], children[1]),
            _ => return false,
        };
        matches!(e[field],Field(j) if j==i) && matches!(e[by], Param(1))
    })
}

fn accumulator(e: &[Expr<'_>], id: usize, node: usize, data: Data<'_>) -> bool {
    let Resolved(target, args) = &e[node] else {
        return false;
    };
    *target == id
        && matches!(e[args[0]],Field(i) if data.mask==1<<i)
        && matches!(e[args[1]],Binary(Add,a,x) if matches!(e[a],Param(1)) && matches!(e[x],Field(_)))
}

// The source recursion tests for zero. Linux argc fits a signed int.
const fn positive(e: &[Expr<'_>], n: usize) -> bool {
    match e[n] {
        Expr::Argc(_) | Num(1..) => true,
        Binary(Mul, x, y) => {
            matches!(e[x], Expr::Argc(_)) && matches!(e[y], Num(1..=2_147_483_647))
        }
        _ => false,
    }
}

fn progression(e: &[Expr<'_>], id: usize, step: usize) -> Option<Fact> {
    let Resolved(target, args) = &e[step] else {
        return None;
    };
    if *target != id {
        return None;
    }
    let Binary(Add, x, by) = e[args[1]] else {
        return None;
    };
    let Num(stride) = e[by] else { return None };
    let Node(fields, mask) = &e[args[2]] else {
        return None;
    };
    (decrement(e, args[0])
        && matches!(e[x], Param(1))
        && mask.is_power_of_two()
        && fields
            .iter()
            .enumerate()
            .all(|(i, &v)| matches!(e[v],Param(p) if p==1+usize::from(mask & (1<<i)!=0))))
    .then_some(Progression(stride))
}

fn case(
    e: &[Expr<'_>],
    data: Data<'_>,
    id: usize,
    arity: usize,
    empty: usize,
    node: usize,
) -> Option<Fact> {
    match (arity, &e[empty]) {
        (1, Num(0)) if matches!(e[node], Field(_)) => Some(Head),
        (1, Num(0)) => {
            let mut seen = 0;
            let (a, b) = reader(e, node, id, &mut seen)?;
            Some(Fold(seen.count_ones(), a, b))
        }
        (2, Empty)
            if let Expr::If(test, yes, no) = e[node]
                && matches!(e[test], Param(1))
                && let (Field(left), Field(right)) = (&e[yes], &e[no])
                && left != right
                && data.fields == 2 =>
        {
            Some(Select(*left, *right))
        }
        (2, Empty) if offset(e, id, node, data) => Some(Offset),
        (2, Param(1)) if accumulator(e, id, node, data) => Some(Accumulate),
        _ => None,
    }
}
