//! A counted walk reading adjacent elements carries the overlapping values.
//! Check the counts at every call site, even when the loop copy already exists.

use super::{
    Arm, Atom, Body, ConstantView, DropRead, Element, Expr, ExprId, FnId, Indexed, Local, Program,
    Scope, Site, TypeShape, copy, type_shape, walk,
};

pub(super) struct Window {
    count: usize,
    index: usize,
    saved: Vec<ExprId>,
    next: ExprId,
}

impl Indexed<'_> {
    pub(super) fn window(
        &mut self,
        body: Body,
        base: usize,
        made: ExprId,
        call: ExprId,
        list: usize,
    ) -> Option<Window> {
        let Expr::Call(producer, inputs) = self.program.expr(made) else {
            return None;
        };
        let shape = self.producer(producer)?;
        let p = &*self.program;
        let Expr::Call(reader, args) = p.expr(call) else {
            return None;
        };
        if !self.pure.get(reader.index()).copied()? || self.recognised.is_recognised(reader) {
            return None;
        }

        let window = self.adjacent(reader, list)?;
        let bound = |a: Atom| walk::bound(p, body, base, a.0.index()).map(|e| p.expr(e));
        let args = p.atoms(args);
        let Expr::Static(start) = bound(args[window.index])? else {
            return None;
        };
        if !matches!(p.constant(start).view(), ConstantView::Natural(n) if n.try_u64()==Ok(0)) {
            return None;
        }
        let checked = |a| match bound(a)? {
            Expr::Call(f, x) if crate::split::as_length(p, f) => Some(p.atoms(x)[0]),
            _ => None,
        };
        let size = checked(p.atoms(inputs)[shape.count])?;
        let steps = checked(args[window.count])?;
        if self.offset(body, base, size, steps)? != u64::try_from(window.saved.len()).ok()? {
            return None;
        }
        if !uninterrupted(p, body, made, call) {
            return None;
        }
        self.total_elements(producer, &shape)?;
        Some(window)
    }

    // Purity alone allows divergence. Only move total element computations.
    fn total_elements(&self, producer: FnId, shape: &super::Producer) -> Option<()> {
        let p = &*self.program;
        let params = p.params(producer);
        let step = super::step_of(p, producer, params[shape.count]);
        let mut fixed = shape.up.iter().map(|up| !up).collect::<Vec<_>>();
        fixed[shape.acc] = false;
        fixed[shape.count] = false;
        fixed.push(false);
        for &e in p.bindings(step.bindings) {
            let invariant = match p.expr(e) {
                Expr::Static(_) => true,
                Expr::Call(f, args)
                    if matches!(self.recognised.operations.get(f.index()), Some(Some(_))) =>
                {
                    p.atoms(args).iter().all(|a| fixed[a.0.index()])
                }
                _ => false,
            };
            fixed.push(invariant);
        }
        self.counted_elements(producer, shape, |e, f, args| {
            if !p.bindings(step.bindings).contains(&e) {
                return false;
            }
            // The first row checks the width even for an empty reader. Later
            // rows can only repeat that same successful check.
            if crate::split::as_length(p, f) {
                return p
                    .atoms(args)
                    .iter()
                    .all(|a| fixed.get(a.0.index()) == Some(&true));
            }
            let Some(row) = self.find_producer(f) else {
                return false;
            };
            let inputs = p.atoms(args);
            self.empty(f, row.acc, step, params.len() + 1, inputs[row.acc])
                && self.counted_elements(f, &row, |_, _, _| false).is_some()
        })
    }

    fn counted_elements(
        &self,
        producer: FnId,
        shape: &super::Producer,
        mut nested: impl FnMut(ExprId, FnId, crate::Range) -> bool,
    ) -> Option<()> {
        let p = &*self.program;
        let source = p.function(producer).body()?;
        let params = p.params(producer);
        let step = super::step_of(p, producer, params[shape.count]);
        let Expr::Call(_, args) = p.expr(step.tail) else {
            return None;
        };
        let output = p.atoms(args)[shape.acc];
        let append = walk::bound(p, step, params.len() + 1, output.0.index())?;
        walk::within(p, source)
            .all(|e| match p.expr(e) {
                Expr::Call(f, args) => {
                    e == step.tail
                        || e == append
                        || matches!(self.recognised.operations.get(f.index()), Some(Some(_)))
                        || nested(e, f, args)
                }
                _ => true,
            })
            .then_some(())
    }

    fn adjacent(&self, reader: FnId, list: usize) -> Option<Window> {
        let p = &*self.program;
        let body = p.function(reader).body()?;
        let params = p.params(reader);
        let arity = params.len();
        let Countdown { count, step, args } = countdown(p, reader, body)?;
        let args = p.atoms(args);
        let reads = self.list_reads(reader, body, list)?;
        if args[list].0.index() != list
            || reads.reader.length.is_some()
            || !(2..=3).contains(&reads.drops.len())
        {
            return None;
        }
        let start = reads
            .drops
            .iter()
            .find(|d| d.position.0.index() < arity)?
            .position;
        let index = start.0.index();
        if !self.one_more(step, arity + 1, args[index], index) {
            return None;
        }
        let seq = crate::sequence::sequence(p, params[list])?;
        let mut slots = vec![None; reads.drops.len()];
        for read in &reads.drops {
            let offset =
                usize::try_from(self.offset(step, arity + 1, read.position, start)?).ok()?;
            *slots.get_mut(offset)? = Some(head_only(p, step, arity + 1, seq, read)?);
        }
        let next = slots.pop()??;
        let saved = slots.into_iter().collect::<Option<Vec<_>>>()?;
        Some(Window {
            count,
            index,
            saved,
            next,
        })
    }
}

fn uninterrupted(p: &Program, body: Body, made: ExprId, call: ExprId) -> bool {
    // A row may check its width. Keep that check ahead of any
    // intervening effect or call that might never return.
    let mut between = p
        .bindings(body.bindings)
        .iter()
        .skip_while(|&&e| e != made)
        .skip(1)
        .take_while(|&&e| e != call);
    !between.any(|&e| match p.expr(e) {
        Expr::Call(f, _) => !crate::split::as_length(p, f),
        Expr::Match(..) => true,
        _ => false,
    })
}

pub(super) struct Countdown {
    pub count: usize,
    pub step: Body,
    pub args: crate::Range,
}

pub(super) fn countdown(p: &Program, reader: FnId, body: Body) -> Option<Countdown> {
    let params = p.params(reader);
    let arity = params.len();
    let walk::TopMatch {
        subject: count,
        arms,
    } = walk::top_match(p, body)?;
    let TypeShape::Natural { empty, push, .. } = type_shape(p, params[count]) else {
        return None;
    };
    let [_, step] = walk::split_arms(p, arms, empty, push)?;
    // Destructuring a product does not introduce an early exit.
    let mut tail = step.body.tail;
    while let Expr::Match(_, arms) = p.expr(tail) {
        let [only] = p.arms(arms) else { return None };
        tail = only.body.tail;
    }
    let Expr::Call(f, actual) = p.expr(tail) else {
        return None;
    };
    let args = p.atoms(actual);
    if f != reader
        || args[count].0.index() != arity
        || walk::within(p, body)
            .any(|e| e != tail && matches!(p.expr(e),Expr::Call(id,_) if id==reader))
    {
        return None;
    }
    Some(Countdown {
        count,
        step: step.body,
        args: actual,
    })
}

// A sibling arm can bind the same local. Require all drops in the step
// itself, each followed by one match that ignores the remaining list.
fn head_only(
    p: &Program,
    step: Body,
    base: usize,
    seq: crate::sequence::SequenceConstructors,
    read: &DropRead,
) -> Option<ExprId> {
    let level = read.level;
    let at = level.checked_sub(base)?;
    let bindings = p.bindings(step.bindings);
    if *bindings.get(at)? != read.expr {
        return None;
    }
    let Expr::Match(on, arms) = p.expr(*bindings.get(at + 1)?) else {
        return None;
    };
    let [_, cons] = walk::split_arms(p, arms, seq.empty, seq.push)?;
    (on.0.index() == level
        && walk::reads(p, walk::within(p, step), level) == 1
        && walk::reads(p, walk::within(p, cons.body), level + 1 + seq.recursive) == 0)
        .then_some(read.expr)
}

pub(super) struct Inputs {
    pub id: FnId,
    pub element: Element,
    pub locals: Vec<Atom>,
    pub kept: Vec<Atom>,
    pub count: Atom,
}

impl Inputs {
    fn at(&self, p: &mut Program, index: Atom) -> Expr {
        let mut xs = self.kept.clone();
        xs.push(index);
        Expr::Call(self.element.id, p.terms.store_atoms(xs.into_iter()))
    }

    fn shift(
        &self,
        p: &mut Program,
        site: &Site,
        xs: crate::Range,
        shifted: &mut impl Iterator<Item = Atom>,
    ) -> crate::Range {
        let mut args = self.arguments(p);
        for (i, &arg) in p.atoms(xs).iter().enumerate() {
            if i != site.list {
                args[self.locals[i].0.index()] = arg;
            }
        }
        args[self.count.0.index()] = shifted.next().expect("next element before the tail call");
        args.extend(shifted);
        p.terms.store_atoms(args.into_iter())
    }

    fn arguments(&self, p: &Program) -> Vec<Atom> {
        (0..p.params(self.id).len())
            .map(|i| Atom(Local::at(i)))
            .collect()
    }
}

impl Window {
    pub(super) fn build(&self, p: &mut Program, site: &Site, inputs: &Inputs) -> FnId {
        let mut types = p.params(inputs.id).to_vec();
        // The loop carries the previous element in place of the producer length.
        let item = p.function(inputs.element.id).result;
        types[inputs.count.0.index()] = item;
        types.extend(std::iter::repeat_n(item, self.saved.len() - 1));
        let name = format!("{}.window", p.name(p.function(inputs.id).name));
        let loop_id = p.declare(&name, &types, p.function(inputs.id).result);
        self.entry(p, inputs, loop_id);
        self.advance(p, site, inputs, loop_id);
        loop_id
    }

    fn entry(&self, p: &mut Program, inputs: &Inputs, loop_id: FnId) {
        let mut args = inputs.arguments(p);
        let mut scope = Scope::at(args.len());
        let count = inputs.count;
        let steps = inputs.locals[self.count].0.index();
        let ty = p.params(inputs.id)[steps];
        for offset in 0..self.saved.len() {
            let slot = if offset == 0 {
                count.0.index()
            } else {
                args.push(count);
                args.len() - 1
            };
            let index = if offset == 0 {
                inputs.locals[self.index]
            } else {
                let n = p
                    .intern_number(ty, u64::try_from(offset).expect("small offset"))
                    .expect("small window offset");
                copy::push(p, &mut scope, Expr::Static(n))
            };
            let seed = inputs.at(p, index);
            args[slot] = copy::push(p, &mut scope, seed);
            args[steps] = predecessor(
                p,
                &mut scope,
                ty,
                if offset == 0 { count } else { args[steps] },
            );
        }
        let first = p.terms.store_atoms(args.into_iter());
        let result = copy::push(p, &mut scope, Expr::Call(loop_id, first));
        let entry = copy::close(p, scope, result);
        p.replace_body(inputs.id, entry);
    }

    fn advance(&self, p: &mut Program, site: &Site, inputs: &Inputs, loop_id: FnId) {
        let seq = crate::sequence::sequence(p, p.params(site.reader)[site.list])
            .expect("reader sequence");
        let body = p.function(site.reader).body().expect("a reader");
        let mut saved = vec![inputs.count];
        saved.extend(
            (p.params(inputs.id).len()..p.params(loop_id).len()).map(|i| Atom(Local::at(i))),
        );
        let mut fresh = None;
        let mut edit = |p: &mut Program, scope: &mut Scope, e: ExprId, expr: Expr| {
            let Expr::Call(f, xs) = expr else { return expr };
            if f == site.reader {
                let mut shifted = saved.iter().copied().skip(1).chain(fresh);
                let args = inputs.shift(p, site, xs, &mut shifted);
                return Expr::Call(loop_id, args);
            }
            let head = if let Some(slot) = self.saved.iter().position(|&read| read == e) {
                saved[slot]
            } else if e == self.next {
                let call = inputs.at(p, p.atoms(xs)[1]);
                let item = copy::push(p, scope, call);
                fresh = Some(item);
                item
            } else {
                return expr;
            };
            let none = p.terms.store_atoms(std::iter::empty());
            let rest = copy::push(p, scope, Expr::Con(seq.empty, none));
            let mut fields = [head; 2];
            fields[seq.recursive] = rest;
            Expr::Con(seq.push, p.terms.store_atoms(fields.into_iter()))
        };
        let copied = copy::body(
            p,
            body,
            inputs.locals.clone(),
            p.params(loop_id).len(),
            Some(&mut edit),
        );
        p.replace_body(loop_id, copied);
    }
}

// Consume the checked producer length so the target's size check survives.
fn predecessor(p: &mut Program, scope: &mut Scope, ty: crate::TypeId, count: Atom) -> Atom {
    let TypeShape::Natural { empty, push, .. } = type_shape(p, ty) else {
        unreachable!()
    };
    let mut arms = [empty, push].map(|ctor| {
        let value = if ctor == empty {
            count
        } else {
            Atom(Local::at(scope.level))
        };
        let tail = p.terms.push(Expr::Atom(value));
        Arm {
            ctor,
            body: p.terms.store_body(&[], tail),
        }
    });
    arms.sort_by_key(|arm| p.tag(arm.ctor));
    let arms = p.terms.store_arms(&arms);
    copy::push(p, scope, Expr::Match(count, arms))
}
