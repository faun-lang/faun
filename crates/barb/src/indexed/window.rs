//! A counted walk reading adjacent elements needs just one saved value.
//! Check the counts at every call site, even when the loop copy already exists.

use super::{
    Arm, Atom, Body, ConstantView, DropRead, Element, Expr, ExprId, FnId, Indexed, Local, Program,
    Scope, Site, TypeShape, copy, type_shape, walk,
};

pub(super) struct Window {
    count: usize,
    index: usize,
    current: ExprId,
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
        self.total_elements(producer, &shape)?;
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
        self.one_more(body, base, size, steps.0.index())
            .then_some(window)
    }

    // Purity alone allows divergence. Only move total element computations.
    fn total_elements(&self, producer: FnId, shape: &super::Producer) -> Option<()> {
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
                Expr::Call(f, _) => {
                    e == step.tail
                        || e == append
                        || matches!(self.recognised.operations.get(f.index()), Some(Some(_)))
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
        let (count, step) = countdown(p, reader, list, body)?;
        let Expr::Call(_, args) = p.expr(step.tail) else {
            unreachable!()
        };
        let args = p.atoms(args);
        let reads = self.list_reads(reader, body, list)?;
        let [a, b] = reads.drops.as_slice() else {
            return None;
        };
        let (current, next) = if a.position.0.index() < arity {
            (a, b)
        } else {
            (b, a)
        };
        let index = current.position.0.index();
        if reads.reader.length.is_some()
            || args.get(index) != Some(&next.position)
            || !self.one_more(step, arity + 1, next.position, index)
        {
            return None;
        }
        let seq = crate::sequence::sequence(p, params[list])?;
        let head = |read| head_only(p, step, arity + 1, seq, read);
        Some(Window {
            count,
            index,
            current: head(current)?,
            next: head(next)?,
        })
    }
}

fn countdown(p: &Program, reader: FnId, list: usize, body: Body) -> Option<(usize, Body)> {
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
    let Expr::Call(f, args) = p.expr(step.body.tail) else {
        return None;
    };
    let args = p.atoms(args);
    if f != reader
        || args[count].0.index() != arity
        || args[list].0.index() != list
        || walk::within(p, body)
            .any(|e| e != step.body.tail && matches!(p.expr(e),Expr::Call(id,_) if id==reader))
    {
        return None;
    }
    Some((count, step.body))
}

// A sibling arm can bind the same local. Require both drops in the step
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
        types[inputs.count.0.index()] = p.function(inputs.element.id).result;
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
        let seed = inputs.at(p, inputs.locals[self.index]);
        args[count.0.index()] = copy::push(p, &mut scope, seed);
        // Consume the checked producer length so the target's size check survives.
        let steps = inputs.locals[self.count].0.index();
        let TypeShape::Natural { empty, push, .. } = type_shape(p, p.params(inputs.id)[steps])
        else {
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
        args[steps] = copy::push(p, &mut scope, Expr::Match(count, arms));
        let first = p.terms.store_atoms(args.into_iter());
        let result = copy::push(p, &mut scope, Expr::Call(loop_id, first));
        let entry = copy::close(p, scope, result);
        p.replace_body(inputs.id, entry);
    }

    fn advance(&self, p: &mut Program, site: &Site, inputs: &Inputs, loop_id: FnId) {
        let seq = crate::sequence::sequence(p, p.params(site.reader)[site.list])
            .expect("reader sequence");
        let body = p.function(site.reader).body().expect("a reader");
        let mut fresh = None;
        let mut edit = |p: &mut Program, scope: &mut Scope, e: ExprId, expr: Expr| {
            let Expr::Call(f, xs) = expr else { return expr };
            if f == site.reader {
                let mut args = inputs.arguments(p);
                for (i, &arg) in p.atoms(xs).iter().enumerate() {
                    if i != site.list {
                        args[inputs.locals[i].0.index()] = arg;
                    }
                }
                args[inputs.count.0.index()] = fresh.expect("next element before the tail call");
                return Expr::Call(loop_id, p.terms.store_atoms(args.into_iter()));
            }
            let head = if e == self.current {
                inputs.count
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
