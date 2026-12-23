//! An element written over twice, written once.
//!
//! ```text
//! once = replace(list, index, changed)
//! match drop(once, index)                 match drop(list, index)
//!   nil => once                      =>     nil => list
//!   cons(found, _) =>                       cons(_, _) =>
//!     replace(once, index, f(found))          replace(list, index, f(changed))
//! ```
//!
//! A record updated a field at a time is written back to its list at each
//! step and read again for the next. Besides the writing, the list then
//! holds what the next step is about to change, which has to copy it.
//!
//! The first write goes where every use of its list is one of these: reading
//! the element back, which is what was written, or writing it over again. A
//! branch that wants the list for anything else makes the write itself, so
//! no path writes the list more often than it did.
//!
//! A write that leaves nothing where a list was is how an element is taken
//! out to be changed, and stays.

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::scoped::{self, Origin};
use super::sequence::sequence;
use super::vacate::{exprs, holds_storage};
use super::walk::{nested, operands, reads, within};
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation, TypeId,
};

/// The most writes of one element made one, one a round: each is known to
/// be in the list once the match before it is resolved.
const ROUNDS: usize = 8;

/// Write each element once that is written over twice.
pub(crate) fn rewritten(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut ids: Vec<_> = (0..program.functions().len())
        .map(FnId::at)
        .filter(|&id| !recognised.is_recognised(id) && writes_twice(program, &recognised, id))
        .collect();
    for _ in 0..ROUNDS {
        // Reading an element back is only seen where the match around it
        // that found the element there resolves the one that does.
        super::normalize::resimplify(program, &ids);
        let mut bodies = Vec::new();
        ids.retain(|&id| {
            let body = program.function(id).body().expect("a body that writes");
            let arity = program.params(id).len();
            let mut writer = Writer {
                program,
                recognised: &recognised,
                origins: vec![Origin::Parameter; arity],
                locals: (0..arity).map(|at| Atom(Local::at(at))).collect(),
                put_off: Vec::new(),
                onward: Vec::new(),
                changed: false,
            };
            let mut scope = Scope::at(arity);
            let result = writer.body(body, &mut scope);
            let changed = writer.changed;
            if changed {
                bodies.push(FunctionBody::new(id, copy::close(program, scope, result)));
            }
            changed
        });
        if ids.is_empty() {
            return;
        }
        program.replace_bodies(bodies);
    }
}

fn writes_twice(program: &Program, recognised: &Recognised, id: FnId) -> bool {
    let Some(body) = program.function(id).body() else {
        return false;
    };
    let writes = within(program, body).filter(|&expr| {
        matches!(program.expr(expr), Expr::Call(callee, _)
            if recognised.sequences[callee.index()] == Some(SequenceOperation::Replace))
    });
    writes.take(2).count() == 2
}

/// A write not made yet. Until it is, the list it was to be made to stands
/// for the one it answers.
#[derive(Clone, Copy)]
struct Write {
    /// The list it answers.
    local: Atom,
    expr: ExprId,
    index: Atom,
    /// What is written, in the body being written.
    value: Atom,
}

/// What a body does with the list a write answers.
#[derive(Clone, Copy, Default)]
struct Uses {
    /// It needs the list written, itself and not only in a branch.
    whole: bool,
    /// A branch in it does.
    branched: bool,
    /// It writes the element over on some path.
    over: bool,
}

struct Writer<'a> {
    program: &'a mut Program,
    recognised: &'a Recognised,
    origins: Vec<Origin>,
    /// What stands for each local of the body being read.
    locals: Vec<Atom>,
    put_off: Vec<Write>,
    /// What is left of the list a write put off answers from its element on.
    onward: Vec<(Atom, Write)>,
    changed: bool,
}

impl Writer<'_> {
    fn body(&mut self, body: Body, scope: &mut Scope) -> Atom {
        let (outer, onward) = (self.origins.len(), self.onward.len());
        let exprs = exprs(self.program, body);
        self.make_needed(&exprs, scope);
        for (at, &expr) in exprs.iter().enumerate() {
            let stands = self.stands(expr, &exprs[at + 1..], scope);
            self.origins.push(Origin::Binding(expr));
            self.locals.push(stands);
        }
        let result = *self.locals.last().expect("a body has a tail");
        self.origins.truncate(outer);
        self.locals.truncate(outer);
        self.onward.truncate(onward);
        result
    }

    /// Makes each write put off whose list `exprs` need.
    fn make_needed(&mut self, exprs: &[ExprId], scope: &mut Scope) {
        for write in self.put_off.clone() {
            if self.uses(write, exprs, &mut Vec::new()).whole {
                let made = self.write(write.expr, scope);
                self.locals[write.local.0.index()] = made;
                self.put_off.retain(|other| other.local != write.local);
            }
        }
    }

    /// What stands for `expr`, before `later`: itself copied, or the list a
    /// write put off was to be made to.
    fn stands(&mut self, expr: ExprId, later: &[ExprId], scope: &mut Scope) -> Atom {
        let local = Atom(Local::at(self.origins.len()));
        if let Some([list, index, value]) = self.call(expr, SequenceOperation::Replace) {
            let write = Write {
                local,
                expr,
                index,
                value: self.locals[value.0.index()],
            };
            if self.is_put_off(write, later) {
                self.changed = true;
                self.put_off.push(write);
                return self.locals[list.0.index()];
            }
        }
        let mut put_off = self.put_off.iter();
        if let Some(&write) = put_off.find(|write| self.reads_back(expr, write)) {
            self.onward.push((local, write));
        }
        self.write(expr, scope)
    }

    /// Whether every use of the list `write` answers in `later` does as well
    /// with the one written to, and one writes the element over.
    fn is_put_off(&mut self, write: Write, later: &[ExprId]) -> bool {
        let Expr::Call(replace, args) = self.program.expr(write.expr) else {
            return false;
        };
        let element = self.program.params(replace)[2];
        if self.takes_out(self.program.atoms(args)[2], element) {
            return false;
        }
        self.origins.push(Origin::Binding(write.expr));
        let uses = self.uses(write, later, &mut Vec::new());
        self.origins.pop();
        uses.over && !uses.whole
    }

    /// What `exprs`, which stand at this level, do with the list `write`
    /// answers, `onward` what is left of it from the element on.
    fn uses(&mut self, write: Write, exprs: &[ExprId], onward: &mut Vec<Atom>) -> Uses {
        let (level, known) = (self.origins.len(), onward.len());
        let mut uses = Uses::default();
        for &expr in exprs {
            let here = self.uses_in(write, expr, onward);
            let held = nested(self.program, [expr]);
            let read = reads(self.program, held, write.local.0.index()) > 0;
            // Made in a branch before this, it would be made twice, and
            // past being written over, the list is copied whichever it is.
            uses.whole |= here.whole || (read && (uses.branched || uses.over));
            uses.branched |= here.branched;
            uses.over |= here.over;
            self.origins.push(Origin::Binding(expr));
        }
        self.origins.truncate(level);
        onward.truncate(known);
        uses
    }

    fn uses_in(&mut self, write: Write, expr: ExprId, onward: &mut Vec<Atom>) -> Uses {
        if self.reads_back(expr, &write) {
            onward.push(Atom(Local::at(self.origins.len())));
            return Uses::default();
        }
        if let Expr::Match(on, arms) = self.program.expr(expr)
            && on != write.local
        {
            return self.uses_in_arms(write, expr, arms, onward);
        }
        let mut uses = Uses::default();
        if let Some([list, index, value]) = self.call(expr, SequenceOperation::Replace)
            && list == write.local
            && self.same(index, write.index)
        {
            uses.over = true;
            uses.whole = value == list || onward.contains(&value);
        } else {
            uses.whole = operands(self.program, expr)
                .any(|atom| atom == write.local || onward.contains(&atom));
        }
        uses
    }

    fn uses_in_arms(
        &mut self,
        write: Write,
        matched: ExprId,
        arms: Range,
        onward: &mut Vec<Atom>,
    ) -> Uses {
        let level = self.origins.len();
        let mut uses = Uses::default();
        for arm in self.program.arms(arms).to_vec() {
            // Past its end, nothing was written to the list.
            if onward.contains(&self.on(matched)) && self.element(arm).is_none() {
                continue;
            }
            scoped::enter(self.program, &mut self.origins, matched, arm);
            let within = self.uses(write, &exprs(self.program, arm.body), onward);
            uses.branched |= within.whole || within.branched;
            uses.over |= within.over && !within.whole;
            self.origins.truncate(level);
        }
        uses
    }

    /// Copies `expr`, answering what stands for it.
    fn write(&mut self, expr: ExprId, scope: &mut Scope) -> Atom {
        let Expr::Match(on, arms) = self.program.expr(expr) else {
            return copy::expr(self.program, expr, &self.locals, scope, None);
        };
        let outer = self.program.terms.write_at(self.program.terms.line(expr));
        let mut copied = Vec::new();
        for arm in self.program.arms(arms).to_vec() {
            copied.push(self.arm(expr, arm, scope.level));
        }
        let arms = self.program.terms.store_arms(&copied);
        let matched = Expr::Match(self.locals[on.0.index()], arms);
        let local = copy::push(self.program, scope, matched);
        self.program.terms.resume(outer);
        local
    }

    fn arm(&mut self, matched: ExprId, arm: Arm, level: usize) -> Arm {
        let (locals, put_off) = (self.locals.clone(), self.put_off.clone());
        let fields = self.program.fields(arm.ctor).len();
        self.locals
            .extend((0..fields).map(|at| Atom(Local::at(level + at))));
        let on = self.on(matched);
        if let Some(&(_, write)) = self.onward.iter().find(|&&(onward, _)| onward == on) {
            match self.element(arm) {
                Some(element) => self.locals[locals.len() + element] = write.value,
                // Nothing was there to write over.
                None => self.put_off.retain(|other| other.local != write.local),
            }
        }
        scoped::enter(self.program, &mut self.origins, matched, arm);
        let mut scope = Scope::at(level + fields);
        let result = self.body(arm.body, &mut scope);
        let body = copy::close(self.program, scope, result);
        self.origins.truncate(locals.len());
        self.locals = locals;
        self.put_off = put_off;
        Arm { body, ..arm }
    }

    /// What the match `matched` takes apart.
    fn on(&self, matched: ExprId) -> Atom {
        let Expr::Match(on, _) = self.program.expr(matched) else {
            unreachable!("arms are a match's");
        };
        on
    }

    /// Which field of `arm` holds a list's first element, if it has one.
    fn element(&self, arm: Arm) -> Option<usize> {
        let list = sequence(self.program, self.program.ctor(arm.ctor).owner)?;
        (arm.ctor == list.push).then_some(1 - list.recursive)
    }

    /// Whether `expr` reads the list `write` answers from its element on.
    fn reads_back(&self, expr: ExprId, write: &Write) -> bool {
        self.call(expr, SequenceOperation::Drop)
            .is_some_and(|[list, count]| list == write.local && self.same(count, write.index))
    }

    fn same(&self, one: Atom, other: Atom) -> bool {
        scoped::same(self.program, &self.origins, one, other)
    }

    /// Whether `value` is a constant where a `ty` can hold a list or a tree,
    /// or is built with one there.
    fn takes_out(&self, value: Atom, ty: TypeId) -> bool {
        let Origin::Binding(wrote) = self.origins[value.0.index()] else {
            return false;
        };
        holds_storage(self.program, ty, &mut Vec::new())
            && match self.program.expr(wrote) {
                Expr::Static(_) => true,
                Expr::Con(ctor, args) => {
                    let args = self.program.atoms(args).iter();
                    let mut fields = args.zip(self.program.fields(ctor));
                    fields.len() == 0 || fields.any(|(&arg, &ty)| self.takes_out(arg, ty))
                }
                _ => false,
            }
    }

    fn call<const N: usize>(
        &self,
        expr: ExprId,
        operation: SequenceOperation,
    ) -> Option<[Atom; N]> {
        let Expr::Call(callee, args) = self.program.expr(expr) else {
            return None;
        };
        (self.recognised.sequences[callee.index()] == Some(operation))
            .then(|| self.program.atoms(args).try_into().ok())?
    }
}
