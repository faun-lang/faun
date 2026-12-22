//! Bytes a target reads onto nothing and a join puts after a list, read onto
//! that list.
//!
//! ```text
//! (chunk, n) = read!(h, [], room)      size = len(bytes)
//! .. bytes ++ chunk ..                 (all, n) = read!(h, bytes, room)
//! .. bytes ..                     =>   .. all ..
//! .. chunk ..                          .. take(all, size) ..
//!                                      .. drop(all, size) ..
//! ```
//!
//! Later uses of both lists are slices of the result, so the read is the
//! list's last use and machine IR can fill it in place. [`super::seed`] does
//! the same for a definition that builds a list. A routine is recognized by
//! the signature machine IR reads its contract from: it returns a list and a
//! number, and takes such a list just before its last argument.

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::sequence::{write_drop, write_length, write_reverse_onto, write_take};
use super::{Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, SequenceOperation, TypeId};

pub(crate) fn filled(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut changed = false;
    for id in (0..program.functions().len()).map(FnId::at) {
        let Some(mut body) = program.function(id).body() else {
            continue;
        };
        let arity = program.params(id).len();
        // A read may stand in what follows another, and each round leaves
        // one fewer reading onto nothing.
        while calls_routine(program, body) {
            let mut filling = Filling {
                program,
                recognised: &recognised,
                written: vec![None; arity],
                changed: false,
            };
            let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
            let rewritten = filling.body(body, locals, arity);
            if !filling.changed {
                break;
            }
            body = rewritten;
            changed = true;
            program.replace_bodies(vec![FunctionBody::new(id, body)]);
        }
    }
    if changed {
        super::cleanup::cleanup(program);
    }
}

/// A call of a routine that fills a list, and where what it reads lands.
#[derive(Clone, Copy, Debug)]
pub struct HostRead {
    pub caller: FnId,
    pub routine: FnId,
    pub expression: ExprId,
    pub place: ReadPlace,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadPlace {
    /// After a list the routine is passed.
    AfterList,
    /// In storage of its own.
    Apart(ReadApart),
}

/// Why a read onto nothing keeps storage of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadApart {
    /// The body does not end by destructuring the result.
    Whole,
    /// No join puts what was read after a list.
    Unjoined,
    /// The list it is joined to is built after the read.
    LaterList,
    /// Something is evaluated between the read and the match that joins it.
    Interrupted,
}

/// Every call in `program` of a routine that fills a list.
pub(super) fn host_reads(program: &Program, recognised: &Recognised) -> Vec<HostRead> {
    let mut reads = Vec::new();
    for caller in program.function_ids() {
        if let Some(body) = program.function(caller).body() {
            let arity = program.params(caller).len();
            let mut written = vec![None; arity];
            Search {
                program,
                recognised,
                caller,
                reads: &mut reads,
            }
            .body(body, &mut written);
        }
    }
    reads
}

struct Search<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    caller: FnId,
    reads: &'a mut Vec<HostRead>,
}

impl Search<'_> {
    /// `written` has the expression each local in scope was bound to.
    fn body(&mut self, body: Body, written: &mut Vec<Option<ExprId>>) {
        let outer = written.len();
        let bindings = self.program.bindings(body.bindings);
        for &expr in bindings.iter().chain([&body.tail]) {
            match self.program.expr(expr) {
                Expr::Call(routine, args) => {
                    if let Some(list) = filled_parameter(self.program, routine) {
                        let list = Argument::of(self.program, routine, args, list);
                        self.reads.push(HostRead {
                            caller: self.caller,
                            routine,
                            expression: expr,
                            place: if list.is_empty(self.program, written) {
                                ReadPlace::Apart(self.apart(body, written.len(), outer))
                            } else {
                                ReadPlace::AfterList
                            },
                        });
                    }
                }
                Expr::Match(_, arms) => {
                    for arm in self.program.arms(arms) {
                        let inner = written.len();
                        written.resize(inner + self.program.fields(arm.ctor).len(), None);
                        self.body(arm.body, written);
                        written.truncate(inner);
                    }
                }
                Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => {}
            }
            written.push(Some(expr));
        }
        written.truncate(outer);
    }

    /// Why a read onto nothing, bound to `result`, was left in `body`, whose
    /// first binding is at `level`.
    fn apart(&self, body: Body, result: usize, level: usize) -> ReadApart {
        let Some(arm) = destructured(self.program, body.tail, result) else {
            return ReadApart::Whole;
        };
        let chunk = level + body.bindings.len();
        let mut joined = joins(self.program, self.recognised, arm.body, chunk).peekable();
        if joined.peek().is_none() {
            ReadApart::Unjoined
        } else if joined.any(|before| before.0.index() < result) {
            ReadApart::Interrupted
        } else {
            ReadApart::LaterList
        }
    }
}

fn calls_routine(program: &Program, body: Body) -> bool {
    super::walk::within(program, body).any(|expr| {
        matches!(program.expr(expr), Expr::Call(callee, _)
            if filled_parameter(program, callee).is_some())
    })
}

/// The parameter of a routine that it fills after and returns.
fn filled_parameter(program: &Program, id: FnId) -> Option<usize> {
    let function = program.function(id);
    function.provider()?;
    let super::TypeShape::Product { constructor } = super::type_shape(program, function.result)
    else {
        return None;
    };
    let &[list, _] = program.fields(constructor) else {
        return None;
    };
    let params = program.params(id);
    let at = params.len().checked_sub(2)?;
    (params[at] == list && super::sequence::sequence(program, list).is_some()).then_some(at)
}

/// The list a call passes for one of its parameters.
#[derive(Clone, Copy)]
struct Argument {
    local: Atom,
    ty: TypeId,
}

impl Argument {
    fn of(program: &Program, callee: FnId, args: super::Range, at: usize) -> Self {
        Self {
            local: program.atoms(args)[at],
            ty: program.params(callee)[at],
        }
    }

    fn is_empty(self, program: &Program, written: &[Option<ExprId>]) -> bool {
        let empty = super::sequence::sequence(program, self.ty).map(|shape| shape.empty);
        let bound = written.get(self.local.0.index()).copied().flatten();
        bound.is_some_and(|expr| program.constructor_of(expr) == empty && empty.is_some())
    }
}

/// The one arm of `tail`, where `tail` destructures the product `result` and
/// nothing in the arm reads it whole.
fn destructured(program: &Program, tail: ExprId, result: usize) -> Option<Arm> {
    let Expr::Match(on, arms) = program.expr(tail) else {
        return None;
    };
    let &[arm] = program.arms(arms) else {
        return None;
    };
    let whole = super::walk::reads(program, super::walk::within(program, arm.body), result);
    (on.0.index() == result && whole == 0).then_some(arm)
}

/// What each join in `body` puts before the list bound to `chunk`.
fn joins<'a>(
    program: &'a Program,
    recognised: &'a Recognised,
    body: Body,
    chunk: usize,
) -> impl Iterator<Item = Atom> + 'a {
    super::walk::within(program, body).filter_map(move |expr| {
        let Expr::Call(callee, args) = program.expr(expr) else {
            return None;
        };
        if recognised.sequences.get(callee.index()) != Some(&Some(SequenceOperation::Prepend)) {
            return None;
        }
        match program.atoms(args) {
            &[before, after] if after.0.index() == chunk => Some(before),
            _ => None,
        }
    })
}

struct Filling<'a> {
    program: &'a mut Program,
    recognised: &'a Recognised,
    /// The expression each local in scope was bound to.
    written: Vec<Option<ExprId>>,
    changed: bool,
}

/// A read onto nothing whose result a body ends by destructuring, and
/// the list a join puts before what it read.
struct Read {
    call: ExprId,
    routine: FnId,
    arguments: Vec<Atom>,
    filled: usize,
    before: Atom,
    arm: Arm,
}

/// The list a read now fills after, its length, and what the read returned.
#[derive(Clone, Copy)]
struct Filled {
    before: Atom,
    size: Atom,
    result: Atom,
}

/// The operations that find a list and what was read after it in the result.
struct Slices {
    length: FnId,
    take: FnId,
    drop: FnId,
}

impl Slices {
    fn of(program: &mut Program, list: TypeId, count: TypeId) -> Self {
        let recognised = program.recognised().clone();
        let known = |program: &Program, operation, params: &[TypeId]| {
            recognised.sequence_over(program, operation, params)
        };
        let length = known(program, SequenceOperation::Length, &[list]);
        let drop = known(program, SequenceOperation::Drop, &[list, count]);
        let take = known(program, SequenceOperation::Take, &[list, count]);
        let reverse = known(program, SequenceOperation::ReverseOnto, &[list, list]);
        Self {
            length: length.unwrap_or_else(|| write_length(program, list, count)),
            drop: drop.unwrap_or_else(|| write_drop(program, list, count)),
            take: take.unwrap_or_else(|| {
                let reverse = reverse.unwrap_or_else(|| write_reverse_onto(program, list));
                write_take(program, list, count, reverse)
            }),
        }
    }
}

impl Filling<'_> {
    fn body(&mut self, body: Body, mut locals: Vec<Atom>, level: usize) -> Body {
        let outer = self.written.len();
        let bindings = self.program.bindings(body.bindings).to_vec();
        let mut scope = Scope::at(level);
        for (at, &binding) in bindings.iter().enumerate() {
            if at + 1 == bindings.len()
                && let Some(read) = self.read(binding, body.tail)
            {
                self.changed = true;
                self.written.truncate(outer);
                let result = self.fill(&read, &locals, &mut scope);
                return copy::close(self.program, scope, result);
            }
            let value = self.expr(binding, &locals, &mut scope);
            locals.push(value);
            self.written.push(Some(binding));
        }
        let result = self.expr(body.tail, &locals, &mut scope);
        self.written.truncate(outer);
        copy::close(self.program, scope, result)
    }

    fn expr(&mut self, expr: ExprId, locals: &[Atom], scope: &mut Scope) -> Atom {
        let Expr::Match(on, arms) = self.program.expr(expr) else {
            return copy::expr(self.program, expr, locals, scope, None);
        };
        let mut rebuilt = Vec::new();
        for arm in self.program.arms(arms).to_vec() {
            let fields = self.program.fields(arm.ctor).len();
            let mut inner = locals.to_vec();
            inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            let outer = self.written.len();
            self.written.resize(outer + fields, None);
            let body = self.body(arm.body, inner, scope.level + fields);
            self.written.truncate(outer);
            rebuilt.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        let arms = self.program.terms.store_arms(&rebuilt);
        copy::push(self.program, scope, Expr::Match(locals[on.0.index()], arms))
    }

    /// The read `last` makes onto nothing, where a join in `tail` puts what
    /// it read after a list known before the read.
    fn read(&self, last: ExprId, tail: ExprId) -> Option<Read> {
        let result = self.written.len();
        let Expr::Call(routine, args) = self.program.expr(last) else {
            return None;
        };
        let filled = filled_parameter(self.program, routine)?;
        if !Argument::of(self.program, routine, args, filled).is_empty(self.program, &self.written)
        {
            return None;
        }
        let arm = destructured(self.program, tail, result)?;
        let before = joins(self.program, self.recognised, arm.body, result + 1)
            .find(|before| before.0.index() < result)?;
        Some(Read {
            call: last,
            routine,
            arguments: self.program.atoms(args).to_vec(),
            filled,
            before,
            arm,
        })
    }

    fn call(&mut self, callee: FnId, args: &[Atom], scope: &mut Scope) -> Atom {
        let args = self.program.terms.store_atoms(args.iter().copied());
        copy::push(self.program, scope, Expr::Call(callee, args))
    }

    fn fill(&mut self, read: &Read, locals: &[Atom], scope: &mut Scope) -> Atom {
        let &[.., list, count] = self.program.params(read.routine) else {
            unreachable!("a routine that fills a list takes it and a count");
        };
        let slices = Slices::of(self.program, list, count);
        let before = locals[read.before.0.index()];
        let size = self.call(slices.length, &[before], scope);
        let mut args: Vec<_> = read.arguments.iter().map(|a| locals[a.0.index()]).collect();
        args[read.filled] = before;
        let line = self.program.terms.line(read.call);
        let outer = self.program.terms.write_at(line);
        let result = self.call(read.routine, &args, scope);
        self.program.terms.resume(outer);

        let arm = self.sliced(
            read,
            &slices,
            Filled {
                before,
                size,
                result,
            },
            locals,
            scope.level,
        );
        let arms = self.program.terms.store_arms(&[arm]);
        copy::push(self.program, scope, Expr::Match(result, arms))
    }

    /// The arm of `read` for a result filled after the list `before`, of
    /// length `size`.
    fn sliced(
        &mut self,
        read: &Read,
        slices: &Slices,
        Filled {
            before,
            size,
            result,
        }: Filled,
        locals: &[Atom],
        level: usize,
    ) -> Arm {
        let [all, number] = [0, 1].map(|at| Atom(Local::at(level + at)));
        let mut scope = Scope::at(level + 2);
        let kept = self.call(slices.take, &[all, size], &mut scope);
        let chunk = self.call(slices.drop, &[all, size], &mut scope);
        let mut inner: Vec<_> = locals
            .iter()
            .map(|&local| if local == before { kept } else { local })
            .collect();
        inner.extend([result, chunk, number]);
        let recognised = self.recognised;
        let mut join = |program: &mut Program, _: &mut Scope, _: ExprId, expr: Expr| match expr {
            Expr::Call(callee, args)
                if program.atoms(args) == [kept, chunk]
                    && recognised.sequences.get(callee.index())
                        == Some(&Some(SequenceOperation::Prepend)) =>
            {
                Expr::Atom(all)
            }
            other => other,
        };
        let body = read.arm.body;
        let value = copy::into(self.program, body, inner, &mut scope, Some(&mut join));
        Arm {
            ctor: read.arm.ctor,
            body: copy::close(self.program, scope, value),
        }
    }
}
