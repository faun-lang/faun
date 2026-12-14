//! An ASCII test of a sequence whose builder only wrote ASCII elements.

use crate::{Atom, Body, CtorId, Expr, ExprId, FnId, Local, Operation, Range, TypeShape};

use crate::{Facts, Program};

impl Facts {
    /// Prove that a call produces ASCII when its accumulator starts empty or ASCII.
    /// The caller can provide additional knowledge about the seed at this site.
    #[must_use]
    pub fn writes_ascii(
        &self,
        program: &Program,
        expr: ExprId,
        known: impl FnOnce(Atom, CtorId) -> bool,
    ) -> bool {
        let Expr::Call(function, args) = program.expr(expr) else {
            return false;
        };
        let analysis = Ascii {
            program,
            facts: self,
        };
        let Some(writer) = Writer::of(&analysis, function) else {
            return false;
        };
        let Some(&seed) = program.atoms(args).get(writer.seed) else {
            return false;
        };
        let empty = self
            .argument_bounds(expr)
            .get(writer.seed)
            .is_some_and(|bounds| bounds.high == Some(0));
        (empty || known(seed, writer.list.empty)) && writer.proves()
    }

    /// Result constructor of a recognized ASCII test on an all-ASCII argument.
    #[must_use]
    pub fn ascii_test_result(&self, program: &Program, function: FnId) -> Option<CtorId> {
        Ascii {
            program,
            facts: self,
        }
        .test(function)
    }
}

struct Ascii<'a> {
    program: &'a Program,
    facts: &'a Facts,
}

impl Ascii<'_> {
    fn test(&self, function: FnId) -> Option<CtorId> {
        let &[ty] = self.program.params(function) else {
            return None;
        };
        let (list, byte) = self.ascii_shape(ty)?;
        let top = self.program.function(function).body()?;
        let [nil, cons] = self.ascii_arms(top, local(0), [list.empty, list.push])?;
        let yes = self.ascii_tag(nil)?;
        let child = local(2 - list.recursive);
        let [digits] = self.ascii_arms(cons, child, [byte])?;
        self.ascii_step(digits, function, local(1 + list.recursive), yes)
            .then_some(yes)
    }

    fn ascii_step(&self, body: Body, function: FnId, rest: Atom, yes: CtorId) -> bool {
        let &[limit, test] = self.program.bindings(body.bindings) else {
            return false;
        };
        let Expr::Static(limit) = self.program.expr(limit) else {
            return false;
        };
        let crate::ConstantView::Natural(limit) = self.program.constant(limit).view() else {
            return false;
        };
        let Expr::Call(compare, args) = self.program.expr(test) else {
            return false;
        };
        let Some(Operation::LessThan {
            yes: below,
            no: above,
        }) = self.facts.operation(compare)
        else {
            return false;
        };
        if limit.try_u64().ok() != Some(128) || self.program.atoms(args) != [local(3), local(4)] {
            return false;
        }
        let plain = Body {
            bindings: Range::of(0, 0),
            tail: body.tail,
        };
        let Some([keep, reject]) = self.ascii_arms(plain, local(5), [below, above]) else {
            return false;
        };
        keep.bindings.is_empty()
            && matches!(self.program.expr(keep.tail),
                Expr::Call(callee, args) if callee == function && self.program.atoms(args) == [rest])
            && self.ascii_tag(reject).is_some_and(|tag| tag != yes)
    }

    fn ascii_tag(&self, body: Body) -> Option<CtorId> {
        if !body.bindings.is_empty() {
            return None;
        }
        let ctor = match self.program.expr(body.tail) {
            Expr::Static(value) => self.program.constant(value).constructor(),
            Expr::Con(ctor, _) => ctor,
            _ => return None,
        };
        self.program.fields(ctor).is_empty().then_some(ctor)
    }

    fn ascii_arms<const N: usize>(
        &self,
        body: Body,
        subject: Atom,
        ctors: [CtorId; N],
    ) -> Option<[Body; N]> {
        let Expr::Match(on, arms) = self.program.expr(body.tail) else {
            return None;
        };
        let arms = self.program.arms(arms);
        if !body.bindings.is_empty() || on != subject || arms.len() != N {
            return None;
        }
        ctors
            .map(|ctor| arms.iter().find(|arm| arm.ctor == ctor).map(|arm| arm.body))
            .into_iter()
            .collect::<Option<Vec<_>>>()?
            .try_into()
            .ok()
    }

    fn ascii_shape(&self, ty: crate::TypeId) -> Option<(List, CtorId)> {
        let TypeShape::Sequence {
            empty,
            push,
            recursive,
            element,
        } = crate::type_shape(self.program, ty)
        else {
            return None;
        };
        let crate::SingleField { constructor, field } = crate::single_field(self.program, element)?;
        if !matches!(
            crate::type_shape(self.program, field),
            TypeShape::Natural { .. }
        ) {
            return None;
        }
        Some((
            List {
                empty,
                push,
                recursive,
            },
            constructor,
        ))
    }
}

struct List {
    empty: CtorId,
    push: CtorId,
    recursive: usize,
}

struct Writer<'a, 'b> {
    analysis: &'a Ascii<'b>,
    function: FnId,
    list: List,
    byte: CtorId,
    seed: usize,
}

#[derive(Clone, Copy, Default)]
struct Written {
    expr: Option<ExprId>,
    ascii: bool,
}

impl<'a, 'b> Writer<'a, 'b> {
    fn of(analysis: &'a Ascii<'b>, function: FnId) -> Option<Self> {
        let ty = analysis.program.function(function).result;
        let (list, byte) = analysis.ascii_shape(ty)?;
        let mut seeds = analysis
            .program
            .params(function)
            .iter()
            .enumerate()
            .filter_map(|(index, &param)| (param == ty).then_some(index));
        let seed = seeds.next()?;
        seeds.next().is_none().then_some(Self {
            analysis,
            function,
            list,
            byte,
            seed,
        })
    }

    fn proves(&self) -> bool {
        let program = self.analysis.program;
        let Some(body) = program.function(self.function).body() else {
            return false;
        };
        let mut locals = vec![Written::default(); program.params(self.function).len()];
        locals[self.seed].ascii = true;
        self.body(body, &mut locals)
    }

    fn body(&self, body: Body, locals: &mut Vec<Written>) -> bool {
        let start = locals.len();
        for &expr in self.analysis.program.bindings(body.bindings) {
            let ascii = self.writes(expr, locals);
            locals.push(Written {
                expr: Some(expr),
                ascii,
            });
        }
        let ascii = self.writes(body.tail, locals);
        locals.truncate(start);
        ascii
    }

    fn writes(&self, expr: ExprId, locals: &mut Vec<Written>) -> bool {
        let program = self.analysis.program;
        let ascii = |atom: Atom| locals[atom.0.index()].ascii;
        match program.expr(expr) {
            Expr::Atom(atom) => ascii(atom),
            Expr::Static(value) => program.constant(value).constructor() == self.list.empty,
            Expr::Con(ctor, args) if ctor == self.list.push => {
                let args = program.atoms(args);
                ascii(args[self.list.recursive])
                    && self.ascii_byte(locals, args[1 - self.list.recursive])
            }
            Expr::Call(callee, args) if callee == self.function => {
                ascii(program.atoms(args)[self.seed])
            }
            Expr::Match(_, arms) => program.arms(arms).iter().all(|arm| {
                let outer = locals.len();
                locals.resize(outer + program.fields(arm.ctor).len(), Written::default());
                let ascii = self.body(arm.body, locals);
                locals.truncate(outer);
                ascii
            }),
            _ => false,
        }
    }

    fn ascii_byte(&self, locals: &[Written], atom: Atom) -> bool {
        let program = self.analysis.program;
        let Some(expr) = locals[atom.0.index()].expr else {
            return false;
        };
        let Expr::Con(ctor, args) = program.expr(expr) else {
            return false;
        };
        ctor == self.byte
            && locals[program.atoms(args)[0].0.index()]
                .expr
                .is_some_and(|expr| {
                    self.analysis
                        .facts
                        .expression_bounds(expr)
                        .high
                        .is_some_and(|high| high < 128)
                })
    }
}

fn local(index: usize) -> Atom {
    Atom(<Local as crate::index::Id>::at(index))
}
