//! Recognise an upper-bound check over a list, including ASCII validation.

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
            operations: &self.recognised().operations,
        };
        let Some(writer) = Writer::of(&analysis, self, function) else {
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

    /// The success constructor of a proved test of every element.
    #[must_use]
    pub fn all_below_result(
        &self,
        program: &Program,
        function: FnId,
        expr: ExprId,
        ascii: bool,
    ) -> Option<CtorId> {
        let bounds = self.expression_bounds(expr);
        if !ascii && bounds.high != Some(bounds.low) {
            return None;
        }
        let (limit, yes) = Ascii {
            program,
            operations: &self.recognised().operations,
        }
        .test(function)?;
        let tag = u64::from(program.tag(yes));
        (ascii && limit >= 128 || bounds == crate::Bounds::at(tag)).then_some(yes)
    }
}

pub(super) fn all_below(
    program: &Program,
    operations: &[Option<Operation>],
) -> Vec<Option<(u64, u64)>> {
    let analysis = Ascii {
        program,
        operations,
    };
    program
        .function_ids()
        .map(|id| {
            analysis
                .test(id)
                .map(|(limit, yes)| (limit, u64::from(program.tag(yes))))
        })
        .collect()
}

struct Ascii<'a> {
    program: &'a Program,
    operations: &'a [Option<Operation>],
}

impl Ascii<'_> {
    fn test(&self, function: FnId) -> Option<(u64, CtorId)> {
        let &[ty] = self.program.params(function) else {
            return None;
        };
        let (list, wrapper) = self.number_list(ty)?;
        let result = self.program.function(function).result;
        if self
            .program
            .ctors(result)
            .iter()
            .any(|c| !c.fields.is_empty())
        {
            return None;
        }
        let top = self.program.function(function).body()?;
        let [nil, cons] = self.ascii_arms(top, local(0), [list.empty, list.push])?;
        let yes = self.ascii_tag(nil)?;
        let child = local(2 - list.recursive);
        let (body, item) = if let Some(ctor) = wrapper {
            let [inner] = self.ascii_arms(cons, child, [ctor])?;
            (inner, local(3))
        } else {
            (cons, child)
        };
        self.below_step(body, function, local(1 + list.recursive), yes, item)
            .map(|limit| (limit, yes))
    }

    fn below_step(
        &self,
        body: Body,
        function: FnId,
        rest: Atom,
        yes: CtorId,
        item: Atom,
    ) -> Option<u64> {
        let &[limit, test] = self.program.bindings(body.bindings) else {
            return None;
        };
        let Expr::Static(limit) = self.program.expr(limit) else {
            return None;
        };
        let crate::ConstantView::Natural(limit) = self.program.constant(limit).view() else {
            return None;
        };
        let limit = limit.try_u64().ok()?;
        let Expr::Call(compare, args) = self.program.expr(test) else {
            return None;
        };
        let Some(Operation::LessThan {
            yes: below,
            no: above,
        }) = self.operations[compare.index()]
        else {
            return None;
        };
        // Three locals precede the threshold, plus the optional unwrapped item.
        let base = 3 + usize::from(item == local(3));
        if self.program.atoms(args) != [item, local(base)] {
            return None;
        }
        let plain = Body {
            bindings: Range::of(0, 0),
            tail: body.tail,
        };
        let [keep, reject] = self.ascii_arms(plain, local(base + 1), [below, above])?;
        (keep.bindings.is_empty()
            && matches!(self.program.expr(keep.tail),
                Expr::Call(callee, args) if callee == function && self.program.atoms(args) == [rest])
            && self.ascii_tag(reject).is_some_and(|tag| tag != yes))
            .then_some(limit)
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

    fn number_list(&self, ty: crate::TypeId) -> Option<(List, Option<CtorId>)> {
        let TypeShape::Sequence {
            empty,
            push,
            recursive,
            element,
        } = crate::type_shape(self.program, ty)
        else {
            return None;
        };
        let (wrapper, field) = crate::single_field(self.program, element)
            .map_or((None, element), |single| {
                (Some(single.constructor), single.field)
            });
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
            wrapper,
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
    facts: &'a Facts,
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
    fn of(analysis: &'a Ascii<'b>, facts: &'a Facts, function: FnId) -> Option<Self> {
        let ty = analysis.program.function(function).result;
        let (list, Some(byte)) = analysis.number_list(ty)? else {
            return None;
        };
        let mut seeds = analysis
            .program
            .params(function)
            .iter()
            .enumerate()
            .filter_map(|(index, &param)| (param == ty).then_some(index));
        let seed = seeds.next()?;
        seeds.next().is_none().then_some(Self {
            analysis,
            facts,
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
                    self.facts
                        .expression_bounds(expr)
                        .high
                        .is_some_and(|high| high < 128)
                })
    }
}

fn local(index: usize) -> Atom {
    Atom(<Local as crate::index::Id>::at(index))
}
