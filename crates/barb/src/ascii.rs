//! Recognise scans that compare each item of a list with a constant.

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

    /// A walk whose miss arms only pass the rest of the list on, so
    /// leading misses can be skipped at once.
    #[must_use]
    pub fn search(&self, program: &Program, function: FnId) -> Option<Search> {
        let analysis = Ascii {
            program,
            operations: &self.recognised().operations,
        };
        let scan = analysis.scan(function)?;
        let Operation::Equals { no, yes } = scan.operation else {
            return None;
        };
        let [miss, _] = analysis.ascii_arms(scan.branch, local(scan.base + 1), [no, yes])?;
        let Expr::Call(callee, args) = program.expr(miss.tail) else {
            return None;
        };
        let args = program.atoms(args);
        if callee != function || args.first() != Some(&scan.rest) {
            return None;
        }
        let counter = match *program.bindings(miss.bindings) {
            [] => None,
            [step] => Some(analysis.successor_counter(&scan, step, args)?),
            [one, step] => Some(analysis.search_counter(&scan, [one, step], args)?),
            _ => return None,
        };
        let unchanged = (1..args.len())
            .filter(|&at| Some(at) != counter)
            .all(|at| args[at] == local(at));
        let key = match scan.key {
            Key::Literal(byte) => SearchKey::Byte(byte.try_into().ok()?),
            Key::Parameter(at) if Some(at) != counter => SearchKey::Parameter(at),
            Key::Parameter(_) => return None,
        };
        unchanged.then_some(Search { key, counter })
    }

    /// Recognise a two-tag predicate that tests every element against a limit.
    #[must_use]
    pub fn byte_limit(&self, program: &Program, function: FnId) -> Option<u64> {
        let (limit, yes) = Ascii {
            program,
            operations: &self.recognised().operations,
        }
        .test(function)?;
        (program.ctors(program.function(function).result).len() == 2
            && program.tag(yes) == 1
            && (1..=128).contains(&limit))
        .then_some(limit)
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

/// A walk of a list of bytes that stops at the first byte equal to
/// `key`, each miss calling the walk again on the rest of the list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Search {
    pub key: SearchKey,
    /// The parameter each miss adds one to. Every other is passed on
    /// unchanged.
    pub counter: Option<usize>,
}

/// The byte a search stops at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchKey {
    Byte(u8),
    /// The byte the walk's parameter at this position holds, which every
    /// miss passes on unchanged.
    Parameter(usize),
}

/// What each element is compared with: a constant, or a parameter of the
/// walk.
#[derive(Clone, Copy)]
enum Key {
    Literal(u64),
    Parameter(usize),
}

struct Ascii<'a> {
    program: &'a Program,
    operations: &'a [Option<Operation>],
}

struct Scan {
    function: FnId,
    empty: Body,
    rest: Atom,
    base: usize,
    operation: Operation,
    key: Key,
    branch: Body,
}

impl Ascii<'_> {
    /// The parameter of `args` that a search's miss adds one to, where it
    /// binds `one` and then `step`, their sum.
    fn search_counter(
        &self,
        scan: &Scan,
        [one, step]: [ExprId; 2],
        args: &[Atom],
    ) -> Option<usize> {
        let program = self.program;
        let Expr::Call(add, added) = program.expr(step) else {
            return None;
        };
        let &[count, by] = program.atoms(added) else {
            return None;
        };
        let counter = (1..args.len()).find(|&at| count == local(at))?;
        let counts = self.operations[add.index()] == Some(Operation::Add)
            && by == local(scan.base + 2)
            && literal(program, one)? == 1
            && args[counter] == local(scan.base + 3);
        counts.then_some(counter)
    }

    /// The parameter of `args` that a search's miss binds the successor of,
    /// as `step`.
    fn successor_counter(&self, scan: &Scan, step: ExprId, args: &[Atom]) -> Option<usize> {
        let program = self.program;
        let Expr::Con(succ, fields) = program.expr(step) else {
            return None;
        };
        let &[count] = program.atoms(fields) else {
            return None;
        };
        let counter = (1..args.len()).find(|&at| count == local(at))?;
        let TypeShape::Natural { push, .. } =
            crate::type_shape(program, program.params(scan.function)[counter])
        else {
            return None;
        };
        (succ == push && args[counter] == local(scan.base + 2)).then_some(counter)
    }

    // Match the list and any wrapper around its head. Only the comparison
    // and its threshold, a constant or a parameter taken out of the same
    // wrapper, can precede the branch, so skipping a step is pure.
    fn scan(&self, function: FnId) -> Option<Scan> {
        let p = self.program;
        let params = p.params(function);
        let (list, wrapper) = self.number_list(*params.first()?)?;
        let top = p.function(function).body()?;
        let [empty, cons] = self.ascii_arms(top, local(0), [list.empty, list.push])?;
        let head = local(params.len() + 1 - list.recursive);
        let rest = local(params.len() + list.recursive);
        let fields = params.len() + 2;
        let (body, item, base) = if let Some(ctor) = wrapper {
            (
                self.ascii_arms(cons, head, [ctor])?[0],
                local(fields),
                fields + 1,
            )
        } else {
            (cons, head, fields)
        };
        let (key, body, test) = self.key(body, wrapper, params.len())?;
        let Expr::Call(compare, args) = p.expr(test) else {
            return None;
        };
        if p.atoms(args) != [item, local(base)] {
            return None;
        }
        Some(Scan {
            function,
            empty,
            rest,
            base,
            operation: self.operations[compare.index()]?,
            key,
            branch: Body {
                bindings: Range::of(0, 0),
                tail: body.tail,
            },
        })
    }

    /// What a step compares each element with, the body the comparison is
    /// bound in, and the comparison: a constant bound first, or a parameter
    /// below `arity` taken out of the elements' `wrapper`.
    fn key(
        &self,
        body: Body,
        wrapper: Option<CtorId>,
        arity: usize,
    ) -> Option<(Key, Body, ExprId)> {
        let p = self.program;
        match (p.bindings(body.bindings), wrapper) {
            (&[limit, test], _) => Some((Key::Literal(literal(p, limit)?), body, test)),
            (&[], Some(ctor)) => {
                let Expr::Match(on, _) = p.expr(body.tail) else {
                    return None;
                };
                let at = on.0.index();
                if at == 0 || at >= arity {
                    return None;
                }
                let [unwrapped] = self.ascii_arms(body, on, [ctor])?;
                let &[test] = p.bindings(unwrapped.bindings) else {
                    return None;
                };
                Some((Key::Parameter(at), unwrapped, test))
            }
            _ => None,
        }
    }

    fn test(&self, function: FnId) -> Option<(u64, CtorId)> {
        let [_] = self.program.params(function) else {
            return None;
        };
        let result = self.program.function(function).result;
        if self
            .program
            .ctors(result)
            .iter()
            .any(|c| !c.fields.is_empty())
        {
            return None;
        }
        let scan = self.scan(function)?;
        let Key::Literal(limit) = scan.key else {
            return None;
        };
        let yes = self.ascii_tag(scan.empty)?;
        let Operation::LessThan {
            yes: below,
            no: above,
        } = scan.operation
        else {
            return None;
        };
        let [keep, reject] = self.ascii_arms(scan.branch, local(scan.base + 1), [below, above])?;
        (keep.bindings.is_empty()
            && matches!(self.program.expr(keep.tail),
                Expr::Call(callee, args) if callee == function && self.program.atoms(args) == [scan.rest])
            && self.ascii_tag(reject).is_some_and(|tag| tag != yes))
            .then_some((limit, yes))
    }

    fn ascii_tag(&self, body: Body) -> Option<CtorId> {
        if !body.bindings.is_empty() {
            return None;
        }
        let ctor = self.program.constructor_of(body.tail)?;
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

fn literal(program: &Program, expr: ExprId) -> Option<u64> {
    let Expr::Static(value) = program.expr(expr) else {
        return None;
    };
    let crate::ConstantView::Natural(n) = program.constant(value).view() else {
        return None;
    };
    n.try_u64().ok()
}
