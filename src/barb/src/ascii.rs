//! Recognise scans that compare each item of a list with a constant.

use std::cell::Cell;

use super::recognised::Recognised;
use crate::{Atom, Body, ByteSet, CtorId, Expr, ExprId, FnId, Local, Operation, Range, TypeShape};

use crate::{Facts, Program, scoped};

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
            recognised: self.recognised(),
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
            recognised: self.recognised(),
        };
        if let Some(pair) = analysis.search_pair(function) {
            return Some(pair);
        }
        if let Some(scan) = analysis.scan(function)
            && let Key::Parameter(at) = scan.key
        {
            let step = analysis.miss(&scan)?;
            return (step.counter != Some(at)).then_some(Search {
                key: SearchKey::Parameter(at),
                counter: step.counter,
            });
        }
        analysis.search_among(function)
    }

    /// Recognise a two-tag predicate that tests every element against a limit.
    #[must_use]
    pub fn byte_limit(&self, program: &Program, function: FnId) -> Option<u64> {
        let (limit, yes) = Ascii {
            program,
            recognised: self.recognised(),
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
            recognised: self.recognised(),
        }
        .test(function)?;
        let tag = u64::from(program.tag(yes));
        (ascii && limit >= 128 || bounds == crate::Bounds::at(tag)).then_some(yes)
    }
}

pub(super) fn all_below(program: &Program, recognised: &Recognised) -> Vec<Option<(u64, u64)>> {
    let analysis = Ascii {
        program,
        recognised,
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

/// A walk of a list of bytes that stops at the first byte `key` says, each
/// miss calling the walk again on the rest of the list.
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
    Among(ByteSet),
    /// The byte in the walk's parameter at this position. Every step that
    /// continues passes it on unchanged.
    Parameter(usize),
    /// A pair of adjacent bytes.
    Pair([ByteKey; 2]),
}

/// A byte that a walk compares its elements with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteKey {
    Literal(u8),
    /// The byte in the walk's parameter at this position. Every step that
    /// continues passes it on unchanged.
    Parameter(usize),
}

/// What each element is compared with: a constant, or a parameter of the
/// walk.
#[derive(Clone, Copy)]
enum Key {
    Literal(u64),
    Parameter(usize),
}

/// What a local is where a walk misses, as far as passing it on goes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Passed {
    /// The walk's parameter at this position, as it is.
    Param(usize),
    /// One more than the walk's parameter at this position.
    Next(usize),
    /// The rest of the list.
    Rest,
    /// The element, in its wrapper: this number.
    Wrapped(u64),
    Number(u64),
    /// The next element of a [`Pair`], or the one after it, before it is
    /// unwrapped.
    Element(usize),
    /// The number inside one of those elements.
    Item(usize),
    /// The number in the walk's parameter at this position.
    Unwrapped(usize),
    /// A constructor without fields.
    Constructor(CtorId),
    Other,
}

/// A call of a walk to itself that only passes the rest of the list on.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Step {
    /// The parameter it adds one to.
    counter: Option<usize>,
}

impl Step {
    fn of(args: &[Passed]) -> Option<Self> {
        let (Passed::Rest, state) = args.split_first()? else {
            return None;
        };
        let mut counter = None;
        for (at, &passed) in (1..).zip(state) {
            if passed == Passed::Next(at) && counter.is_none() {
                counter = Some(at);
            } else if passed != Passed::Param(at) {
                return None;
            }
        }
        Some(Self { counter })
    }
}

/// The most of the 128 ASCII bytes a search stops at. A search that starts
/// again after a few bytes costs more than testing each.
const MOST_STOPS: usize = 40;

/// The most of all 256 bytes a search stops at where a stop costs a few
/// operations too, as in a count or a sum.
const MOST_CHEAP_STOPS: usize = 4;

struct Ascii<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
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

/// Evaluates one round of a walk from what is known about its locals.
struct Round<'a> {
    ascii: &'a Ascii<'a>,
    function: FnId,
    pair: Option<&'a Pair<'a>>,
}

/// Evaluates whether the next two elements of a walk are the bytes that it
/// looks for.
struct Pair<'a> {
    list: &'a List,
    wrapper: Option<CtorId>,
    first: bool,
    /// `None` if the list ends after the first.
    second: Option<bool>,
    /// The byte that each element was compared with, if it was.
    keys: &'a [Cell<Option<ByteKey>>; 2],
}

impl Pair<'_> {
    /// Returns the fields of the list cell that holds the element at `item`.
    const fn fields(&self, item: usize, rest: Passed) -> [Passed; 2] {
        let element = if self.wrapper.is_some() {
            Passed::Element(item)
        } else {
            Passed::Item(item)
        };
        let mut fields = [element; 2];
        fields[self.list.recursive] = rest;
        fields
    }

    /// Returns whether the element at `item` is `key`. An element may be
    /// compared with only one key.
    fn item_is(&self, item: usize, key: Passed) -> Option<bool> {
        let key = match key {
            Passed::Number(number) => ByteKey::Literal(u8::try_from(number).ok()?),
            Passed::Unwrapped(at) | Passed::Param(at) => ByteKey::Parameter(at),
            _ => return None,
        };
        let known = &self.keys[item];
        if known.get().is_some_and(|other| other != key) {
            return None;
        }
        known.set(Some(key));
        if item == 0 {
            Some(self.first)
        } else {
            self.second
        }
    }
}

impl Round<'_> {
    /// What the call to itself that `body` ends in passes, given what each
    /// local is.
    fn call_reached(&self, body: Body, known: &mut Vec<Passed>) -> Option<Vec<Passed>> {
        let p = self.ascii.program;
        for &binding in p.bindings(body.bindings) {
            let passed = self.passed(binding, known)?;
            known.push(passed);
        }
        match p.expr(body.tail) {
            Expr::Call(callee, args) if callee == self.function => Some(
                p.atoms(args)
                    .iter()
                    .map(|arg| known[arg.0.index()])
                    .collect(),
            ),
            Expr::Match(on, arms) => {
                let arm = self.chosen(on, arms, known)?;
                self.call_reached(arm, known)
            }
            _ => None,
        }
    }

    fn passed(&self, expr: ExprId, known: &mut Vec<Passed>) -> Option<Passed> {
        let p = self.ascii.program;
        match p.expr(expr) {
            Expr::Atom(atom) => Some(known[atom.0.index()]),
            Expr::Static(_) => scoped::literal(p, expr)
                .map(Passed::Number)
                .or_else(|| self.bare(expr)),
            Expr::Con(_, fields) if fields.is_empty() => self.bare(expr),
            Expr::Con(ctor, fields) => {
                let &[field] = p.atoms(fields) else {
                    return None;
                };
                let Passed::Param(at) = known[field.0.index()] else {
                    return None;
                };
                let ty = p.params(self.function)[at];
                matches!(crate::type_shape(p, ty), TypeShape::Natural { push, .. } if push == ctor)
                    .then_some(Passed::Next(at))
            }
            Expr::Call(callee, args) => self.computed(callee, p.atoms(args), known),
            Expr::Match(on, arms) => {
                let level = known.len();
                let arm = self.chosen(on, arms, known)?;
                for &binding in p.bindings(arm.bindings) {
                    let passed = self.passed(binding, known)?;
                    known.push(passed);
                }
                let passed = self.passed(arm.tail, known);
                known.truncate(level);
                passed
            }
        }
    }

    /// A constructor without fields.
    fn bare(&self, expr: ExprId) -> Option<Passed> {
        let ctor = self.ascii.program.constructor_of(expr)?;
        (self.ascii.program.fields(ctor).is_empty()).then_some(Passed::Constructor(ctor))
    }

    fn computed(&self, callee: FnId, args: &[Atom], known: &[Passed]) -> Option<Passed> {
        let &[left, right] = args else {
            return None;
        };
        let answer = |holds, yes, no| Some(Passed::Constructor(if holds { yes } else { no }));
        match (
            self.ascii.recognised.operation(callee)?,
            known[left.0.index()],
            known[right.0.index()],
        ) {
            (Operation::Equals { yes, no }, Passed::Number(left), Passed::Number(right)) => {
                answer(left == right, yes, no)
            }
            (Operation::LessThan { yes, no }, Passed::Number(left), Passed::Number(right)) => {
                answer(left < right, yes, no)
            }
            (Operation::Add, Passed::Number(0), same)
            | (Operation::Add, same, Passed::Number(0)) => Some(same),
            (Operation::Add, Passed::Param(at), Passed::Number(1))
            | (Operation::Add, Passed::Number(1), Passed::Param(at)) => Some(Passed::Next(at)),
            (Operation::Equals { yes, no }, Passed::Item(item), key)
            | (Operation::Equals { yes, no }, key, Passed::Item(item)) => {
                answer(self.pair?.item_is(item, key)?, yes, no)
            }
            _ => None,
        }
    }

    /// Returns the arm that a constructor without fields, an element or the
    /// rest of the list selects, and adds the arm's fields to `known`.
    fn chosen(&self, on: Atom, arms: Range, known: &mut Vec<Passed>) -> Option<Body> {
        let arms = self.ascii.program.arms(arms);
        match known[on.0.index()] {
            Passed::Constructor(ctor) => {
                arms.iter().find(|arm| arm.ctor == ctor).map(|arm| arm.body)
            }
            Passed::Wrapped(number) => {
                let &[arm] = arms else { return None };
                known.push(Passed::Number(number));
                Some(arm.body)
            }
            Passed::Element(item) => {
                let &[arm] = arms else { return None };
                known.push(Passed::Item(item));
                Some(arm.body)
            }
            Passed::Param(at) => {
                let &[arm] = arms else { return None };
                (Some(arm.ctor) == self.pair?.wrapper).then(|| {
                    known.push(Passed::Unwrapped(at));
                    arm.body
                })
            }
            Passed::Rest => {
                let pair = self.pair?;
                let ctor = if pair.second.is_some() {
                    known.extend(pair.fields(1, Passed::Other));
                    pair.list.push
                } else {
                    pair.list.empty
                };
                arms.iter().find(|arm| arm.ctor == ctor).map(|arm| arm.body)
            }
            _ => None,
        }
    }
}

impl Ascii<'_> {
    /// Recognizes a walk that takes the same step unless the next two elements
    /// are one particular byte and then another.
    fn search_pair(&self, function: FnId) -> Option<Search> {
        let p = self.program;
        let params = p.params(function);
        let (list, wrapper) = self.number_list(*params.first()?)?;
        let top = p.function(function).body()?;
        let [_, cons] = self.ascii_arms(top, local(0), [list.empty, list.push])?;
        let keys = [Cell::new(None), Cell::new(None)];
        let step = |(first, second)| {
            let (list, keys) = (&list, &keys);
            let pair = Pair {
                list,
                wrapper,
                first,
                second,
                keys,
            };
            self.pair_step(function, cons, &pair)
        };
        let miss = step((false, None))?;
        let misses = [
            (false, Some(false)),
            (false, Some(true)),
            (true, None),
            (true, Some(false)),
        ];
        if !misses.into_iter().all(|next| step(next) == Some(miss)) {
            return None;
        }
        let keys = [keys[0].get()?, keys[1].get()?];
        let counts_key = |&key: &ByteKey| match key {
            ByteKey::Parameter(at) => miss.counter == Some(at),
            ByteKey::Literal(_) => false,
        };
        (!keys.iter().any(counts_key)).then_some(Search {
            key: SearchKey::Pair(keys),
            counter: miss.counter,
        })
    }

    /// Returns the step that a walk takes for the next two elements.
    fn pair_step(&self, function: FnId, cons: Body, pair: &Pair<'_>) -> Option<Step> {
        let params = self.program.params(function).len();
        let mut known: Vec<_> = (0..params).map(Passed::Param).collect();
        known.extend(pair.fields(0, Passed::Rest));
        let round = Round {
            ascii: self,
            function,
            pair: Some(pair),
        };
        Step::of(&round.call_reached(cons, &mut known)?)
    }

    /// Recognizes a walk that takes the same step for most of ASCII. It
    /// evaluates the walk for each byte, so the way its tests are written
    /// doesn't matter.
    fn search_among(&self, function: FnId) -> Option<Search> {
        let p = self.program;
        let params = p.params(function);
        let (list, wrapper) = self.number_list(*params.first()?)?;
        let top = p.function(function).body()?;
        let [_, cons] = self.ascii_arms(top, local(0), [list.empty, list.push])?;
        let step = |byte: u8| {
            let mut known: Vec<_> = (0..params.len()).map(Passed::Param).collect();
            let head = if wrapper.is_some() {
                Passed::Wrapped(byte.into())
            } else {
                Passed::Number(byte.into())
            };
            let mut fields = [head; 2];
            fields[list.recursive] = Passed::Rest;
            known.extend(fields);
            Step::of(&self.round(function).call_reached(cons, &mut known)?)
        };
        let steps: Vec<_> = (0..=u8::MAX).map(step).collect();
        let (ascii, _) = steps.split_at(128);
        let count = |step| ascii.iter().filter(|&&other| other == Some(step)).count();
        let (misses, miss) = ascii
            .iter()
            .flatten()
            .map(|&step| (count(step), step))
            .max_by_key(|&(misses, _)| misses)?;
        let keys = ByteSet::of(|byte| steps[usize::from(byte)] != Some(miss))?;
        let found = (0..=u8::MAX).filter(|&byte| keys.contains(byte)).count();
        let seldom = ascii.len() - misses <= MOST_STOPS
            && (found <= MOST_CHEAP_STOPS || !self.only_computes(function, cons));
        seldom.then_some(Search {
            key: SearchKey::Among(keys),
            counter: miss.counter,
        })
    }

    const fn round(&self, function: FnId) -> Round<'_> {
        Round {
            ascii: self,
            function,
            pair: None,
        }
    }

    /// Returns whether every path through `body` only computes with numbers and
    /// then continues to the next element.
    fn only_computes(&self, function: FnId, body: Body) -> bool {
        let p = self.program;
        (p.bindings(body.bindings).iter()).all(|&expr| self.computes(expr))
            && match p.expr(body.tail) {
                Expr::Call(callee, _) => callee == function,
                Expr::Match(_, arms) => {
                    (p.arms(arms).iter()).all(|arm| self.only_computes(function, arm.body))
                }
                _ => false,
            }
    }

    /// Returns whether `expr` calls nothing except arithmetic.
    fn computes(&self, expr: ExprId) -> bool {
        let p = self.program;
        match p.expr(expr) {
            Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) => true,
            Expr::Call(callee, _) => self.recognised.operation(callee).is_some(),
            Expr::Match(_, arms) => p.arms(arms).iter().all(|arm| {
                let bindings = p.bindings(arm.body.bindings);
                bindings.iter().all(|&expr| self.computes(expr)) && self.computes(arm.body.tail)
            }),
        }
    }

    /// Returns the step that a walk takes for an element that isn't equal to
    /// its key, if the walk does nothing else there.
    fn miss(&self, scan: &Scan) -> Option<Step> {
        let Operation::Equals { no, .. } = scan.operation else {
            return None;
        };
        let arity = self.program.params(scan.function).len();
        let mut known: Vec<_> = (0..=scan.base)
            .map(|at| match at {
                _ if at < arity => Passed::Param(at),
                _ if local(at) == scan.rest => Passed::Rest,
                _ => Passed::Other,
            })
            .collect();
        known.push(Passed::Constructor(no));
        Step::of(
            &self
                .round(scan.function)
                .call_reached(scan.branch, &mut known)?,
        )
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
        let operation = self.recognised.operation(compare)?;
        let ordered = [item, local(base)];
        let flipped = [local(base), item];
        let either = matches!(operation, Operation::Equals { .. });
        if p.atoms(args) != ordered && !(either && p.atoms(args) == flipped) {
            return None;
        }
        Some(Scan {
            function,
            empty,
            rest,
            base,
            operation,
            key,
            branch: body,
        })
    }

    /// What a step compares each element with, what follows the comparison,
    /// and the comparison: a constant bound first, or a parameter
    /// below `arity` taken out of the elements' `wrapper`.
    fn key(
        &self,
        body: Body,
        wrapper: Option<CtorId>,
        arity: usize,
    ) -> Option<(Key, Body, ExprId)> {
        let p = self.program;
        match (p.bindings(body.bindings), wrapper) {
            (&[limit, test, ..], _) => Some((
                Key::Literal(scoped::literal(p, limit)?),
                after(body, 2),
                test,
            )),
            (&[], Some(ctor)) => {
                let Expr::Match(on, _) = p.expr(body.tail) else {
                    return None;
                };
                let at = on.0.index();
                if at == 0 || at >= arity {
                    return None;
                }
                let [unwrapped] = self.ascii_arms(body, on, [ctor])?;
                let &[test, ..] = p.bindings(unwrapped.bindings) else {
                    return None;
                };
                Some((Key::Parameter(at), after(unwrapped, 1), test))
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

/// `body` past its first `count` bindings.
fn after(body: Body, count: usize) -> Body {
    let range = body.bindings.range();
    Body {
        bindings: Range::of(range.start + count, range.len() - count),
        tail: body.tail,
    }
}
