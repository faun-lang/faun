//! Recognise scans that compare each item of a list with a constant.

use std::cell::Cell;

use super::partial::{self, Branch, Call, Domain};
use super::recognised::Recognised;
use super::sequence::{SequenceConstructors as List, sequence};
use crate::{
    Arm, Atom, Body, ByteSet, ConstId, ConstantView, CtorId, Expr, ExprId, FnId, Operation, Range,
    TypeShape,
};

use crate::{Facts, Program, scoped, walk};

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
    Continue(Step),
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
    byte: u8,
    through: u8,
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
    fn cell(&mut self, body: Body, fields: [Passed; 2]) -> Option<Step> {
        let params = self.ascii.program.params(self.function).len();
        let values = (0..params + 2).map(|at| {
            if at < params {
                Passed::Param(at)
            } else {
                fields[at - params]
            }
        });
        self.step(body, values)
    }

    fn step(&mut self, body: Body, args: impl ExactSizeIterator<Item = Passed>) -> Option<Step> {
        match partial::inspect(self.ascii.program, self, body, args)? {
            Passed::Continue(step) => Some(step),
            _ => None,
        }
    }

    fn computed(&self, callee: FnId, args: &[Passed]) -> Option<Passed> {
        let &[left, right] = args else {
            return None;
        };
        let answer = |holds, yes, no| Some(Passed::Constructor(if holds { yes } else { no }));
        match (self.ascii.recognised.operation(callee)?, left, right) {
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
}

impl Domain for Round<'_> {
    type Value = Passed;

    fn constant(&mut self, id: ConstId) -> Option<Passed> {
        let value = self.ascii.program.constant(id);
        if let ConstantView::Natural(n) = value.view() {
            let n = n.try_u64().ok()?;
            // All bytes in this interval must compare the same way to
            // every literal reached on this path, on either side of a test.
            if let Ok(key) = u8::try_from(n)
                && key >= self.byte
            {
                self.through = self
                    .through
                    .min(if key == self.byte { key } else { key - 1 });
            }
            return Some(Passed::Number(n));
        }
        let ctor = value.constructor();
        self.ascii
            .program
            .fields(ctor)
            .is_empty()
            .then_some(Passed::Constructor(ctor))
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Passed>) -> Option<Passed> {
        if fields.is_empty() {
            return Some(Passed::Constructor(ctor));
        }
        let [Passed::Param(at)] = *fields else {
            return None;
        };
        let p = self.ascii.program;
        let ty = p.params(self.function)[at];
        matches!(crate::type_shape(p, ty), TypeShape::Natural { push, .. } if push == ctor)
            .then_some(Passed::Next(at))
    }

    fn call(&mut self, callee: FnId, args: Vec<Passed>, _: usize) -> Option<Call<Passed>> {
        let value = if callee == self.function {
            Passed::Continue(Step::of(&args)?)
        } else {
            self.computed(callee, &args)?
        };
        Some(Call::Return(value))
    }

    // Skipping a miss must skip exactly one tail call. An earlier call
    // would also run, even if its result were unused.
    fn bind(&mut self, _: ExprId, value: Passed) -> Option<Passed> {
        (!matches!(value, Passed::Continue(_))).then_some(value)
    }

    fn branch(&mut self, &value: &Passed, arms: &[Arm]) -> Option<Branch<Passed>> {
        let field = |value| {
            let [arm] = arms else { return None };
            Some(Branch::Take(arm.ctor, vec![value]))
        };
        match value {
            Passed::Constructor(ctor) => Some(Branch::Take(ctor, vec![])),
            Passed::Wrapped(n) => field(Passed::Number(n)),
            Passed::Element(item) => field(Passed::Item(item)),
            Passed::Param(at) if Some(arms.first()?.ctor) == self.pair?.wrapper => {
                field(Passed::Unwrapped(at))
            }
            Passed::Rest => {
                let pair = self.pair?;
                Some(if pair.second.is_some() {
                    Branch::Take(pair.list.push, pair.fields(1, Passed::Other).to_vec())
                } else {
                    Branch::Take(pair.list.empty, vec![])
                })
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
        let [_, cons] = self.ascii_arms(top, Atom::at(0), [list.empty, list.push])?;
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
            let mut round = self.round(function);
            round.pair = Some(&pair);
            round.cell(cons, pair.fields(0, Passed::Rest))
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

    /// A miss must take the same step for at least 88 of the 128 ASCII
    /// bytes. Only one step can do that.
    fn search_among(&self, function: FnId) -> Option<Search> {
        let p = self.program;
        let params = p.params(function);
        let (list, wrapper) = self.number_list(*params.first()?)?;
        let top = p.function(function).body()?;
        let [_, cons] = self.ascii_arms(top, Atom::at(0), [list.empty, list.push])?;
        let steps = self.steps(function, cons, &list, wrapper.is_some());
        let ascii = &steps[..128];
        let miss = ascii.iter().flatten().find(|&&step| {
            ascii
                .iter()
                .filter(|&&s| s != Some(step))
                .nth(MOST_STOPS)
                .is_none()
        })?;
        let keys = ByteSet::of(|byte| steps[usize::from(byte)] != Some(*miss))?;
        let found = steps.iter().filter(|&&s| s != Some(*miss)).count();
        (found <= MOST_CHEAP_STOPS || !self.only_computes(function, cons)).then_some(Search {
            key: SearchKey::Among(keys),
            counter: miss.counter,
        })
    }

    /// The only arithmetic accepted by Round is adding zero or counting
    /// by one. Check those bytes individually. For the rest, the literals
    /// read during evaluation bound the interval with the same outcome.
    fn steps(&self, function: FnId, cons: Body, list: &List, wrapped: bool) -> Vec<Option<Step>> {
        let mut steps = Vec::with_capacity(256);
        while let Ok(byte) = u8::try_from(steps.len()) {
            let mut round = self.round(function);
            round.byte = byte;
            round.through = if byte < 2 { byte } else { u8::MAX };
            let head = if wrapped {
                Passed::Wrapped(byte.into())
            } else {
                Passed::Number(byte.into())
            };
            let mut fields = [head; 2];
            fields[list.recursive] = Passed::Rest;
            let step = round.cell(cons, fields);
            steps.resize(usize::from(round.through) + 1, step);
        }
        steps
    }

    const fn round(&self, function: FnId) -> Round<'_> {
        Round {
            ascii: self,
            function,
            pair: None,
            byte: 0,
            through: 0,
        }
    }

    /// Returns whether every path through `body` only computes with numbers and
    /// then continues to the next element.
    fn only_computes(&self, function: FnId, body: Body) -> bool {
        let p = self.program;
        let mut bindings = walk::nested(p, p.bindings(body.bindings).iter().copied());
        let arithmetic = |expr| match p.expr(expr) {
            Expr::Call(callee, _) => self.recognised.operation(callee).is_some(),
            _ => true,
        };
        bindings.all(arithmetic)
            && match p.expr(body.tail) {
                Expr::Call(callee, _) => callee == function,
                Expr::Match(_, arms) => p
                    .arms(arms)
                    .iter()
                    .all(|arm| self.only_computes(function, arm.body)),
                _ => false,
            }
    }

    /// Returns the step that a walk takes for an element that isn't equal to
    /// its key, if the walk does nothing else there.
    fn miss(&self, scan: &Scan) -> Option<Step> {
        let Operation::Equals { no, .. } = scan.operation else {
            return None;
        };
        let arity = self.program.params(scan.function).len();
        let known = (0..scan.base + 2).map(|at| match at {
            _ if at < arity => Passed::Param(at),
            _ if Atom::at(at) == scan.rest => Passed::Rest,
            _ if at == scan.base + 1 => Passed::Constructor(no),
            _ => Passed::Other,
        });
        self.round(scan.function).step(scan.branch, known)
    }

    // Match the list and any wrapper around its head. Only the comparison
    // and its threshold, a constant or a parameter taken out of the same
    // wrapper, can precede the branch, so skipping a step is pure.
    fn scan(&self, function: FnId) -> Option<Scan> {
        let p = self.program;
        let params = p.params(function);
        let (list, wrapper) = self.number_list(*params.first()?)?;
        let top = p.function(function).body()?;
        let [empty, cons] = self.ascii_arms(top, Atom::at(0), [list.empty, list.push])?;
        let head = Atom::at(params.len() + 1 - list.recursive);
        let rest = Atom::at(params.len() + list.recursive);
        let fields = params.len() + 2;
        let (body, item, base) = if let Some(ctor) = wrapper {
            (
                self.ascii_arms(cons, head, [ctor])?[0],
                Atom::at(fields),
                fields + 1,
            )
        } else {
            (cons, head, fields)
        };
        let (key, body, test) = self.key(body, wrapper, params.len())?;
        let (compare, args) = p.expr(test).call()?;
        let operation = self.recognised.operation(compare)?;
        let ordered = [item, Atom::at(base)];
        let flipped = [Atom::at(base), item];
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
                let (on, _) = p.expr(body.tail).matched()?;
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
        let [keep, reject] =
            self.ascii_arms(scan.branch, Atom::at(scan.base + 1), [below, above])?;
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
        let (on, arms) = self.program.expr(body.tail).matched()?;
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
        let list = sequence(self.program, ty)?;
        let element = self.program.fields(list.push)[1 - list.recursive];
        let (wrapper, field) = crate::single_field(self.program, element)
            .map_or((None, element), |single| {
                (Some(single.constructor), single.field)
            });
        matches!(
            crate::type_shape(self.program, field),
            TypeShape::Natural { .. }
        )
        .then_some((list, wrapper))
    }
}

struct Writer<'a, 'b> {
    analysis: &'a Ascii<'b>,
    facts: &'a Facts,
    function: FnId,
    list: List,
    byte: CtorId,
    seed: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Written {
    Other,
    Below128,
    Byte,
    List,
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

    fn proves(mut self) -> bool {
        let p = self.analysis.program;
        let Some(body) = p.function(self.function).body() else {
            return false;
        };
        let seed = self.seed;
        let args = (0..p.params(self.function).len()).map(|at| {
            if at == seed {
                Written::List
            } else {
                Written::Other
            }
        });
        partial::inspect(p, &mut self, body, args) == Some(Written::List)
    }
}

impl Domain for Writer<'_, '_> {
    type Value = Written;

    fn bind(&mut self, id: ExprId, value: Written) -> Option<Written> {
        Some(
            if value == Written::Other
                && matches!(self.facts.expression_bounds(id).high, Some(0..128))
            {
                Written::Below128
            } else {
                value
            },
        )
    }

    fn constant(&mut self, id: ConstId) -> Option<Written> {
        let ctor = self.analysis.program.constant(id).constructor();
        Some(if ctor == self.list.empty {
            Written::List
        } else {
            Written::Other
        })
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Written>) -> Option<Written> {
        let tail = self.list.recursive;
        Some(if ctor == self.byte && fields == [Written::Below128] {
            Written::Byte
        } else if ctor == self.list.empty
            || ctor == self.list.push
                && fields[tail] == Written::List
                && fields[1 - tail] == Written::Byte
        {
            Written::List
        } else {
            Written::Other
        })
    }

    fn call(&mut self, callee: FnId, args: Vec<Written>, _: usize) -> Option<Call<Written>> {
        let value = if callee == self.function {
            args[self.seed]
        } else {
            Written::Other
        };
        Some(Call::Return(value))
    }

    fn branch(&mut self, _: &Written, _: &[Arm]) -> Option<Branch<Written>> {
        Some(Branch::agree(|_| Written::Other))
    }
}

/// `body` past its first `count` bindings.
fn after(body: Body, count: usize) -> Body {
    let range = body.bindings.range();
    Body {
        bindings: Range::of(range.start + count, range.len() - count),
        tail: body.tail,
    }
}

#[cfg(test)]
mod tests;
