//! A tuple that a list, a field or a type variable contains is one value, like
//! a constructor with a field for each member. The built-in file declares it.
use super::{
    Arg, DefId, Errors, Front, KnownErrors, Value,
    cases::{Exits, Failed, Pat},
    pairs::Few,
};
use crate::{
    check::{
        BOOL, ERRORS, FAILED, LAST, NAMED, NAT, NUM, PAIR, RESULT, TUPLES, Ty, Types, integer,
        members, payload, result, scalar, tuple, variable,
    },
    index::{Constructor, Def, Index, Signature, Type, is_written, written_name},
    ssa::{Bin, BlockId, Inst, Val, narrow, wide},
    standard::{TAGS, ty},
};
use faun_syntax::lex::Kind::{
    CallParen, Comma, Dot, EqEq, Ident, KwIs, LBrace, LBracket, Ne, Question, RBracket, RParen,
    TypeIdent,
};
use rustc_hash::FxHashSet;

/// The place of an error that the library names, and whether reading the input can
/// return it.
fn library_tag(tag: &str) -> Option<(usize, bool)> {
    let i = TAGS.binary_search_by_key(&tag, |t| t.0).ok()?;
    Some((i, TAGS[i].1))
}

/// The set of one error, if there is a bit for it.
fn one_error(code: i64) -> Option<Errors> {
    1_u128.checked_shl(u32::try_from(-1 - code).ok()?)
}

/// What leaves a function or a lambda early.
#[derive(Default)]
pub(super) struct Attempts {
    /// Blocks that end with the number of an error.
    codes: Vec<BlockId>,
    /// What those numbers can be, if it is known.
    errors: Option<Errors>,
    /// Blocks that end with an error that is a value.
    exits: Option<Box<Exits>>,
    /// Blocks that end with a result, at an explicit `return`.
    returns: Option<Box<Exits>>,
    /// Values made by `Ok` before anything said if their errors have values.
    pub(super) sure: Vec<Value>,
    /// What the nearest caller with a known result returns.
    pub(super) expected: Ty,
    /// Whether we are inside a right operand that can be skipped.
    pub(super) skipped: bool,
}

impl Attempts {
    /// A failed `?` returns an error to the caller.
    pub(super) const fn propagates(&self) -> bool {
        !self.codes.is_empty() || self.exits.is_some()
    }
}

/// Whether a value is a tuple whose members decide its type.
pub(super) const fn untyped(t: Ty) -> bool {
    TUPLES < t && t < NAMED
}

impl<'a> Front<'a, '_> {
    /// A value that a field can hold.
    pub(super) fn boxed(&mut self, value: Value) -> Option<Value> {
        let value = self.materialize(value);
        self.typed_as(value, NUM)
    }

    /// Give an error a type for its result, and a tuple that this function made a
    /// type for each member. `expected` decides those that it knows.
    #[inline]
    pub(super) fn typed_as(&mut self, value: Value, expected: Ty) -> Option<Value> {
        if value.1 == FAILED || untyped(value.1) {
            return self.newly_typed(value, expected);
        }
        Some(value)
    }

    fn newly_typed(&mut self, (v, t): Value, expected: Ty) -> Option<Value> {
        if t == FAILED {
            let value = self.types.never();
            let t = self.types.open_type(RESULT, vec![value]);
            return Some((v, t));
        }
        let fields = self.made_from((v, t))?;
        let c = self.constructors(t).next()?;
        let expected = self.types.root(expected);
        let known = !untyped(expected) && self.width(expected) == Some(fields.len());
        let t = if known { expected } else { self.types.fresh() };
        Some((v, self.fit(c, &fields, t)?))
    }

    /// An item in a list. A result goes in a tuple with one member, which no
    /// program can write.
    pub(super) fn stored(&mut self, value: Value) -> Option<Value> {
        let value = self.boxed(value)?;
        if self.is_result(value.1) {
            let c = self.constructors(tuple(1)?).next()?;
            let made = self.construct_from(c, &[value])?;
            self.set_inner(made.0, self.errors_of(value.0));
            return Some(made);
        }
        if self.carries(value) {
            self.set_inner(value.0, self.errors_of(value.0));
        }
        Some(value)
    }

    /// The value of an item that `stored` made.
    pub(super) fn loaded(&mut self, value: Value) -> Option<Value> {
        if self.is_union(value.1) || self.carries(value) {
            self.set_errors(
                value.0,
                self.lists.get(&value.0).and_then(|f| f.inner.get()),
            );
        }
        if self.width(value.1) == Some(1) {
            return self.members_of(value)?.first().copied();
        }
        Some(value)
    }

    /// Most tuples are soon taken apart. `boxed` finds the type of one that isn't.
    pub(super) fn tuple(&mut self, fields: &[Value]) -> Option<Value> {
        self.group_of(tuple(fields.len())?, fields)
    }

    /// A result with a place for an error that is a value.
    pub(super) fn pair(&mut self, value: Value, error: Value) -> Option<Value> {
        self.group_of(PAIR, &[value, error])
    }

    /// The members of a tuple or a pair of results of type `t`, as another one.
    pub(super) fn regroup(&mut self, t: Ty, members: &[Value]) -> Option<Value> {
        let template = self.types.template(t);
        self.group_of(template, members)
    }

    fn group_of(&mut self, t: Ty, fields: &[Value]) -> Option<Value> {
        let c = self.constructors(t).next()?;
        let fields: Few<_> = fields.iter().map(|&v| self.materialize(v)).collect();
        let made = self.build(c, &fields, t);
        if let &[_, (error, _)] = &*fields
            && t == PAIR
        {
            self.set_errors(made.0, self.errors_of(error));
        }
        let start = narrow(self.members.len());
        self.members.extend_from_slice(&fields);
        let end = narrow(self.members.len());
        if start != end {
            self.lists.entry(made.0).or_default().members = start..end;
        }
        Some(made)
    }

    /// The members of a tuple that this function made.
    pub(super) fn made_from(&mut self, (v, t): Value) -> Option<Few<Value>> {
        if self.members.is_empty() {
            return None;
        }
        // A result can have the same number as the tuple in it.
        let n = self.width(t).filter(|&n| n > 0)?;
        let members = &self.lists.get(&v)?.members;
        let members = &self.members[wide(members.start)..wide(members.end)];
        (members.len() == n).then(|| members.iter().copied().collect())
    }

    /// Whether a function takes the members of a tuple apart, because its signature
    /// has one and nothing can still change the types of its arguments.
    pub(super) fn takes_tuples(&mut self, id: usize, sig: &Signature<'_>) -> bool {
        let args = self.instances[id].args();
        let mut written = args.clone().zip(sig.args);
        let any = written.any(|(i, t)| {
            matches!(t, Type::Applied(..)) && self.tuple_argument(self.args[i]).is_some()
        });
        any && !args
            .into_iter()
            .any(|i| matches!({ self.args[i] }, Arg::Data(t) if self.unknown(t)))
    }

    pub(super) fn tuple_argument(&mut self, arg: Arg) -> Option<Few<Ty>> {
        let Arg::Data(t) = arg else {
            return None;
        };
        self.few_members(t)
    }

    /// The types of a tuple's members, if registers can hold them all.
    pub(super) fn few_members(&mut self, t: Ty) -> Option<Few<Ty>> {
        let t = self.types.root(t);
        let n = self.width(t).filter(|n| t <= LAST && matches!(n, 2..=3))?;
        (0..n).map(|i| self.types.given(t, i)).collect()
    }

    /// Replace tuple arguments with their members, leaving captures alone.
    pub(super) fn pass_members(&mut self, id: usize, base: usize) -> Option<()> {
        let packed = self.inputs.split_off(base);
        let mut rest = packed.into_iter();
        for i in self.instances[id].args() {
            let arg = self.args[i];
            let Some(types) = self.tuple_argument(arg) else {
                let slots = self.slots(arg);
                self.inputs.extend(rest.by_ref().take(slots));
                continue;
            };
            let v = rest.next()?;
            for (j, &ty) in types.iter().enumerate() {
                let field = self.ssa.field(v, j, ty);
                self.inputs.push(field);
            }
        }
        // What the function itself captures follows its arguments.
        self.inputs.extend(rest);
        Some(())
    }

    /// Read every member of a tuple.
    pub(super) fn members_of(&mut self, (v, t): Value) -> Option<Few<Value>> {
        if let Some(members) = self.made_from((v, t)) {
            return Some(members);
        }
        self.width(t)?;
        let template = self.types.template(t);
        let c = self.constructors(template).next()?;
        let mut args = self.parameters_of(c.ty, t)?;
        let read = |(i, &field)| {
            let t = self.schema(c.ty, field, None, &mut args)?;
            let field = self.field_of(v, c.slot(i), t);
            self.member_errors(v, (field, t));
            Some((field, t))
        };
        let members = c.fields.iter().enumerate().map(read);
        let members: Few<_> = members.collect::<Option<_>>()?;
        if self.carries((v, t)) {
            self.set_errors(members[0].0, Some(0));
            let cases = self.lists.get(&v).and_then(|f| f.cases.get());
            self.set_cases(members[0].0, cases);
            let inner = || self.lists.get(&v)?.inner.get();
            let errors = self.errors_of(v).or_else(inner);
            self.set_errors(members[1].0, errors);
        }
        Some(members)
    }

    /// How many members a tuple has.
    pub(super) fn width(&mut self, t: Ty) -> Option<usize> {
        members(self.types.template(t))
    }

    /// Store a value in the same way as another of type `expected`.
    pub(super) fn like(&mut self, value: Value, expected: Ty) -> Option<Value> {
        if value.1 == FAILED {
            let union = self.types.root(expected);
            if self.is_union(union) && self.is_error(value) {
                return self.widened(value.0, union);
            }
            let t = if self.is_result(expected) {
                self.types.root(expected)
            } else {
                FAILED
            };
            return Some((value.0, t));
        }
        let value = if self.valued && self.width(expected) == Some(2) {
            self.halved(value)?
        } else {
            value
        };
        let value = if self.valued && value.1 != expected {
            self.members_kept(value, expected)?
        } else {
            value
        };
        if untyped(value.1) {
            return self.typed_as(value, expected);
        }
        Some(value)
    }

    /// A tuple whose members have a place for an error that is a value where those
    /// of `expected` do.
    pub(super) fn members_kept(&mut self, value: Value, expected: Ty) -> Option<Value> {
        let expected = self.types.root(expected);
        let n = self.width(expected).filter(|&n| n > 1);
        if n.is_none() || n != self.width(value.1) || self.carried(expected).is_some() {
            return Some(value);
        }
        let types = (0..n?).map(|i| self.types.given(expected, i));
        let Some(types) = types.collect::<Option<Few<_>>>() else {
            return Some(value);
        };
        if !types.iter().any(|&t| self.carried(t).is_some()) {
            return Some(value);
        }
        let mut members = self.members_of(value)?.to_vec();
        let mut changed = false;
        for (member, &t) in members.iter_mut().zip(&*types) {
            let kept = self.kept_as(*member, t)?;
            changed |= kept != *member;
            *member = kept;
        }
        if changed {
            self.tuple(&members)
        } else {
            Some(value)
        }
    }

    /// A value for a place with the type `t`. A result can need a place for an error
    /// that is a value.
    pub(super) fn kept_as(&mut self, value: Value, t: Ty) -> Option<Value> {
        if !self.valued || !self.is_result(value.1) || self.carried(t).is_none() {
            return Some(value);
        }
        let value = self.halved(value)?;
        self.with_fields_kept(value, t)
    }

    /// A result with a place for an error that is a value if another one has it.
    pub(super) fn halved_like(&mut self, value: Value, other: Value) -> Option<Value> {
        if self.carries(other) && !self.carries(value) {
            return self.halved(value);
        }
        Some(value)
    }

    /// A result with a place for an error that is a value.
    fn halved(&mut self, value: Value) -> Option<Value> {
        if self.attempts.sure.contains(&value)
            || value.1 != FAILED && self.is_result(value.1) && self.own_errors(value) == Some(0)
        {
            return self.half(value, true);
        }
        Some(value)
    }

    pub(super) fn is_result(&mut self, t: Ty) -> bool {
        t == FAILED || self.types.template(t) == RESULT
    }

    /// The type of the value in a result.
    pub(super) fn payload(&mut self, t: Ty) -> Option<Ty> {
        (self.types.template(t) == RESULT).then_some(())?;
        let root = self.types.root(t);
        self.types.given(root, 0)
    }

    /// Check functions that wait for their turn until the type of the list in a
    /// result is known. The call that returned it can end in a call of another
    /// function, or of itself with a longer list.
    fn decide(&mut self, t: Ty) -> Option<Ty> {
        let mut id = 0;
        while id < self.instances.len()
            && let Some(inner) = self.payload(t)
            && self.types.empty(inner)
        {
            if self.instances[id].state & super::STARTED == 0 {
                self.force(id)?;
            }
            id += 1;
        }
        self.types.fix(t)
    }

    /// Check functions that wait for their turn until the type of the error in a
    /// result is known. The function that `Result(a, _)` came from decides it.
    pub(super) fn decide_error(&mut self, t: Ty) -> Option<()> {
        let inner = self.payload(t)?;
        let mut id = 0;
        while id < self.instances.len() && self.unknown_error(inner) {
            let instance = &self.instances[id];
            let error = self.types.root(inner);
            // One that calls another leaves the error to it, which comes later.
            if instance.state & super::STARTED == 0 && self.types.mentions(instance.result, error) {
                self.force(id)?;
            }
            id += 1;
        }
        Some(())
    }

    /// Do this for every result in a type.
    pub(super) fn decide_errors(&mut self, t: Ty) -> Option<()> {
        let t = self.types.root(t);
        if !self.valued || !self.types.has_arguments(t) {
            return Some(());
        }
        if let Some((_, error)) = self.carried(t) {
            self.decide_error(error)?;
        }
        let mut i = 0;
        while let Some(part) = self.types.given(t, i) {
            self.decide_errors(part)?;
            i += 1;
        }
        Some(())
    }

    pub(super) fn unknown_error(&mut self, t: Ty) -> bool {
        let t = self.types.root(t);
        variable(t) && !self.types.undecided(t)
    }

    /// A result without its error, and the error if it's a value.
    pub(super) fn halves(&mut self, (v, t): Value) -> Option<(Value, Option<Value>)> {
        if !self.carries((v, t)) {
            return Some(((v, t), None));
        }
        let fields = self.members_of((v, t))?;
        Some((fields[0], Some(fields[1])))
    }

    /// Whether a value is a result whose error is a value.
    pub(super) fn carries(&mut self, (_, t): Value) -> bool {
        self.valued && self.types.template(t) == PAIR
    }

    /// The types of both halves, in one place.
    pub(super) fn carried(&mut self, t: Ty) -> Option<(Ty, Ty)> {
        if self.types.template(t) != PAIR {
            return None;
        }
        let root = self.types.root(t);
        let (a, b) = (self.types.given(root, 0)?, self.types.given(root, 1)?);
        Some((a, b))
    }

    /// The word that says whether a result is `Ok`.
    pub(super) fn code(&mut self, (v, t): Value) -> Option<Val> {
        if t != FAILED {
            self.payload(t)?;
        }
        Some(v)
    }

    /// The error in a result that isn't `Ok`, for a result of any type.
    pub(super) fn failure(&mut self, code: Val) -> Value {
        let error = self.ssa.binary(Bin::To, code, code, FAILED);
        let errors = self.outcomes_of(code);
        self.set_errors(error, errors);
        self.set_cases(error, errors);
        (error, FAILED)
    }

    /// Whether a value is the error that a result held, and not a result.
    pub(super) fn is_error(&self, (v, t): Value) -> bool {
        t == FAILED && self.lists.get(&v).is_some_and(|f| f.cases.get().is_some())
    }

    /// The value in a result that is `Ok`.
    pub(super) fn success(&mut self, half: Value) -> Option<Value> {
        let (v, t) = self.held(half)?;
        let root = self.types.root(t);
        if !self.is_union(root) {
            return Some((v, t));
        }
        // The errors of the result aren't the ones that this value can be.
        let value = self.apart(v, root);
        let cases = self.lists.get(&half.0).and_then(|f| f.cases.get());
        self.set_errors(value, cases);
        Some((value, t))
    }

    /// The value or the error in half of a result.
    pub(super) fn held(&mut self, (v, t): Value) -> Option<Value> {
        let t = self.decide(t)?;
        let (inner, known) = if let Some(inner) = payload(self.types.layout(t)) {
            (inner, true)
        } else {
            // Its use can still decide what it holds.
            let inner = self.payload(t)?;
            let root = self.types.root(inner);
            (inner, variable(root) || self.types.has_arguments(root))
        };
        if self.width(inner) == Some(1) {
            return self.members_of((v, inner))?.first().copied();
        }
        known.then_some((v, inner))
    }

    /// The halves of what the current function returns.
    fn wanted(&mut self, expected: Ty) -> Option<(Ty, Ty)> {
        self.valued.then(|| self.carried(expected))?
    }

    /// A tuple that the current function can return.
    pub(super) fn written_tuple(&mut self, members: &[Value]) -> Option<Value> {
        let made = self.tuple(members)?;
        if !self.valued {
            return Some(made);
        }
        let expected = self.held.unwrap_or_else(|| self.return_type());
        self.members_kept(made, expected)
    }

    fn return_type(&mut self) -> Ty {
        if self.frame.inline.is_some() {
            FAILED
        } else {
            self.types.root(self.instances[self.frame.id].result)
        }
    }

    /// An expression where a value of type `expected` belongs. A written result or list
    /// starts from that type, and so does what it holds.
    #[inline]
    pub(super) fn written(&mut self, expected: Option<Ty>, next: u16) -> Option<Value> {
        if let Some(expected) = expected
            && matches!(self.kind(), TypeIdent | LBracket | LBrace)
        {
            return self.written_as(expected, next);
        }
        self.expr(next)
    }

    #[inline(never)]
    fn written_as(&mut self, expected: Ty, next: u16) -> Option<Value> {
        let f = &self.frame;
        let tokens = &f.tokens[f.at..];
        let tag = tokens[0].text(f.file.source);
        let result = matches!(tag, ty::OK | ty::ERROR);
        // A method call or an operator would give the value another type.
        let inner = &tokens[usize::from(result)..];
        let whole = (result || tokens[0].kind == LBracket)
            && super::pairs::closing(inner)
                .is_some_and(|end| matches!(inner[end + 1].kind, Comma | RParen | RBracket));
        if !whole {
            self.place = (tokens[0].start, expected);
            return self.expr(next);
        }
        self.frame.at += 1;
        if result {
            return self.result_as(tag == ty::OK, expected, next);
        }
        let item = self.item_of(expected);
        let list = self.list_items(None, item, next)?;
        self.eat(RBracket)?;
        Some(list)
    }

    /// What the items of a list are, without the tuple around each result.
    pub(super) fn item_of(&mut self, list: Ty) -> Option<Ty> {
        let item = self.types.item(list)?;
        if self.width(item) == Some(1) {
            return self.types.given(item, 0);
        }
        Some(item)
    }

    /// `Ok(value)` or `Error(error)`, after its name.
    pub(super) fn result_constructor(&mut self, ok: bool, next: u16) -> Option<Value> {
        let held = self.kept_type(self.frame.at);
        let expected = held.unwrap_or_else(|| self.return_type());
        self.result_as(ok, expected, next)
    }

    /// The type to expect for a value whose bracket opens at `at`. A match or a method
    /// can take a result of another type than its own.
    pub(super) fn kept_type(&mut self, at: usize) -> Option<Ty> {
        let expected = self.held.unwrap_or_else(|| self.return_type());
        let result = self.is_result(expected) || self.carried(expected).is_some();
        if expected == FAILED || !result {
            return self.held;
        }
        let tokens = &self.frame.tokens[at..];
        let after = super::pairs::closing(tokens).and_then(|end| tokens.get(end + 1));
        let used = after.is_some_and(|t| matches!(t.kind, Dot | KwIs | EqEq | Ne | Question));
        if used { Some(FAILED) } else { self.held }
    }

    /// An expression for a part of another value, which has the type `t` if it is known.
    pub(super) fn part(&mut self, t: Option<Ty>, next: u16) -> Option<Value> {
        let outer = self.held.replace(t.unwrap_or(FAILED));
        let value = self.written(t, next);
        self.held = outer;
        value
    }

    fn result_as(&mut self, ok: bool, expected: Ty, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        let wanted = self.wanted(expected);
        if !ok {
            return self.error_as(expected, wanted, next);
        }
        let payload = self.payload(wanted.map_or(expected, |w| w.0));
        let value = self.part(payload, next)?;
        self.end_args()?;
        if let Some((a, b)) = wanted {
            let value = self.boxed(value)?;
            let value = self.passed(value, a)?;
            let none = self.missing();
            self.set_errors(none.0, Some(0));
            return self.pair(value, (none.0, b));
        }
        let value = self.materialize(value);
        let wanted = self.payload(expected).unwrap_or(NUM);
        let value = self.typed_as(value, wanted)?;
        let value = self.passed(value, expected)?;
        self.attempts.sure.push(value);
        Some(value)
    }

    /// `Error(error)`, after the parenthesis. `wanted` has both halves of `expected`.
    fn error_as(&mut self, expected: Ty, wanted: Option<(Ty, Ty)>, next: u16) -> Option<Value> {
        let own = wanted.and_then(|w| self.own_error(w.1));
        let error = if let Some(c) = own {
            self.frame.at += 1;
            self.construct(c, next)?
        } else {
            self.written_error(next)?
        };
        self.end_args()?;
        let union = self.types.root(error.1);
        if wanted.is_none() && self.types.template(expected) == RESULT && self.is_union(union) {
            return self.narrowed(error.0, union);
        }
        if error.1 == FAILED {
            return self.with_fields_kept(error, expected);
        }
        self.valued = true;
        let labels = self.errors_of(error.0).filter(|_| self.is_union(union));
        let error = self.boxed(error)?;
        let error = if variable(self.types.root(error.1)) {
            // The caller decides the type, as in `f : Result(a, e) -> Result(b, e)`.
            let error = (error.0, self.types.apply(RESULT, vec![error.1])?);
            self.set_errors(error.0, labels);
            error
        } else {
            self.failed(error, wanted.map_or(FAILED, |w| w.1))?
        };
        self.half(error, false)
    }

    /// The error half of a result. The error succeeds there, but what is known about it
    /// still says which failures a caller can match or show.
    fn failed(&mut self, error: Value, expected: Ty) -> Option<Value> {
        let union = self.types.root(error.1);
        let labels = self.errors_of(error.0).filter(|_| self.is_union(union));
        let error = self.succeed(error, expected)?;
        self.set_errors(error.0, labels);
        Some(error)
    }

    /// `Ok(value)`, whose type is `expected` if that is a result.
    fn passed(&mut self, value: Value, expected: Ty) -> Option<Value> {
        let root = self.types.root(value.1);
        if !self.is_union(root) {
            return self.succeed(value, expected);
        }
        let own = self.apart(value.0, root);
        let result = self.succeed((own, root), expected)?;
        self.set_cases(result.0, self.errors_of(value.0));
        Some(result)
    }

    /// The same value with a number of its own, so that what is known about each differs.
    fn apart(&mut self, v: Val, t: Ty) -> Val {
        let left = self.ssa.exit([v]);
        self.ssa.meet(&[left], [self.types.layout(t)])
    }

    /// A result with this value. Another result can have type `expected`.
    pub(super) fn succeed(&mut self, value: Value, expected: Ty) -> Option<Value> {
        let value = self.succeed_as(value, expected)?;
        if self.nests(value.1) {
            self.set_own_errors(value, Some(0));
            return Some(value);
        }
        let errors = self.errors_of(value.0);
        if errors.is_some_and(|errors| errors != 0) {
            // The value is what `?` or a match read from another result.
            let v = self.apart(value.0, value.1);
            self.set_errors(v, Some(0));
            return Some((v, value.1));
        }
        self.set_errors(value.0, Some(0));
        Some(value)
    }

    fn succeed_as(&mut self, (v, t): Value, expected: Ty) -> Option<Value> {
        let wanted = self.payload(expected);
        // Another result doesn't have to hold a list too.
        let hint = wanted.filter(|&w| self.types.item(t).is_none() || self.types.item(w).is_some());
        let t = self.settle(t, hint.unwrap_or(NUM))?;
        let t = self.types.root(t);
        if self.types.undecided(t) {
            let wanted = wanted.map(|t| self.types.root(t));
            let number = wanted.filter(|&t| integer(t)).unwrap_or(NAT);
            self.types.unify(t, number)?;
        }
        let t = self.types.fix(t)?;
        if Types::is_open(t) {
            // A later use can decide the arguments of the type.
            let (v, t) = self.stored((v, t))?;
            return Some((v, self.types.apply(RESULT, vec![t])?));
        }
        let t = self.types.layout(t);
        let wanted = wanted.map(|t| self.types.root(t));
        let t = wanted.filter(|&w| t == NUM && integer(w)).unwrap_or(t);
        if let Some(t) = result(t) {
            return Some((v, t));
        }
        let c = self.constructors(tuple(1)?).next()?;
        let (v, t) = self.construct_from(c, &[(v, t)])?;
        Some((v, result(self.types.layout(t))?))
    }

    /// The value in a result before `?`.
    pub(super) fn attempt(&mut self, value: Value) -> Option<Value> {
        (!self.attempts.skipped).then_some(())?;
        let (value, error) = self.halves(value)?;
        let code = self.code(value)?;
        let test = self.succeeds(code, true);
        let mut attempts = std::mem::take(&mut self.attempts);
        let mut failed = Failed::default();
        self.check(test, &mut failed);
        let passed = self.ssa.exit([]);
        self.otherwise(&failed)?;
        let expected = self.return_type();
        // Check a fieldless error before widening it into a union.
        if error.is_none() && self.frame.inline.is_none() {
            let (file, d) = self.definition(self.instances[self.frame.id].def);
            let declared = self.declared_errors(file, d, d.arity());
            self.only_declared(declared, self.outcomes_of(code))?;
        }
        if let Some(error) = error {
            self.leave(error, attempts.exits.get_or_insert_default())?;
        } else if let Some(union) = self.left_union(expected, &attempts) {
            let error = self.widened(code, union)?;
            let error = self.failed(error, FAILED)?;
            self.leave(error, attempts.exits.get_or_insert_default())?;
        } else {
            let code = self.failure(code).0;
            let errors = self.errors_of(code);
            let known = if attempts.codes.is_empty() {
                Some(0)
            } else {
                attempts.errors
            };
            attempts.errors = known.zip(errors).map(|(a, b)| a | b);
            attempts.codes.push(self.ssa.exit([code]));
        }
        self.ssa.meet(&[passed], []);
        self.attempts = attempts;
        if value.1 == FAILED || self.ssa.number(value.0) == Some(-1) {
            // `Error(error)?` always leaves.
            return Some((value.0, self.types.never()));
        }
        self.success(value)
    }

    /// The type of the errors with fields that a result can hold.
    fn carried_union(&mut self, value: Value) -> Option<Ty> {
        let (_, error) = self.halves(value)?;
        let union = self.payload(error?.1)?;
        let union = self.types.root(union);
        self.is_union(union).then_some(union)
    }

    /// The type of errors that the function returns, or that an earlier `?` left with.
    fn left_union(&mut self, expected: Ty, attempts: &Attempts) -> Option<Ty> {
        self.wanted_union(expected).or_else(|| {
            let error = attempts.exits.as_ref()?.first?.1;
            let union = self.payload(error)?;
            Some(self.types.root(union))
        })
    }

    /// The result of a function or lambda, whose body can leave at each `?`.
    /// `outer` has the attempts of the function around it.
    pub(super) fn attempted(&mut self, mut value: Value, outer: Attempts) -> Option<Value> {
        if let Some(exits) = &self.attempts.exits {
            let error = exits.first?.1;
            value = self.halved(value)?;
            if self.is_result(value.1) {
                let union = self.payload(error)?;
                let union = self.types.root(union);
                value = self.beside(value, union)?;
            }
        }
        let mut left = std::mem::replace(&mut self.attempts, outer);
        if left.sure.contains(&value) {
            self.attempts.sure.push(value);
        }
        let yes = self.ssa.block();
        self.widen_codes(value, &mut left)?;
        let error = if !left.codes.is_empty() {
            let code = self.ssa.meet(&left.codes, [FAILED]);
            self.set_errors(code, left.errors);
            Some((code, FAILED))
        } else if let Some(exits) = &left.exits {
            let error = self.met(exits)?;
            Some(self.half(error, false)?)
        } else {
            None
        };
        if let Some(error) = error {
            value = self.join(Val::NONE, (yes, value), (self.ssa.block(), error))?;
        }
        let Some(returns) = &mut left.returns else {
            return Some(value);
        };
        self.leave(value, returns)?;
        self.met(returns)
    }

    /// Give the errors without fields that left before one that has them its type.
    fn widen_codes(&mut self, value: Value, left: &mut Attempts) -> Option<()> {
        if !left.codes.is_empty()
            && let Some(union) = self
                .left_union(FAILED, left)
                .or_else(|| self.carried_union(value))
        {
            let code = self.ssa.meet(&left.codes, [FAILED]);
            self.set_errors(code, left.errors);
            let error = self.widened(code, union)?;
            let error = self.failed(error, FAILED)?;
            self.leave(error, left.exits.get_or_insert_default())?;
            left.codes.clear();
        }
        Some(())
    }

    /// A return leaves the enclosing function or lambda, even inside a block.
    pub(super) fn early_return(&mut self, next: u16) -> Option<()> {
        let held = self.held.take();
        let value = self.expr(next)?;
        self.held = held;
        let expected = self.return_type();
        let value = self.with_fields_kept(value, expected)?;
        let mut returns = self.attempts.returns.take().unwrap_or_default();
        self.leave(value, &mut returns)?;
        self.attempts.returns = Some(returns);
        Some(())
    }

    /// The two halves of a result, if only the value or only the error is there.
    pub(super) fn half(&mut self, half: Value, ok: bool) -> Option<Value> {
        // An arm that is already over can need this half.
        let none = self.ssa.early(-1, FAILED);
        self.set_errors(none, Some(0));
        let none = self.boxed((none, FAILED))?;
        if ok {
            self.pair(half, none)
        } else {
            self.pair(none, half)
        }
    }

    /// The name of every error in a set, and how many fields it has.
    pub(super) fn named_errors(&self) -> &[(&'a str, usize)] {
        self.named_errors.get_or_init(|| {
            let sets = self.files[..self.sources].iter();
            let mut seen = FxHashSet::default();
            let all = sets.flat_map(|f| f.error_sets.iter().flatten());
            all.filter(|&&tag| seen.insert(tag)).copied().collect()
        })
    }

    /// The errors without fields, as in `Error(Late)`, that no set has.
    fn loose_errors(&self) -> &[(&'a str, usize)] {
        self.loose_errors.get_or_init(|| {
            let mut all: Vec<(&str, usize)> = Vec::new();
            for file in &self.files[..self.sources] {
                for tag in file.bare_errors() {
                    let mut known = self.named_errors().iter().chain(&all);
                    let known = known.any(|e| is_written(e.0, tag));
                    if !known && library_tag(tag).is_none() {
                        all.push((tag, 0));
                    }
                }
            }
            all
        })
    }

    /// The number that a result holds for an error without fields. -1 is an
    /// error without a name.
    fn error_code(&self, tag: &str) -> i64 {
        self.error_named(tag).map_or(-1, |e| e.0)
    }

    /// The name of the error without fields that the source writes as `tag`.
    fn plain_error<'t>(&'t self, tag: &'t str) -> &'t str {
        let named = self.named_errors().iter();
        let mut same = named.filter(|t| t.1 == 0 && is_written(t.0, tag));
        same.next().map_or(tag, |t| t.0)
    }

    /// The number of an error, and whether reading the input can return it.
    fn error_named(&self, tag: &str) -> Option<(i64, bool)> {
        let (i, read) = library_tag(tag).or_else(|| {
            let named = self.named_errors();
            let i = named.iter().position(|t| t.0 == tag).or_else(|| {
                let i = self.loose_errors().iter().position(|t| t.0 == tag)?;
                Some(named.len() + i)
            })?;
            Some((TAGS.len() + i, false))
        })?;
        Some((-2 - i64::from(narrow(i)), read))
    }

    /// The number and name of each error that a result can have, if they are known
    /// and none has fields.
    pub(super) fn error_names(&self, code: Val) -> Option<Vec<(i64, &'a str)>> {
        let tags = TAGS.iter().map(|tag| (tag.0, 0));
        let named = self.named_errors().iter().chain(self.loose_errors());
        let all: Vec<_> = tags.chain(named.copied()).collect();
        let errors = self.outcomes_of(code);
        // A tuple can hide the set of possible errors. Retry with all
        // fields before assuming that every error here is just a name.
        if errors.is_none() && self.files.iter().any(|f| f.erased_fields) {
            return None;
        }
        // Any error without fields can come from a call that takes a function.
        let mut errors = errors.unwrap_or_else(|| {
            let places = (0..).zip(&all).filter(|(_, e)| e.1 == 0);
            places.fold(0, |errors, (i, _)| errors | one_error(-2 - i).unwrap_or(0))
        });
        let mut found = Vec::new();
        while errors != 0 {
            let i = wide(errors.trailing_zeros()).checked_sub(1)?;
            errors &= errors - 1;
            let &(name, fields) = all.get(i)?;
            (fields == 0).then_some(())?;
            found.push((-2 - i64::from(narrow(i)), written_name(name)));
        }
        Some(found)
    }

    /// The error that the library calls `tag`.
    pub(super) fn known_error(&mut self, tag: &str) -> Value {
        self.numbered_error(self.error_code(self.plain_error(tag)))
    }

    /// The value of an error without fields that isn't in `Error`, as in
    /// `set_error(if ended then Missing else Late)`.
    #[cold]
    pub(super) fn error_value(&mut self, tag: &str) -> Option<Value> {
        let (code, _) = self.error_named(self.plain_error(tag))?;
        let (error, t) = self.numbered_error(code);
        self.set_cases(error, one_error(code));
        Some((error, t))
    }

    fn numbered_error(&mut self, code: i64) -> Value {
        let error = self.ssa.bind(Inst::Num(code), FAILED);
        self.set_errors(error, one_error(code));
        (error, FAILED)
    }

    /// Check that the program needs no name for an error of the input.
    pub(super) fn unnamed(&mut self, (named, read): (bool, bool)) -> Option<()> {
        self.unnamed.0 |= named;
        self.unnamed.1 |= read;
        if self.unnamed == (true, true) {
            return self.types.fail("can't tell the errors of the input apart");
        }
        Some(())
    }

    /// The errors that a signature gives for an argument, or for the result.
    pub(super) fn declared_errors(&self, file: &Index, d: Def, i: usize) -> Option<Errors> {
        if let Some(entry) = file.origin
            && i == d.arity()
            && entry.errors != 0
        {
            return Some(entry.errors.into());
        }
        if !d.fails() {
            return None;
        }
        self.set_of(file, &file.outcomes, d, i)
    }

    /// Take the constructors that the value in the result of a call can have.
    pub(super) fn declare_value(&mut self, file: &Index, d: Def, (v, t): Value) {
        if file.values.is_empty() {
            return;
        }
        let cases = self.set_of(file, &file.values, d, d.arity());
        let v = match self.made_from((v, t)).as_deref() {
            Some(&[value, _]) if self.carries((v, t)) => value.0,
            _ => v,
        };
        self.set_cases(v, cases);
    }

    fn set_cases(&mut self, v: Val, cases: Option<Errors>) {
        if let Some(cases) = cases {
            self.lists.entry(v).or_default().cases = KnownErrors::new(cases);
        }
    }

    /// The set of `all` for an argument or the result of a signature.
    fn set_of(&self, file: &Index, all: &[(u32, u32)], d: Def, i: usize) -> Option<Errors> {
        let at = d.signature.checked_sub(1)? + narrow(i);
        let i = all.binary_search_by_key(&at, |o| o.0).ok()?;
        self.set_bits(file, all[i].1)
    }

    /// Take the errors of a result in a field from the declaration of its type. If that
    /// has none, all fields with this name have to agree.
    pub(super) fn field_errors(&mut self, owner: Ty, place: (&str, u32), value: Value) {
        let holds = self.is_result(value.1) || self.is_union(value.1);
        if scalar(value.1) || !holds || self.own_errors(value).is_some() {
            return;
        }
        let errors = self.set_in_field(Some(owner), place);
        if errors.is_some() {
            self.set_own_errors(value, errors);
        }
    }

    /// The errors that a declaration gives for a field.
    pub(super) fn set_in_field(&mut self, owner: Option<Ty>, place: (&str, u32)) -> Option<Errors> {
        let owner = owner.map(|t| self.types.template(t));
        let files = self.files[..self.sources].iter();
        let all = files.flat_map(|f| f.fields.iter().map(move |field| (f, field)));
        let same = all.filter(|(_, field)| field.place == place);
        let same: Vec<_> = same.collect();
        let known = same.iter().any(|(_, field)| Some(field.owner) == owner);
        let same = same
            .iter()
            .filter(|(_, f)| !known || Some(f.owner) == owner);
        let mut sets = same.map(|(f, field)| self.set_bits(f, field.set));
        let first = sets.next().flatten()?;
        sets.all(|set| set == Some(first)).then_some(first)
    }

    /// A bit for each error in a set of a file.
    fn set_bits(&self, file: &Index, set: u32) -> Option<Errors> {
        let sets = file.error_sets.iter().map(|set| {
            let mut codes = set.iter().map(|t| self.error_code(t.0));
            codes.try_fold(0, |all, code| Some(all | one_error(code)?))
        });
        file.error_bits.get_or_init(|| sets.collect())[wide(set)]
    }

    /// Whether a type holds the errors of sets such as `[Missing, Malformed(Nat)]`.
    pub(super) const fn is_union(&self, t: Ty) -> bool {
        self.valued && t == ERRORS
    }

    pub(super) fn one_of(&self, tag: &str) -> Option<Errors> {
        one_error(self.error_code(tag))
    }

    /// The same for an error without fields, by the name that the source writes.
    pub(super) fn one_written(&self, tag: &str) -> Option<Errors> {
        self.one_of(self.plain_error(tag))
    }

    /// The errors that a value whose type is a union can be.
    pub(super) fn union_errors(&self, (v, t): Value) -> Option<Errors> {
        if let Some(errors) = self.errors_of(v) {
            return Some(errors);
        }
        let mut tags = self.constructors(t);
        tags.try_fold(0, |all, c| Some(all | self.one_of(c.name)?))
    }

    /// How many errors a value can be, if it can be `tag`.
    pub(super) fn errors_with(&mut self, value: Value, tag: &str) -> Option<usize> {
        let mut errors = self.union_errors(value)?;
        if self.frame.file.in_library() {
            // The function that a library function takes doesn't have to fail this way.
            errors |= self.one_of(tag).unwrap_or(0);
        }
        if self.one_of(tag).is_none_or(|e| errors & e == 0) {
            return self.types.fail(format!("this result has no error {tag}"));
        }
        Some(wide(errors.count_ones()))
    }

    /// The error with the number `code`, which has no fields, as one of a set
    /// whose errors can have fields.
    fn widened(&mut self, code: Val, union: Ty) -> Option<Value> {
        let known = self.outcomes_of(code).filter(|&e| e > 0);
        let Some(mut errors) = known.or_else(|| self.any_error()) else {
            return self
                .types
                .fail("the errors of this result need a signature");
        };
        let all = errors;
        let mut union = self.types.root(union);
        if variable(union) {
            self.types.unify(union, ERRORS)?;
            union = ERRORS;
        }
        let mut value = None;
        while errors != 0 {
            let number = -1 - i64::from(errors.trailing_zeros());
            errors &= errors - 1;
            let named = |c: &&Constructor<'_>| self.error_code(c.name) == number;
            let Some(c) = self.constructors(union).find(named) else {
                return self.types.fail("the signature has no such error");
            };
            c.fields.is_empty().then_some(())?;
            let (error, _) = self.build(c, &[], union);
            value = Some(match value {
                None => error,
                Some(other) => {
                    let number = self.ssa.int(number);
                    let test = self.ssa.binary(Bin::Eq, code, number, BOOL);
                    self.ssa.select(test, error, other, union)
                }
            });
        }
        self.set_errors(value?, Some(all));
        Some((value?, union))
    }

    /// Every error without fields, for a library function whose callback has errors that
    /// nothing says.
    #[cold]
    fn any_error(&self) -> Option<Errors> {
        self.frame.file.in_library().then_some(())?;
        let own = self.files[..self.sources].iter();
        let mut own = own
            .filter(|f| !f.in_library())
            .flat_map(|f| f.bare_errors());
        let loose = self.loose_errors();
        own.all(|tag| loose.iter().all(|e| e.0 != tag))
            .then_some(())?;
        let mut all = self.constructors(ERRORS).filter(|c| c.fields.is_empty());
        all.try_fold(0, |all, c| Some(all | one_error(self.error_code(c.name))?))
    }

    /// A result that holds the number of an error, which has the type of a set whose
    /// errors can have fields.
    fn narrowed(&mut self, error: Val, union: Ty) -> Option<Value> {
        let Some(errors) = self.union_errors((error, union)) else {
            return self
                .types
                .fail("the errors of this result need a signature");
        };
        let mut value = None;
        for c in self.constructors(union) {
            if self.one_of(c.name).is_none_or(|e| errors & e == 0) {
                continue;
            }
            c.fields.is_empty().then_some(())?;
            let code = self.ssa.int(self.error_code(c.name));
            value = Some(match value {
                None => code,
                Some(other) => {
                    let test = self.has_tag(error, c);
                    self.ssa.select(test, code, other, FAILED)
                }
            });
        }
        self.set_errors(value?, Some(errors));
        Some((value?, FAILED))
    }

    /// The type of errors that the current function returns, if some have fields.
    fn wanted_union(&mut self, expected: Ty) -> Option<Ty> {
        let (_, error) = self.wanted(expected)?;
        let error = self.payload(error)?;
        let error = self.types.root(error);
        if variable(error) {
            // The caller can have errors with fields when this file has none.
            return Some(ERRORS);
        }
        self.is_union(error).then_some(error)
    }

    /// Take the errors in the value of an argument or a call from its signature.
    pub(super) fn declare_errors(&mut self, errors: Option<Errors>, value: Value) {
        if self.is_result(value.1) || self.is_union(value.1) || self.carries(value) {
            self.set_own_errors(value, errors);
        } else {
            self.set_inner(value.0, errors);
        }
        if errors.is_some() {
            for &member in &*self.made_from(value).unwrap_or_default() {
                self.declare_errors(errors, member);
            }
        }
    }

    /// Check that a value with an error whose fields are kept is one that a
    /// signature declares. A match relies on this to read the right fields.
    pub(super) fn within(&mut self, declared: Option<Errors>, value: Value) -> Option<()> {
        let Some(declared) = declared else {
            return Some(());
        };
        let (v, t) = match self.halves(value)?.1 {
            Some((v, t)) => (v, self.payload(t)?),
            None => value,
        };
        let t = self.types.root(t);
        if !self.is_union(t) || self.ssa.number(v) == Some(-1) {
            return Some(());
        }
        let errors = if t == ERRORS {
            // The result of a generic function such as `close_after!` says nothing
            // about its errors.
            self.errors_of(v)
        } else {
            self.union_errors((v, t))
        };
        if errors.is_some_and(|errors| errors & !declared != 0) {
            return self.types.fail("the signature has no such error");
        }
        Some(())
    }

    /// Check that a function returns no error that its signature leaves out.
    pub(super) fn returns_declared(
        &mut self,
        (file, d): (&Index, Def),
        value: Value,
    ) -> Option<()> {
        let errors = self.either_errors(value, value);
        self.only_declared(self.declared_errors(file, d, d.arity()), errors)
    }

    fn only_declared(&mut self, declared: Option<Errors>, errors: Option<Errors>) -> Option<()> {
        if let (Some(declared), Some(errors)) = (declared, errors)
            && errors & !declared != 0
        {
            return self.types.fail("the signature has no such error");
        }
        Some(())
    }

    /// Check that an argument has no error that the signature leaves out.
    pub(super) fn accepts(&mut self, def: DefId, i: usize, v: Value) -> Option<()> {
        if v.1 == NUM || self.types.undecided(v.1) {
            return Some(());
        }
        let (file, d) = self.definition(def);
        if !d.fails() {
            return Some(());
        }
        let declared = self.declared_errors(file, d, i);
        if self.valued {
            self.within(declared, v)?;
        }
        let errors = self.either_errors(v, v);
        self.only_declared(declared, errors)?;
        let inner = self.lists.get(&v.0).and_then(|f| f.inner.get());
        self.only_declared(declared, inner)
    }

    /// The errors of the results in a list or a tuple also belong to its parts.
    pub(super) fn share_errors(&mut self, from: Val, to: Val) {
        self.set_inner(to, self.lists.get(&from).and_then(|f| f.inner.get()));
    }

    /// Set what `own_errors` returns.
    pub(super) fn set_own_errors(&mut self, (v, t): Value, errors: Option<Errors>) {
        if self.nests(t) {
            let errors = errors.map_or_else(KnownErrors::default, KnownErrors::new);
            self.lists.entry(v).or_default().outer = errors;
        } else {
            self.set_errors(v, errors);
        }
    }

    pub(super) fn set_inner(&mut self, v: Val, errors: Option<Errors>) {
        if let Some(errors) = errors {
            self.lists.entry(v).or_default().inner = KnownErrors::new(errors);
        }
    }

    /// The errors of the results in the items of a list, if all are known.
    pub(super) fn inner_errors(&self, base: usize) -> Option<Errors> {
        let mut items = self.inputs[base..].iter();
        items.try_fold(0, |all, v| Some(all | self.lists.get(v)?.inner.get()?))
    }

    /// The errors that a result can have, if they are known.
    pub(super) fn errors_of(&self, v: Val) -> Option<Errors> {
        self.lists.get(&v)?.errors.get()
    }

    /// The errors of a result, and not those of one inside it.
    pub(super) fn own_errors(&mut self, (v, t): Value) -> Option<Errors> {
        if self.nests(t) {
            return self.lists.get(&v)?.outer.get();
        }
        self.errors_of(v)
    }

    /// The errors of a result, or of the results in a tuple.
    pub(super) fn result_errors(&mut self, value: Value) -> Option<Errors> {
        if self.is_result(value.1) || self.carries(value) {
            return self.own_errors(value);
        }
        let Some(members) = self.made_from(value) else {
            self.width(value.1)?;
            return self.lists.get(&value.0)?.inner.get();
        };
        let mut all = None;
        for &member in &*members {
            if self.is_result(member.1) || self.carries(member) {
                all = Some(all.unwrap_or(0) | self.own_errors(member)?);
            }
        }
        all
    }

    /// The same for the word that says whether a result is `Ok`.
    fn outcomes_of(&self, v: Val) -> Option<Errors> {
        let facts = self.lists.get(&v)?;
        facts.outer.get().or_else(|| facts.errors.get())
    }

    /// Whether a result holds another whose errors have fields. Both have the same
    /// number, since a tuple holds the inner one.
    fn nests(&mut self, t: Ty) -> bool {
        self.valued && t != FAILED && {
            let inner = self.payload(t);
            inner.is_some_and(|t| self.carried(t).is_some())
        }
    }

    /// The errors of either result, if both are known.
    pub(super) fn either_errors(&mut self, a: Value, b: Value) -> Option<Errors> {
        if scalar(a.1) {
            return None;
        }
        Some(self.own_errors(a)? | self.own_errors(b)?)
    }

    pub(super) fn set_errors(&mut self, v: Val, errors: Option<Errors>) {
        if let Some(errors) = errors {
            self.lists.entry(v).or_default().errors = KnownErrors::new(errors);
        }
    }

    /// The error that a pattern names in the result `v`.
    pub(super) fn error_tag(&mut self, v: Val, failed: &mut Failed) -> Option<Pat> {
        let tag = self.take(TypeIdent)?;
        let all = self.named_errors().iter();
        let mut all = all.filter(|t| is_written(t.0, tag)).peekable();
        if all.peek().is_some() && all.all(|t| t.1 > 0) {
            return self
                .types
                .fail(format!("can't tell {tag} from other errors"));
        }
        let code = self.error_named(self.plain_error(tag));
        let (code, read) = code.unwrap_or((-1, false));
        self.unnamed((read, false))?;
        let number = self.ssa.int(code);
        let test = self.ssa.binary(Bin::Eq, v, number, BOOL);
        self.check(test, failed);
        let Some(mut errors) = self.outcomes_of(v) else {
            self.unsure = true;
            return Some(Pat::Some);
        };
        if self.frame.file.in_library() {
            // The function that a library function takes doesn't have to fail this way.
            errors |= one_error(code).unwrap_or(0);
        }
        if one_error(code).is_none_or(|e| errors & e == 0) {
            return self.types.fail(format!("this result has no error {tag}"));
        }
        Some(Pat::Case(
            code.unsigned_abs(),
            wide(errors.count_ones()),
            vec![],
        ))
    }

    /// Take the errors of a result from the tuple that it's a member of.
    pub(super) fn member_errors(&mut self, tuple: Val, (v, t): Value) {
        if let Some(inner) = self.lists.get(&tuple).and_then(|f| f.inner.get())
            && self.is_result(t)
            && !self.payload(t).is_some_and(|t| self.is_union(t))
        {
            self.set_errors(v, Some(inner));
        }
    }

    /// The constructor that comes next, if it is one of the type inside `result`. A
    /// set with parameters has a type of its own, not that of other errors.
    fn own_error(&mut self, result: Ty) -> Option<&'a Constructor<'a>> {
        let t = self.payload(result)?;
        if self.kind() != TypeIdent || self.is_union(t) {
            return None;
        }
        let own = self.types.template(t);
        let tag = self.frame.tokens[self.frame.at].text(self.frame.file.source);
        self.constructors(own).find(|c| c.name == tag)
    }

    /// Whether an error's name comes next, and not a constructor.
    fn next_error(&mut self) -> Option<(i64, bool)> {
        if self.kind() != TypeIdent {
            return None;
        }
        let at = self.frame.at;
        let tag = self.frame.tokens[at].text(self.frame.file.source);
        let error = self.error_named(self.plain_error(tag))?;
        // A constructor can have the name of an error that no set has.
        if !self.named_errors().iter().any(|t| is_written(t.0, tag)) {
            let declared = self.constructor().is_some();
            self.frame.at = at;
            return (!declared).then_some(error);
        }
        Some(error)
    }

    /// Whether these tokens start with an error of the file whose fields are kept.
    fn error_has_fields(&self, file: &Index<'_>, tokens: &[faun_syntax::lex::Token]) -> bool {
        // All alternatives of an inferred row share the payload layout.
        if let Some(&row) = file.empties.get(&tokens[0].start)
            && let Some(tags) = self.declared_errors(file, row, 0)
            && self
                .constructors(ERRORS)
                .any(|c| !c.fields.is_empty() && self.one_of(c.name).is_some_and(|e| tags & e != 0))
        {
            return true;
        }
        let tag = tokens[0].text(file.source);
        let mut shared = file.prelude.constructors.iter();
        tokens[1].kind == CallParen && shared.any(|&(n, t, _)| n == tag && self.is_union(t))
    }

    /// The error of the type `ERRORS` that the source calls `tag`. If more than one has
    /// this name, those that the value can be decide, or else those that this function
    /// can return, and then the ones of this file.
    pub(super) fn shared_error(
        &self,
        tag: &str,
        errors: Option<Errors>,
    ) -> Option<&'a Constructor<'a>> {
        let mut all = self.constructors(ERRORS);
        let first = all.find(|c| is_written(c.name, tag))?;
        let Some(other) = all.find(|c| is_written(c.name, tag)) else {
            return Some(first);
        };
        let has_fields = self.kind() == CallParen;
        let all = [first, other].into_iter().chain(all);
        let mut all: Vec<_> = all.filter(|c| is_written(c.name, tag)).collect();
        all.retain(|c| c.fields.is_empty() != has_fields);
        let errors = errors.or_else(|| {
            let (file, d) = self.definition(self.instances[self.frame.id].def);
            self.declared_errors(file, d, d.arity())
        });
        let possible = |c: &&&Constructor<'_>| {
            errors.is_some_and(|errors| self.one_of(c.name).is_some_and(|e| errors & e != 0))
        };
        let mut found = all.iter().filter(possible);
        if let (Some(&c), None) = (found.next(), found.next()) {
            return Some(c);
        }
        let file = self.frame.file.prelude.constructors.iter().rev();
        let mut own = file.filter(|c| c.0 == tag && c.1 == ERRORS);
        own.find_map(|own| all.iter().find(|c| c.name == own.2).copied())
            .or_else(|| all.first().copied())
    }

    /// What `Error` holds. An error with a name has type `FAILED`, and no value
    /// stores its fields.
    fn written_error(&mut self, next: u16) -> Option<Value> {
        let error = self.next_error().filter(|_| {
            !self.error_has_fields(self.frame.file, &self.frame.tokens[self.frame.at..])
        });
        let Some((code, read)) = error else {
            return self.expr(next);
        };
        let tag = self.take(TypeIdent)?;
        if self.kind() == CallParen
            && let Some(c) = self.shared_error(tag, None)
        {
            // Another file's signature has this error.
            return self.construct(c, next);
        }
        let mut arity = 0;
        if self.eat(CallParen).is_some() {
            while self.kind() != RParen {
                self.separator(arity)?;
                self.expr(next)?;
                arity += 1;
            }
            self.end_args()?;
        }
        let mut named = self.named_errors().iter().chain(self.loose_errors());
        let declared =
            library_tag(tag).is_some() || named.any(|t| t.1 == arity && is_written(t.0, tag));
        declared.then_some(())?;
        // A comparison can use this error.
        let user = self.frame.file.origin.is_none();
        self.unnamed((user && read, false))?;
        Some(self.numbered_error(code))
    }

    /// An error whose result has no known type yet.
    pub(super) fn missing(&mut self) -> Value {
        (self.ssa.bind(Inst::Num(-1), FAILED), FAILED)
    }
}

impl Front<'_, '_> {
    /// Store a second value in the same way as the first one of an expression.
    #[inline]
    pub(super) fn agree(&mut self, first: Value, value: Value) -> Option<Value> {
        if scalar(first.1) && scalar(value.1) {
            return Some(value);
        }
        self.agree_with(first, value)
    }

    fn agree_with(&mut self, (_, first): Value, value: Value) -> Option<Value> {
        let value = self.materialize(value);
        let first = self.types.root(first);
        if first == FAILED {
            // Nothing says yet where the first one keeps a value.
            if self.carries(value) {
                return self.types.fail("incompatible result");
            }
            return Some(value);
        }
        if value.1 == FAILED && variable(first) {
            // A recursive call whose type isn't known yet.
            return Some((value.0, first));
        }
        self.like(value, first)
    }

    /// Store a result in the way that the callers of a function read it.
    #[inline]
    pub(super) fn returned(&mut self, id: usize, value: Value) -> Option<Value> {
        if value.1 == crate::check::F64 {
            return self.decimal(value, self.instances[id].result);
        }
        if scalar(value.1) {
            return Some(value);
        }
        self.returned_as(id, value)
    }

    fn returned_as(&mut self, id: usize, value: Value) -> Option<Value> {
        if self.types.is_never(value.1) {
            return Some(value);
        }
        let instance = &self.instances[id];
        let expected = self.types.root(instance.result);
        if value.1 == crate::check::RANGE && expected == crate::check::NATS {
            return Some(self.materialize(value));
        }
        let value = self.with_fields_kept(value, expected)?;
        let value = self.like(value, expected)?;
        if self
            .tuple_calls
            .get(&id)
            .is_some_and(|a| a.output.is_some())
        {
            let value = self.typed_as(value, expected)?;
            self.types.unify(value.1, expected)?;
            let members = self.members_of(value)?;
            return self.regroup(expected, &members);
        }
        if self.boxes.contains(&self.instances[id].def) || self.ssa.ssa().constant {
            return self.boxed(value);
        }
        Some(value)
    }

    /// A result whose errors have no fields, for a function whose errors have.
    fn with_fields_kept(&mut self, value: Value, expected: Ty) -> Option<Value> {
        if !self.valued || !self.is_result(value.1) || self.attempts.sure.contains(&value) {
            return Some(value);
        }
        let Some(union) = self.wanted_union(expected) else {
            return Some(value);
        };
        self.beside(value, union)
    }

    /// A result whose errors have no fields, with a place for an error of `union`.
    fn beside(&mut self, value: Value, union: Ty) -> Option<Value> {
        if value.1 != FAILED && self.outcomes_of(value.0) == Some(0) {
            return self.half(value, true);
        }
        let fail = |f: &mut Self| {
            let error = f.widened(value.0, union)?;
            let error = f.failed(error, FAILED)?;
            f.half(error, false)
        };
        if value.1 == FAILED {
            return fail(self);
        }
        let test = self.succeeds(value.0, true);
        let yes = self.ssa.start();
        let passed = self.half(value, true)?;
        let no = self.ssa.start();
        let failed = fail(self)?;
        self.join(test, (yes, passed), (no, failed))
    }

    fn ok_or(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        let payload = self.payload(t)?;
        if self.initializing() {
            let test = self.succeeds(v, true);
            let yes = self.ssa.start();
            let known = self.known.len();
            let value = self.success((v, t))?;
            self.known.truncate(known);
            let no = self.ssa.start();
            let alt = self.conditional(|f| Some((f.typed(payload, next)?, payload)))?;
            self.end_args()?;
            self.known.truncate(known);
            return self.join(test, (yes, value), (no, alt));
        }
        let alt = self.typed(payload, next)?;
        self.end_args()?;
        let test = self.succeeds(v, true);
        if self.unwrapped(t) {
            return Some((self.ssa.select(test, v, alt, payload), payload));
        }
        let yes = self.ssa.start();
        let known = self.known.len();
        let value = self.success((v, t))?;
        self.known.truncate(known);
        let no = self.ssa.start();
        self.join(test, (yes, value), (no, (alt, payload)))
    }

    pub(super) fn result_method(&mut self, value: Value, next: u16) -> Option<Value> {
        use crate::standard::{Op, ty::RESULT};
        match self.peek_method(RESULT) {
            None => {
                self.eat(Dot)?;
                let name = self.take(Ident)?;
                let entry = crate::standard::lookup(RESULT, name)?;
                self.eat(CallParen)?;
                if name == "map_error" {
                    return self.change_error(value, |f, error| f.apply(&[error], next));
                }
                let def = self.library_def(entry)?;
                self.call(def, Some(value), next)
            }
            Some(Op::SetError) => {
                self.method(RESULT)?;
                self.change_error(value, |f, _| f.written_error(next))
            }
            Some(_) => self.result_operation(value, next),
        }
    }

    /// Put another error in a result that has one.
    fn change_error(
        &mut self,
        value: Value,
        error: impl FnOnce(&mut Self, Value) -> Option<Value>,
    ) -> Option<Value> {
        let (value, old) = self.halves(value)?;
        let value = self.boxed(value)?;
        let test = self.succeeds(value.0, true);
        let yes = self.ssa.start();
        let passed = self.half(value, true)?;
        let no = self.ssa.start();
        let known = self.known.len();
        let old = match old {
            Some(old) => self.held(old)?,
            None => self.failure(value.0),
        };
        let error = error(self, old)?;
        self.known.truncate(known);
        self.end_args()?;
        if error.1 == FAILED {
            let errors = self.errors_of(error.0);
            let result = self.join(test, (yes, value), (no, error))?;
            let code = self.code(result)?;
            self.set_errors(code, errors);
            return Some(result);
        }
        self.valued = true;
        let error = self.boxed(error)?;
        let error = self.failed(error, FAILED)?;
        let error = self.half(error, false)?;
        self.join(test, (yes, passed), (no, error))
    }

    fn result_operation(&mut self, value: Value, next: u16) -> Option<Value> {
        use crate::standard::Op;
        let op = self.method(ty::RESULT)?;
        let (value, error) = self.halves(value)?;
        let (v, t) = self.boxed(value)?;
        let t = self.decide(t)?;
        if op == Op::OkOr {
            return self.ok_or((v, t), next);
        }
        let test = self.succeeds(v, op != Op::IsError);
        if matches!(op, Op::IsOk | Op::IsError) {
            self.end_args()?;
            return Some((test, BOOL));
        }
        matches!(op, Op::MapOk | Op::TryMap).then_some(())?;
        let yes = self.ssa.start();
        let result = self.map_result((v, t), error, (op, test, yes), next)?;
        self.end_args()?;
        Some(result)
    }

    /// `map` or `try_map` on a result, in the block for its value.
    fn map_result(
        &mut self,
        (v, t): Value,
        error: Option<Value>,
        (op, test, yes): (crate::standard::Op, Val, BlockId),
        next: u16,
    ) -> Option<Value> {
        let map = op == crate::standard::Op::MapOk;
        let known = self.known.len();
        let value = self.success((v, t))?;
        let mut mapped = self.apply(&[value], next)?;
        self.known.truncate(known);
        if !map && error.is_some() {
            mapped = self.halved(mapped)?;
        } else {
            mapped = self.boxed(mapped)?;
        }
        if map {
            mapped = self.succeed(mapped, FAILED)?;
        }
        let no = self.ssa.start();
        let failed = match error {
            Some(error) if !map => {
                let none = self.failure(v);
                let none = self.boxed(none)?;
                self.pair(none, error)?
            }
            None if !map && self.carries(mapped) => {
                let failed = self.failure(v);
                if self.outcomes_of(v) == Some(0) {
                    let none = self.boxed(failed)?;
                    self.half(none, true)?
                } else {
                    let union = self.wanted_union(mapped.1)?;
                    self.beside(failed, union)?
                }
            }
            _ => self.failure(v),
        };
        let result = self.join(test, (yes, mapped), (no, failed))?;
        match error {
            Some(error) if map => self.pair(result, error),
            _ => Some(result),
        }
    }

    /// Whether the value in a result has no place of its own.
    fn unwrapped(&mut self, t: Ty) -> bool {
        let t = self.types.layout(t);
        payload(t).is_some_and(|t| self.width(t) != Some(1))
    }
}
