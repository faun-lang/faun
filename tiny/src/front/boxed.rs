//! A tuple that a list, a field or a type variable contains is one value, like
//! a constructor with a field for each member. The built-in file declares it.
use super::{
    DefId, Errors, Front, KnownErrors, Output, Value,
    cases::{Exits, Failed, Pat},
};
use crate::{
    check::{
        BOOL, END_LIST, FAILED, INTS, LAST, NAT, NATS, NUM, PAIR, RECORD, RESULT, TRY_PAIR, TUPLE,
        Ty, Types, integer, members, numerals, payload, result, scalar, tuple,
    },
    index::{Def, Index, Signature, Type},
    ssa::{Bin, BlockId, Inst, Val, narrow, wide},
    standard::{TAGS, ty},
};
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, Ident, KwIs, KwThen, RParen, TypeIdent, Wild,
};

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

/// The type that a result needs, and those of its halves if its error is a value.
type Wanted = (Ty, Option<(Ty, Ty)>);

/// What leaves a function or a lambda early.
#[derive(Default)]
pub(super) struct Attempts {
    /// Blocks that end with the number of an error.
    codes: Vec<BlockId>,
    /// Blocks that end with an error that is a value.
    exits: Option<Box<Exits>>,
    /// Values made by `Ok` before anything said if their errors have values.
    pub(super) sure: Vec<Value>,
    /// What the nearest caller with a known result returns.
    pub(super) expected: Ty,
    /// Whether we are inside a right operand that can be skipped.
    pub(super) skipped: bool,
}

/// Whether each member of a value has a word of its own.
pub(super) const fn spread(t: Ty) -> bool {
    matches!(t, PAIR | TUPLE | TRY_PAIR)
}

impl<'a> Front<'a, '_> {
    /// Make one value from the members of a tuple.
    pub(super) fn boxed(&mut self, value: Value) -> Option<Value> {
        let (v, t) = self.materialize(value);
        if t == TRY_PAIR {
            let (a, b) = self.parts(v);
            let test = self.succeeds(a.0, true);
            let yes = self.ssa.start();
            let (v, t) = self.construct_tuple(&[a, b])?;
            let t = result(self.types.fix(t)?)?;
            let no = self.ssa.start();
            let bad = self.ssa.bind(Inst::Num(-1), t);
            return Some((self.ssa.join(test, (yes, [v]), (no, [bad]), [t]), t));
        }
        if t == FAILED {
            let value = self.types.fresh();
            let t = self.types.open_record(RESULT, vec![(value, value)]);
            return Some((v, t));
        }
        if !spread(t) {
            return Some((v, t));
        }
        let fields = self.members_of((v, t))?;
        self.construct_tuple(&fields)
    }

    /// An item in a list. A result goes in a tuple with one member, which no
    /// program can write.
    pub(super) fn stored(&mut self, value: Value) -> Option<Value> {
        let value = self.boxed(value)?;
        if self.is_result(value.1) {
            return self.construct_tuple(&[value]);
        }
        Some(value)
    }

    /// The value of an item that `stored` made.
    pub(super) fn loaded(&mut self, value: Value) -> Option<Value> {
        if self.width(value.1) == Some(1) {
            return self.members_of(value)?.pop();
        }
        Some(value)
    }

    pub(super) fn construct_tuple(&mut self, fields: &[Value]) -> Option<Value> {
        let c = self.constructors(tuple(fields.len())?).next()?;
        let made = self.construct_from(c, fields)?;
        if let &[(v, t)] = fields
            && self.is_result(t)
        {
            self.set_inner(made.0, self.errors_of(v));
        }
        Some(made)
    }

    pub(super) fn unboxed(&mut self, value: Value) -> Option<Value> {
        let fields = self.members_of(value)?;
        self.tuple(&fields)
    }

    /// Read every member of a tuple.
    pub(super) fn members_of(&mut self, (v, t): Value) -> Option<Vec<Value>> {
        if spread(t) {
            let mut fields = Vec::new();
            for (i, k) in self.components(v).enumerate() {
                let (field, last) = self.member(i, k);
                fields.push(field);
                if last {
                    break;
                }
            }
            return Some(fields);
        }
        let n = self.width(t)?;
        let c = self.constructors(tuple(n)?).next()?;
        let mut args = self.parameters_of(c.ty, t)?;
        let read = |(i, &field)| {
            let t = self.schema(c.ty, field, None, &mut args)?;
            let field = self.field_of(v, i + 1, t);
            self.member_errors(v, (field, t));
            Some((field, t))
        };
        c.fields.iter().enumerate().map(read).collect()
    }

    /// How many members a boxed tuple has.
    pub(super) fn width(&mut self, t: Ty) -> Option<usize> {
        members(self.types.template(t))
    }

    /// Store a value in the same way as another of type `expected`.
    pub(super) fn like(&mut self, value: Value, expected: Ty) -> Option<Value> {
        let expected = self.types.root(expected);
        if self.valued
            && self.attempts.sure.contains(&value)
            && (expected == PAIR || self.width(expected) == Some(2))
        {
            let value = self.boxed(value)?;
            let value = self.half(value, true)?;
            return self.like(value, expected);
        }
        if value.1 == FAILED {
            if !self.is_result(expected) || matches!(expected, FAILED | TRY_PAIR) {
                return Some(value);
            }
            return Some((value.0, expected));
        }
        if spread(value.1) {
            let unknown = expected > LAST && !Types::is_open(expected);
            if spread(expected) || unknown {
                return Some(value);
            }
            return self.boxed(value);
        }
        if expected == TRY_PAIR {
            return self.unboxed_result(value);
        }
        if matches!(expected, PAIR | TUPLE) && self.width(value.1).is_some() {
            return self.unboxed(value);
        }
        Some(value)
    }

    fn unboxed_result(&mut self, (v, t): Value) -> Option<Value> {
        let t = self.types.fix(t)?;
        let inner = payload(self.types.layout(t))?;
        let test = self.succeeds(v, true);
        let known = self.known.len();
        let yes = self.ssa.start();
        let &[left, right] = &self.members_of((v, inner))?[..] else {
            return None;
        };
        self.known.truncate(known);
        let no = self.ssa.start();
        let bad = self.ssa.bind(Inst::Num(-1), left.1);
        let unused = self.ssa.bind(Inst::Num(0), right.1);
        let (yes, no) = ((yes, [left.0, right.0]), (no, [bad, unused]));
        let first = self.ssa.join(test, yes, no, [left.1, right.1]);
        let pair = self.pair((first, left.1), (first + 1, right.1))?;
        Some((pair.0, TRY_PAIR))
    }

    pub(super) fn is_result(&mut self, t: Ty) -> bool {
        matches!(t, TRY_PAIR | FAILED) || self.types.template(t) == RESULT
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
            && self.types.root(inner) > LAST
            && self.types.lists(inner)
        {
            if self.instances[id].state & super::STARTED == 0 {
                self.force(id)?;
            }
            id += 1;
        }
        self.types.fix(t)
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
    pub(super) fn carries(&mut self, (v, t): Value) -> bool {
        self.valued
            && if t == PAIR {
                let (a, b) = self.parts(v);
                self.is_result(a.1) && self.is_result(b.1)
            } else {
                self.carried(t).is_some()
            }
    }

    /// The types of both halves, in one place.
    pub(super) fn carried(&mut self, t: Ty) -> Option<(Ty, Ty)> {
        if spread(t) || self.width(t) != Some(2) {
            return None;
        }
        let root = self.types.root(t);
        let (a, b) = (self.types.given(root, 0)?, self.types.given(root, 1)?);
        (self.is_result(a) && self.is_result(b)).then_some((a, b))
    }

    /// The word that says whether a result is `Ok`.
    pub(super) fn code(&mut self, (v, t): Value) -> Option<Val> {
        if t == TRY_PAIR {
            return Some(self.members[v.index()].value.0);
        }
        if t != FAILED {
            self.payload(t)?;
        }
        Some(v)
    }

    /// The error in a result that isn't `Ok`, for a result of any type.
    pub(super) fn failure(&mut self, code: Val) -> Value {
        let error = self.ssa.binary(Bin::To, code, code, FAILED);
        self.set_errors(error, self.errors_of(code));
        (error, FAILED)
    }

    /// The value in a result that is `Ok`.
    pub(super) fn success(&mut self, (v, t): Value) -> Option<Value> {
        if t == TRY_PAIR {
            return Some((v, PAIR));
        }
        let t = self.decide(t)?;
        let Some(inner) = payload(self.types.layout(t)) else {
            // Its use can still decide what it holds.
            let inner = self.payload(t)?;
            let layout = self.types.layout(inner);
            let pointer = self.types.is_generic(layout) || self.types.lists(inner);
            return pointer.then_some((v, inner));
        };
        if self.width(inner) == Some(1) {
            return self.members_of((v, inner))?.pop();
        }
        Some((v, inner))
    }

    /// The halves of what the current function returns.
    fn wanted(&mut self, expected: Ty) -> Option<(Ty, Ty)> {
        if !self.valued {
            return None;
        }
        if expected != PAIR {
            return self.carried(expected);
        }
        match self.aggregates.get(&self.frame.id)?.output? {
            Output::Pair(a, b) if self.is_result(a) && self.is_result(b) => Some((a, b)),
            _ => None,
        }
    }

    fn return_type(&mut self) -> Ty {
        if self.frame.inline.is_some() {
            FAILED
        } else {
            self.types.root(self.instances[self.frame.id].result)
        }
    }

    /// `Ok(value)` or `Error(error)`, after its name.
    pub(super) fn result_constructor(&mut self, ok: bool, next: u16) -> Option<Value> {
        let expected = self.return_type();
        let wanted = self.wanted(expected);
        self.result_as(ok, (expected, wanted), next)
    }

    /// `Ok(value)` or `Error(error)` alone as an argument whose type a signature gives.
    #[inline(never)]
    pub(super) fn result_argument(&mut self, def: DefId, i: usize, next: u16) -> Option<Value> {
        let f = &self.frame;
        let tag = f.tokens[f.at].text(f.file.source);
        if matches!(tag, ty::OK | ty::ERROR)
            && let Some(end) = super::pairs::closing(&f.tokens[f.at + 1..])
            && matches!(f.tokens[f.at + end + 2].kind, Comma | RParen)
            && let (file, d) = self.definition(def)
            && let Some(sig) = file.signature(d)
            && d.concrete()
            && let Some(types) = self.result_wanted(&sig, i)
        {
            self.frame.at += 1;
            return self.result_as(tag == ty::OK, types, next);
        }
        self.expr(next)
    }

    /// The type of a parameter that takes a result, and both halves if it has them.
    #[inline(never)]
    fn result_wanted(&mut self, sig: &Signature<'_>, i: usize) -> Option<Wanted> {
        if let Type::Pair(a, b) = sig.args[i] {
            let (a, b) = (a.into(), b.into());
            return self.is_result(a).then_some((PAIR, Some((a, b))));
        }
        let t = self.resolve(sig, sig.args[i], None, &mut vec![])?;
        Some((t, self.wanted(t)))
    }

    #[inline]
    fn result_as(&mut self, ok: bool, (expected, wanted): Wanted, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        if !ok {
            let error = self.written_error(next)?;
            self.end_args()?;
            if error.1 == FAILED {
                return self.with_fields_kept(error, expected);
            }
            self.valued = true;
            let error = self.boxed(error)?;
            let error = self.succeed(error, wanted.map_or(FAILED, |w| w.1))?;
            return self.half(error, false);
        }
        let value = self.expr(next)?;
        self.end_args()?;
        if let Some((a, b)) = wanted {
            let value = self.boxed(value)?;
            let value = self.succeed(value, a)?;
            let none = self.missing();
            self.set_errors(none.0, Some(0));
            return self.tuple(&[value, (none.0, b)]);
        }
        if self.frame.inline.is_none()
            && self.payload(expected).is_none()
            && self.error_has_value(self.frame.id)
        {
            self.valued = true;
            let value = self.boxed(value)?;
            let value = self.succeed(value, FAILED)?;
            return self.half(value, true);
        }
        let value = self.succeeded_with(value, expected)?;
        self.attempts.sure.push(value);
        Some(value)
    }

    /// Whether a function without a signature returns an error that holds a value,
    /// as in `Error("too long")`.
    #[cold]
    pub(super) fn error_has_value(&self, id: usize) -> bool {
        let (file, d) = self.definition(self.instances[id].def);
        if d.signature != 0 || file.origin.is_some() {
            return false;
        }
        let tokens = &file.tokens[d.start()..d.end()];
        let text = |i: usize| tokens[i].text(file.source);
        // Where an error starts, and whether it is a pattern.
        let errors = (3..tokens.len() - 1).filter(|&i| tokens[i - 1].kind == CallParen);
        let errors = errors.filter_map(|i| match tokens[i - 2].kind {
            Ident if text(i - 2) == "set_error" => Some((i, false)),
            TypeIdent if text(i - 2) == ty::ERROR => {
                let end = super::pairs::closing(&tokens[i - 1..])? + i;
                let then = tokens.get(end).is_some_and(|t| t.kind == KwThen);
                let inside = matches!(tokens[i - 3].kind, CallParen | Comma | KwIs | Bar);
                Some((i, then || inside))
            }
            _ => None,
        });
        // Whether the function takes a result whose error holds a value.
        let takes = self.args[self.instances[id].args()]
            .iter()
            .any(|a| matches!(a, super::Arg::Pair(..)));
        errors.clone().any(|(i, pattern)| {
            !pattern
                && match tokens[i].kind {
                    TypeIdent => {
                        self.error_named(text(i)).is_none()
                            || self.error_has_fields(file, &tokens[i..])
                    }
                    // `Error(e)` can return the error that a pattern named `e`.
                    Ident if tokens[i + 1].kind == RParen => {
                        let mut patterns = errors.clone().filter(|e| e.1);
                        (takes || !patterns.any(|(j, _)| text(i) == text(j)))
                            && !matches!(self.binding(text(i)), Some((super::Arg::Data(FAILED), _)))
                    }
                    _ => true,
                }
        })
    }

    fn succeeded_with(&mut self, value: Value, expected: Ty) -> Option<Value> {
        if expected == TRY_PAIR {
            let (v, t) = self.like(value, PAIR)?;
            return (t == PAIR).then_some((v, TRY_PAIR));
        }
        if value.1 == PAIR && expected > LAST && !Types::is_open(expected) {
            let head = self.members[value.0.index()].value.1;
            if matches!(self.types.root(head), RECORD..=END_LIST) {
                return Some((value.0, TRY_PAIR));
            }
        }
        let value = self.boxed(value)?;
        self.succeed(value, expected)
    }

    /// A result with this value. Another result can have type `expected`.
    pub(super) fn succeed(&mut self, value: Value, expected: Ty) -> Option<Value> {
        let value = self.succeed_as(value, expected)?;
        // The value can also be what `?` read from another result.
        let errors = &mut self.lists.entry(value.0).or_default().errors;
        if errors.get().is_none() {
            *errors = KnownErrors::new(0);
        }
        Some(value)
    }

    fn succeed_as(&mut self, (v, t): Value, expected: Ty) -> Option<Value> {
        let wanted = self.payload(expected);
        let t = self.settle((v, t), wanted.unwrap_or(NUM))?;
        let t = self.types.root(t);
        let list = t > LAST && self.types.lists(t);
        if list || t == crate::check::EMPTY || numerals(t) {
            // The signature can name the payload.
            let wanted = wanted.map(|t| self.types.root(t));
            if let Some(wanted @ (INTS..=END_LIST | crate::check::TEXTS)) = wanted {
                self.types.argument(t, wanted)?;
                return Some((v, expected));
            }
            let list = if list { t } else { self.types.empty_list() };
            if numerals(t) {
                let item = self.numeral_item(v);
                self.types.unify(item, NAT)?;
                self.types.unify(list, NATS)?;
            }
            return Some((v, self.types.apply(RESULT, vec![list])?));
        }
        if self.types.undecided(t) {
            let wanted = wanted.map(|t| self.types.root(t));
            let number = wanted.filter(|&t| integer(t)).unwrap_or(NAT);
            self.types.unify(t, number)?;
        }
        let t = self.types.fix(t)?;
        let open = t;
        let t = self.types.layout(t);
        if Types::is_open(open) && self.types.is_generic(t) {
            // A later use can decide the arguments of the type.
            return Some((v, self.types.apply(RESULT, vec![open])?));
        }
        let wanted = wanted.map(|t| self.types.root(t));
        let t = wanted.filter(|&w| t == NUM && integer(w)).unwrap_or(t);
        if let Some(t) = result(t) {
            return Some((v, t));
        }
        let (v, t) = self.construct_tuple(&[(v, t)])?;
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
        if let Some(error) = error {
            self.leave(error, attempts.exits.get_or_insert_default())?;
        } else if let Some(union) = self.wanted_union(expected) {
            let error = self.widened(code, union)?;
            let error = self.succeed(error, FAILED)?;
            self.leave(error, attempts.exits.get_or_insert_default())?;
        } else {
            if self.frame.inline.is_none() {
                let (file, d) = self.definition(self.instances[self.frame.id].def);
                let declared = self.declared_errors(file, d, d.arity());
                self.only_declared(declared, self.errors_of(code))?;
            }
            let code = self.failure(code).0;
            attempts.codes.push(self.ssa.exit([code]));
        }
        self.ssa.meet(&[passed], []);
        self.attempts = attempts;
        self.success(value)
    }

    /// The result of a function or lambda, whose body can leave at each `?`.
    /// `outer` has the attempts of the function around it.
    pub(super) fn attempted(&mut self, mut value: Value, outer: Attempts) -> Option<Value> {
        if self.attempts.exits.is_some() {
            value = self.like(value, PAIR)?;
        }
        let left = std::mem::replace(&mut self.attempts, outer);
        if left.sure.contains(&value) {
            self.attempts.sure.push(value);
        }
        let yes = self.ssa.block();
        let error = if !left.codes.is_empty() {
            (self.ssa.meet(&left.codes, [FAILED]), FAILED)
        } else if let Some(exits) = &left.exits {
            let error = self.met(exits)?;
            self.half(error, false)?
        } else {
            return Some(value);
        };
        self.join(Val::NONE, (yes, value), (self.ssa.block(), error))
    }

    /// The two halves of a result, if only the value or only the error is there.
    pub(super) fn half(&mut self, half: Value, ok: bool) -> Option<Value> {
        let none = self.missing();
        self.set_errors(none.0, Some(0));
        let none = self.boxed(none)?;
        self.tuple(&if ok { [half, none] } else { [none, half] })
    }

    pub(super) fn error_sets(&self) -> impl Iterator<Item = &'a Vec<(&'a str, usize)>> {
        self.files[..self.sources]
            .iter()
            .flat_map(|f| &f.error_sets)
    }

    /// The number that a result holds for an error without fields. -1 is an
    /// error without a name.
    fn error_code(&self, tag: &str) -> i64 {
        self.error_named(tag).map_or(-1, |e| e.0)
    }

    /// The number of an error, and whether reading the input can return it.
    fn error_named(&self, tag: &str) -> Option<(i64, bool)> {
        let (i, read) = library_tag(tag).or_else(|| {
            let i = self.error_sets().flatten().position(|t| t.0 == tag)?;
            Some((TAGS.len() + i, false))
        })?;
        Some((-2 - i64::from(narrow(i)), read))
    }

    /// The error that the library calls `tag`.
    pub(super) fn known_error(&mut self, tag: &str) -> Value {
        self.numbered_error(self.error_code(tag))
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
        let at = d.signature.checked_sub(1)? + narrow(i);
        let i = file.outcomes.binary_search_by_key(&at, |o| o.0).ok()?;
        let sets = file.error_sets.iter().map(|set| {
            let mut codes = set.iter().map(|t| self.error_code(t.0));
            codes.try_fold(0, |all, code| Some(all | one_error(code)?))
        });
        file.error_bits.get_or_init(|| sets.collect())[wide(file.outcomes[i].1)]
    }

    /// Whether a type holds the errors of sets such as `[Missing, Malformed(Nat)]`.
    pub(super) fn is_union(&self, t: Ty) -> bool {
        self.valued && self.home(t).is_some_and(|file| file.union == Some(t))
    }

    pub(super) fn one_of(&self, tag: &str) -> Option<Errors> {
        one_error(self.error_code(tag))
    }

    /// The errors that a value whose type is a union can be.
    fn union_errors(&self, (v, t): Value) -> Option<Errors> {
        if let Some(errors) = self.errors_of(v) {
            return Some(errors);
        }
        let mut tags = self.constructors(t);
        tags.try_fold(0, |all, c| Some(all | self.one_of(c.name)?))
    }

    /// How many errors a value can be, if it can be `tag`.
    pub(super) fn errors_with(&mut self, value: Value, tag: &str) -> Option<usize> {
        let errors = self.union_errors(value)?;
        if self.one_of(tag).is_none_or(|e| errors & e == 0) {
            return self.types.fail(format!("this result has no error {tag}"));
        }
        Some(wide(errors.count_ones()))
    }

    /// The error with the number `code`, which has no fields, as one of a set
    /// whose errors can have fields.
    fn widened(&mut self, code: Val, union: Ty) -> Option<Value> {
        let Some(mut errors) = self.errors_of(code).filter(|&e| e > 0) else {
            return self
                .types
                .fail("the errors of this result need a signature");
        };
        let all = errors;
        let mut value = None;
        while errors != 0 {
            let number = -1 - i64::from(errors.trailing_zeros());
            errors &= errors - 1;
            let named = |c: &&crate::index::Constructor<'_>| self.error_code(c.name) == number;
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

    /// The type of errors that the current function returns, if some have fields.
    fn wanted_union(&mut self, expected: Ty) -> Option<Ty> {
        let (_, error) = self.wanted(expected)?;
        let error = self.payload(error)?;
        let error = self.types.root(error);
        if crate::check::variable(error) {
            return self.frame.file.union;
        }
        self.is_union(error).then_some(error)
    }

    /// Take the errors in the value of an argument or a call from its signature.
    pub(super) fn declare_errors(
        &mut self,
        errors: Option<Errors>,
        values: &[Value],
    ) -> Option<()> {
        let Some(errors) = errors else {
            return Some(());
        };
        for &value in values {
            let code = if value.1 == TRY_PAIR {
                self.code(value)?
            } else {
                value.0
            };
            if self.is_result(value.1) || self.is_union(value.1) {
                self.set_errors(code, Some(errors));
            } else if values.len() == 1 {
                self.set_inner(code, Some(errors));
            }
        }
        Some(())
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
        if self.union_errors((v, t))? & !declared != 0 {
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
        let declared = self.declared_errors(file, d, d.arity());
        self.only_declared(declared, self.either_errors(value, value))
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
        if spread(v.1) {
            return Some(());
        }
        let inner = self.lists.get(&v.0).and_then(|f| f.inner.get());
        self.only_declared(declared, inner)
    }

    /// The errors of the results in a list or a tuple also belong to its parts.
    pub(super) fn share_errors(&mut self, from: Val, to: Val) {
        self.set_inner(to, self.lists.get(&from).and_then(|f| f.inner.get()));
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

    /// The errors of either result, if both are known.
    pub(super) fn either_errors(&self, a: Value, b: Value) -> Option<Errors> {
        if scalar(a.1) {
            return None;
        }
        let [a, b] = [a, b].map(|(v, t)| match t {
            TRY_PAIR => Some(self.members[v.index()].value.0),
            PAIR | TUPLE => None,
            _ => Some(v),
        });
        Some(self.errors_of(a?)? | self.errors_of(b?)?)
    }

    pub(super) fn set_errors(&mut self, v: Val, errors: Option<Errors>) {
        if let Some(errors) = errors {
            self.lists.entry(v).or_default().errors = KnownErrors::new(errors);
        }
    }

    /// The error that a pattern names in the result `v`.
    pub(super) fn error_tag(&mut self, v: Val, failed: &mut Failed) -> Option<Pat> {
        let tag = self.take(TypeIdent)?;
        let fields = |s: &Vec<(_, usize)>| s.iter().any(|t| t.0 == tag && t.1 > 0);
        if self.error_sets().any(fields) {
            return self
                .types
                .fail(format!("can't tell {tag} from other errors"));
        }
        let (code, read) = self.error_named(tag).unwrap_or((-1, false));
        self.unnamed((read, false))?;
        let number = self.ssa.int(code);
        let test = self.ssa.binary(Bin::Eq, v, number, BOOL);
        self.check(test, failed);
        let Some(errors) = self.errors_of(v) else {
            self.unsure = true;
            return Some(Pat::Some);
        };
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

    /// Whether an error's name comes next, and not a constructor.
    fn next_error(&mut self) -> Option<(i64, bool)> {
        if self.kind() != TypeIdent {
            return None;
        }
        let at = self.frame.at;
        let tag = self.frame.tokens[at].text(self.frame.file.source);
        let error = self.error_named(tag)?;
        // A constructor can have the name of an error of the library.
        let library = -1 - error.0 <= i64::try_from(TAGS.len()).ok()?;
        if library && !self.error_sets().flatten().any(|t| t.0 == tag) {
            let declared = self.constructor().is_some();
            self.frame.at = at;
            return (!declared).then_some(error);
        }
        Some(error)
    }

    /// Whether these tokens start with an error of the file whose fields are kept.
    fn error_has_fields(&self, file: &Index<'_>, tokens: &[faun_syntax::lex::Token]) -> bool {
        let tag = tokens[0].text(file.source);
        let kept = |c: &crate::index::Constructor<'_>| c.name == tag && file.union == Some(c.ty);
        tokens[1].kind == CallParen
            && (file.constructors.iter().any(kept)
                || file
                    .prelude
                    .constructors
                    .iter()
                    .any(|&(n, t, _)| n == tag && self.is_union(t)))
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
        let mut arity = 0;
        if self.eat(CallParen).is_some() {
            while self.kind() != RParen {
                self.separator(arity)?;
                self.expr(next)?;
                arity += 1;
            }
            self.end_args()?;
        }
        let declared =
            library_tag(tag).is_some() || self.error_sets().flatten().any(|&t| t == (tag, arity));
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

    fn agree_with(&mut self, (v, first): Value, value: Value) -> Option<Value> {
        let first = self.types.root(first);
        if first == FAILED {
            let value = if value.1 == TRY_PAIR {
                self.boxed(value)?
            } else {
                value
            };
            self.like((v, first), value.1)?;
            return Some(value);
        }
        if value.1 == FAILED && first == TRY_PAIR {
            let (a, b) = self.parts(v);
            return self.failed_pair(value.0, a.1, b.1);
        }
        if value.1 == FAILED && first > LAST && !Types::is_open(first) {
            // A recursive call whose type isn't known yet.
            return Some((value.0, first));
        }
        if spread(first) == spread(value.1) && value.1 != FAILED {
            return Some(value);
        }
        self.like(value, first)
    }

    fn failed_pair(&mut self, code: Val, a: Ty, b: Ty) -> Option<Value> {
        let bad = self.ssa.binary(Bin::To, code, code, a);
        let unused = self.ssa.bind(Inst::Num(0), b);
        Some((self.pair((bad, a), (unused, b))?.0, TRY_PAIR))
    }

    /// Store a result in the way that the callers of a function read it.
    #[inline]
    pub(super) fn returned(&mut self, id: usize, value: Value) -> Option<Value> {
        if scalar(value.1) {
            return Some(value);
        }
        self.returned_as(id, value)
    }

    fn returned_as(&mut self, id: usize, value: Value) -> Option<Value> {
        let instance = &self.instances[id];
        let expected = self.types.root(instance.result);
        if expected == TRY_PAIR && value.1 == FAILED {
            // The first field is always a pointer, so it can be missing.
            let Output::Pair(a, b) = self.aggregates.get(&id)?.output? else {
                return None;
            };
            return self.failed_pair(value.0, a, b);
        }
        let value = self.with_fields_kept(value, expected)?;
        let value = self.like(value, expected)?;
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
        let fail = |f: &mut Self| {
            let error = f.widened(value.0, union)?;
            let error = f.succeed(error, FAILED)?;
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
            Some(old) => self.success(old)?,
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
        let error = self.succeed(error, FAILED)?;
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
        let yes = self.ssa.start();
        let known = self.known.len();
        let result = match op {
            Op::MapOk | Op::TryMap => self.map_result((v, t), error, (op, test, yes), next)?,
            Op::OrElse if error.is_none() => {
                let no = self.ssa.start();
                self.expect([Bar, Wild, Bar])?;
                let alt = self.typed(t, next)?;
                self.known.truncate(known);
                (self.ssa.join(test, (yes, [v]), (no, [alt]), [t]), t)
            }
            _ => return None,
        };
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
            mapped = self.like(mapped, PAIR)?;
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
                self.tuple(&[none, error])?
            }
            _ => self.failure(v),
        };
        let result = self.join(test, (yes, mapped), (no, failed))?;
        match error {
            Some(error) if map => self.tuple(&[result, error]),
            _ => Some(result),
        }
    }

    /// Whether the value in a result has no place of its own.
    fn unwrapped(&mut self, t: Ty) -> bool {
        let t = self.types.layout(t);
        payload(t).is_some_and(|t| self.width(t) != Some(1))
    }
}
