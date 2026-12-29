//! A tuple that a list, a field or a type variable contains is one value, like
//! a constructor with a field for each member. The built-in file declares it.
use super::{Front, Output, Value, cases::Failed};
use crate::{
    check::{
        END_LIST, FAILED, INTS, LAST, NAT, NATS, NUM, PAIR, RECORD, RESULT, TRY_PAIR, TUPLE, Ty,
        Types, integer, members, numerals, payload, result, scalar, tuple,
    },
    ssa::{Inst, Val},
};
use faun_syntax::lex::Kind::{Bar, CallParen, Dot, Ident, RParen, TypeIdent, Wild};

/// Whether each member of a value has a word of its own.
pub(super) const fn spread(t: Ty) -> bool {
    matches!(t, PAIR | TUPLE | TRY_PAIR)
}

impl Front<'_, '_> {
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
        if self.data.is_some() && !fields.is_empty() {
            return self.types.fail("a counted tree can't be in a tuple");
        }
        let c = self.constructors(tuple(fields.len())?).next()?;
        self.construct_from(c, fields)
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
        let types = self.field_types(c, t)?;
        let read = |(i, t): (usize, Option<Ty>)| {
            let t = t?;
            Some((self.field_of(v, i + 1, t), t))
        };
        types.into_iter().enumerate().map(read).collect()
    }

    /// How many members a boxed tuple has.
    pub(super) fn width(&mut self, t: Ty) -> Option<usize> {
        members(self.types.template(t))
    }

    /// Store a value in the same way as another of type `expected`.
    pub(super) fn like(&mut self, value: Value, expected: Ty) -> Option<Value> {
        let expected = self.types.root(expected);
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
        (t != FAILED && self.is_result(t)).then_some(())?;
        self.types.arguments(t, RESULT)?.first().copied()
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

    /// `Ok(value)`, or `Error(tag)` after its name.
    pub(super) fn result_constructor(&mut self, ok: bool, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        let expected = if self.frame.inline > 0 {
            FAILED
        } else {
            self.types.root(self.instances[self.frame.id].result)
        };
        if !ok {
            self.dropped_error(next)?;
            self.end_args()?;
            return Some(self.missing());
        }
        let value = self.expr(next)?;
        self.end_args()?;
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
    pub(super) fn succeed(&mut self, (v, t): Value, expected: Ty) -> Option<Value> {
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
        if let Some(t) = result(t) {
            return Some((v, t));
        }
        let (v, t) = self.construct_tuple(&[(v, t)])?;
        Some((v, result(self.types.layout(t))?))
    }

    /// The value in a result before `?`.
    pub(super) fn attempt(&mut self, (v, t): Value) -> Option<Value> {
        let code = if t == TRY_PAIR {
            self.members[v.index()].value.0
        } else {
            self.payload(t)?;
            v
        };
        let test = self.succeeds(code, true);
        let mut attempts = std::mem::take(&mut self.attempts);
        self.check(test, &mut attempts);
        self.attempts = attempts;
        self.success((v, t))
    }

    /// The result of a function or lambda, whose body can leave at each `?`.
    /// `outer` has the checks of the function around it.
    pub(super) fn attempted(&mut self, value: Value, outer: Failed) -> Option<Value> {
        let failed = std::mem::replace(&mut self.attempts, outer);
        if failed.is_empty() {
            return Some(value);
        }
        let yes = self.ssa.block();
        let no = self.otherwise(&failed)?;
        let missing = self.missing();
        self.join(Val::NONE, (yes, value), (no, missing))
    }

    /// The name in `map2(Error(error), _, _) -> Error(error)`. Only the library
    /// can use one, because the program's names have to be checked.
    fn any_error(&mut self) -> Option<()> {
        self.frame.file.origin?;
        self.eat(Ident)
    }

    /// An error's name. No value stores it, so a pattern can only name one that
    /// comes without others.
    pub(super) fn error_tag(&mut self) -> Option<()> {
        if self.any_error().is_some() {
            return Some(());
        }
        let tag = self.take(TypeIdent)?;
        let files = self.files[..self.sources].iter();
        let mut tags = files.flat_map(|f| &f.error_tags).filter(|t| t.0 == tag);
        let alone = self.frame.file.origin.is_some()
            || if tags.clone().next().is_some() {
                tags.all(|t| t.2)
            } else {
                crate::standard::TAGS.contains(&(tag, true))
            };
        if !alone {
            let message = format!("can't tell {tag} from other errors");
            return self.types.fail(message);
        }
        Some(())
    }

    /// An error with its fields, which no value stores either.
    fn dropped_error(&mut self, next: u16) -> Option<()> {
        if self.any_error().is_some() {
            return Some(());
        }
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
        let mut files = self.files[..self.sources].iter();
        let mut library = crate::standard::TAGS.iter();
        let declared = self.frame.file.origin.is_some()
            || files.any(|f| f.error_tags.iter().any(|t| (t.0, t.1) == (tag, arity)))
            || library.any(|t| t.0 == tag);
        declared.then_some(())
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
            return self.failed_pair(a.1, b.1);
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

    fn failed_pair(&mut self, a: Ty, b: Ty) -> Option<Value> {
        let bad = self.ssa.bind(Inst::Num(-1), a);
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
            return self.failed_pair(a, b);
        }
        let value = self.like(value, expected)?;
        if self.boxes.contains(&self.instances[id].def) || self.ssa.ssa().constant {
            return self.boxed(value);
        }
        Some(value)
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
                let entry = crate::standard::lookup(RESULT, self.take(Ident)?)?;
                self.eat(CallParen)?;
                let def = self.library_def(entry)?;
                self.call(def, Some(value), next)
            }
            Some(Op::SetError) => {
                // No value stores the name of its error.
                self.method(RESULT)?;
                self.dropped_error(next)?;
                self.end_args()?;
                Some(value)
            }
            Some(_) => self.result_operation(value, next),
        }
    }

    fn result_operation(&mut self, value: Value, next: u16) -> Option<Value> {
        use crate::standard::Op;
        let op = self.method(crate::standard::ty::RESULT)?;
        let (v, t) = self.boxed(value)?;
        let t = self.decide(t)?;
        if op == Op::OkOr {
            return self.ok_or((v, t), next);
        }
        let test = self.succeeds(v, op != Op::IsError);
        if matches!(op, Op::IsOk | Op::IsError) {
            self.end_args()?;
            return Some((test, crate::check::BOOL));
        }
        let yes = self.ssa.start();
        let known = self.known.len();
        let result = match op {
            Op::MapOk | Op::TryMap => {
                let value = self.success((v, t))?;
                let result = self.apply(&[value], next)?;
                self.known.truncate(known);
                let result = self.boxed(result)?;
                let result = if op == Op::MapOk {
                    self.succeed(result, FAILED)?
                } else {
                    result
                };
                let no = self.ssa.start();
                let missing = self.missing();
                self.join(test, (yes, result), (no, missing))?
            }
            Op::OrElse => {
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

    /// Whether the value in a result has no place of its own.
    fn unwrapped(&mut self, t: Ty) -> bool {
        let t = self.types.layout(t);
        payload(t).is_some_and(|t| self.width(t) != Some(1))
    }
}
