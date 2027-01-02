use super::{
    Arg, BOOL, Def, DefId, EXPR_DEPTH, Front, INT, NUM, READY, Resolution, STARTED, Value,
    boxed::untyped,
    cases::{Checks, Failed},
    pairs::Few,
};
use crate::standard::{HOST_FIELDS, Op, lookup, ty};
use crate::{
    check::{
        BYTES, END_RECORD, ERRORS, F64, FAILED, HOST, LAST, NAT, RECORD, SMALL, STATUS, TEXT, Ty,
        Types, U8, U16, U32, U64, integer, variable,
    },
    ssa::{Bin, BlockId, Host, Inst, Val, wide},
};
use faun_syntax::lex::Kind::{
    self, Arrow, Bar, CallParen, Comma, Dot, EffectIdent, Ident, KwElse, KwIf, KwThen, LBrace,
    LBracket, LParen, Minus, Number, Question, RParen, TypeIdent, Wild,
};
use faun_syntax::{
    ExpressionParser, Infix,
    ast::{BinaryOp, Numeral, NumeralKind},
    lex::Token,
};
use num_bigint::{BigInt, Sign};

impl<'a> Front<'a, '_> {
    pub(super) const fn kind(&self) -> Kind {
        self.frame.tokens[self.frame.at].kind
    }

    #[inline]
    pub(super) fn eat(&mut self, k: Kind) -> Option<()> {
        (self.kind() == k).then_some(())?;
        self.frame.at += 1;
        Some(())
    }

    #[inline]
    pub(super) fn take(&mut self, k: Kind) -> Option<&'a str> {
        self.eat(k)?;
        let f = &self.frame;
        Some(f.tokens[f.at - 1].text(f.file.source))
    }

    /// The name of a function or a value.
    #[inline]
    pub(super) fn take_name(&mut self) -> Option<&'a str> {
        matches!(self.kind(), Ident | EffectIdent).then_some(())?;
        self.frame.at += 1;
        let f = &self.frame;
        Some(f.tokens[f.at - 1].text(f.file.source))
    }

    pub(super) fn expect<const N: usize>(&mut self, kinds: [Kind; N]) -> Option<()> {
        for kind in kinds {
            self.eat(kind)?;
        }
        Some(())
    }

    pub(super) fn separator(&mut self, position: usize) -> Option<()> {
        if position != 0 {
            self.eat(Comma)?;
        }
        Some(())
    }

    pub(super) fn clauses(&mut self, d: Def) -> Option<Value> {
        if self.frame.tokens[d.start()].kind == Bar {
            self.frame.at -= 1;
            self.params()?;
            self.eat(Bar)?;
            let body = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(body);
        }
        if self.frame.tokens[d.start()].kind == Dot {
            // A section such as `.append(x)` starts with its parameter.
            self.frame.at = d.start();
            let Arg::Data(t) = self.args[self.instances[self.frame.id].args().start] else {
                return None;
            };
            let value = self.methods((Val::new(0), t), EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(value);
        }
        if self.frame.tokens[d.start()].kind == LBrace {
            return self.built(d);
        }
        if self.frame.tokens[d.start()].kind == TypeIdent {
            return self.made(self.frame.tokens[d.start()].text(self.frame.file.source));
        }
        if self.frame.tokens[d.start()].kind == Kind::KwExpect {
            self.frame.at = d.start() + 1;
            return self.expr(EXPR_DEPTH);
        }
        if d.arity() == 0 {
            let value = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(value);
        }
        if d.cases() || d.matched() {
            return self.cases(d.end());
        }
        self.params()?;
        self.body(d.end(), EXPR_DEPTH)
    }

    pub(super) fn params(&mut self) -> Option<()> {
        let mut slot = Val::new(0);
        for (i, p) in self.instances[self.frame.id].args().enumerate() {
            let arg = self.args[p];
            let v = self.incoming(i, arg, &mut slot)?;
            self.local(i, arg, v)?;
        }
        Some(())
    }

    /// The value of the parameter at `slot`, which moves to the next one.
    /// One that arrives in several registers takes a slot for each.
    pub(super) fn incoming(&mut self, i: usize, arg: Arg, slot: &mut Val) -> Option<Val> {
        let mut v = *slot;
        let types = self
            .frame
            .split_tuples
            .then(|| self.tuple_argument(arg))
            .flatten();
        *slot = v + types
            .as_ref()
            .map_or_else(|| self.slots(arg), |types| types.len());
        let Arg::Data(t) = arg else {
            return Some(v);
        };
        if let Some(types) = types {
            v = self.assembled(v, &types)?;
        }
        let (file, d) = self.definition(self.instances[self.frame.id].def);
        if d.fails() {
            self.declare_errors(self.declared_errors(file, d, i), (v, t));
        }
        Some(v)
    }

    /// A tuple whose members are the values from `first` on.
    fn assembled(&mut self, first: Val, types: &[Ty]) -> Option<Val> {
        let parts = types.iter().enumerate().map(|(i, &t)| (first + i, t));
        Some(self.tuple(&parts.collect::<Few<_>>())?.0)
    }

    pub(super) fn local(&mut self, i: usize, arg: Arg, slot: Val) -> Option<()> {
        self.separator(i)?;
        if let Arg::Data(t) = arg {
            if matches!(self.kind(), LBrace | LParen | LBracket)
                || self.kind() == Ident && self.frame.tokens[self.frame.at + 1].kind == Kind::KwIs
            {
                return self.certainly((slot, t), false);
            }
            if let Some(name) = self.take(TypeIdent) {
                let ty = self.frame.file.scalar(name)?;
                self.types.unify(ty, t)?;
                self.eat(CallParen)?;
                self.certainly((slot, t), false)?;
                return self.end_args();
            }
        }
        let name = if self.eat(Wild).is_some() {
            ""
        } else {
            let name = self.take_name()?;
            self.available(name, self.locals.len())?;
            name
        };
        self.locals.push((name, arg, slot));
        Some(())
    }

    pub(super) fn available(&mut self, name: &str, end: usize) -> Option<()> {
        let scope = &self.locals[self.frame.base..end];
        let named = |p: &&(&str, Arg, Val)| p.0 == name && !matches!(p.1, Arg::Type(_));
        if scope.iter().any(|p| named(&p)) {
            return self.types.fail(format!("duplicate binding {name}"));
        }
        Some(())
    }

    pub(super) fn body(&mut self, end: usize, limit: u16) -> Option<Value> {
        self.end_args()?;
        let result = if self.eat(Arrow).is_some() {
            self.expr(EXPR_DEPTH)?
        } else {
            self.guards(limit, end)?
        };
        (self.frame.at == end).then_some(result)
    }

    pub(super) fn end_args(&mut self) -> Option<()> {
        if self.kind() == Comma && self.frame.tokens[self.frame.at - 1].kind != CallParen {
            self.frame.at += 1;
        }
        self.eat(RParen)
    }

    pub(super) fn peek_method(&self, owner: &str) -> Option<Op> {
        self.method_at(self.frame.at, owner)
    }

    pub(super) fn method_at(&self, at: usize, owner: &str) -> Option<Op> {
        let f = &self.frame;
        let name = f.tokens.get(at + 1)?;
        if f.tokens[at].kind != Dot || !matches!(name.kind, Ident | EffectIdent) {
            return None;
        }
        lookup(owner, name.text(f.file.source))?.op
    }

    /// Whether the token after the next one is `name`, as in `.prepend(x)`.
    fn names(&self, name: &str) -> bool {
        let f = &self.frame;
        let token = f.tokens.get(f.at + 1);
        token.is_some_and(|t| t.text(f.file.source) == name)
    }

    pub(super) fn reference(&mut self, owner: &str) -> Option<Op> {
        let op = self.peek_method(owner)?;
        self.frame.at += 2;
        Some(op)
    }

    pub(super) fn method(&mut self, owner: &str) -> Option<Op> {
        let op = self.reference(owner)?;
        self.eat(CallParen)?;
        Some(op)
    }

    pub(super) fn expect_method(&mut self, owner: &str, op: Op) -> Option<()> {
        (self.method(owner)? == op).then_some(())
    }

    /// The name of the next clause, up to its first pattern.
    pub(super) fn next_clause(&mut self) -> Option<()> {
        self.take_name()?;
        self.eat(CallParen)
    }

    fn exit_code(&mut self) -> Option<Value> {
        if let Some(digits) = self.take(Number) {
            return Some((self.ssa.int(digits.parse::<u8>().ok()?.into()), NUM));
        }
        Some((self.typed(U8, EXPR_DEPTH)?, U8))
    }

    #[inline]
    fn atom(&mut self, next: u16) -> Option<Value> {
        Some(match self.kind() {
            Number | Minus | Kind::Decimal | Kind::Char => return self.signed_literal(next),
            Kind::Bang => return self.complement(next),
            Ident => self.name(next)?,
            EffectIdent => {
                self.allow_effect()?;
                self.name(next)?
            }
            TypeIdent => {
                let start = self.frame.tokens[self.frame.at].start;
                let value = self.tag(next)?;
                self.empty_value(start, value)?
            }
            Kind::StrStart => (self.string(next, false)?, TEXT),
            LBrace if self.frame.tokens[self.frame.at + 1].kind == Kind::RBrace => {
                self.expect([LBrace, Kind::RBrace])?;
                self.tuple(&[])?
            }
            LBrace => self.record(next, None)?,
            LBracket => {
                let start = self.frame.tokens[self.frame.at].start;
                let value = self.literal_list(next)?;
                self.empty_value(start, value)?
            }
            LParen => return self.group(next),
            _ => return None,
        })
    }

    /// `!x`, which flips one bit or all of them.
    fn complement(&mut self, next: u16) -> Option<Value> {
        self.eat(Kind::Bang)?;
        let (v, t) = self.operand(next.checked_sub(1)?)?;
        let template = self.types.template(t);
        if let Some(def) = self.method_named(template, "not") {
            return self.invoke_values(def, &[(v, t)]);
        }
        let root = self.types.root(t);
        if root == NUM || self.types.undecided(root) {
            // A later use decides the width, and so the word with every bit.
            let t = self.types.numeral();
            let [zero, one] = [0, 1].map(|n| self.ssa.int(n));
            let all = self.ssa.binary(Bin::Sub, zero, one, t);
            return Some((self.ssa.binary(Bin::Sub, all, v, t), t));
        }
        let (mask, ty) = match root {
            BOOL => (1, BOOL),
            U8 => (255, U8),
            U16 => (0xffff, U16),
            U32 => (i64::from(u32::MAX), U32),
            U64 => (-1, U64),
            _ => return None,
        };
        let mask = self.ssa.bind(Inst::Num(mask), ty);
        Some((self.ssa.binary(Bin::Xor, v, mask, t), t))
    }

    /// `[]` or a value such as `Map.empty`, whose type inference can have found.
    #[inline]
    fn empty_value(&mut self, start: u32, value: Value) -> Option<Value> {
        let file = self.frame.file;
        if file.empties.is_empty() {
            return Some(value);
        }
        if let Some(&def) = file.empties.get(&start) {
            let sig = file.signature(def)?;
            let t = self.resolve(&sig, sig.result, None, &mut vec![])?;
            self.types.unify(value.1, t)?;
        }
        Some(value)
    }

    #[inline]
    fn signed_literal(&mut self, next: u16) -> Option<Value> {
        let negative = self.eat(Minus).is_some();
        // A method call binds more tightly than unary minus.
        if negative
            && (!matches!(self.kind(), Number | Kind::Decimal)
                || self.frame.tokens[self.frame.at + 1].kind == Dot)
        {
            let (v, t) = self.operand(next.checked_sub(1)?)?;
            if self.types.root(t) == F64 {
                let sign = self.ssa.bind(Inst::Num(i64::MIN), U64);
                return Some((self.ssa.binary(Bin::Xor, v, sign, F64), F64));
            }
            let template = self.types.template(t);
            if let Some(def) = self.method_named(template, "neg") {
                return self.invoke_values(def, &[(v, t)]);
            }
            self.types.unify(t, INT)?;
            let zero = self.ssa.int(0);
            return Some((self.ssa.binary(Bin::Sub, zero, v, INT), INT));
        }
        let token = self.frame.tokens[self.frame.at];
        self.frame.at += 1;
        let file = self.frame.file;
        let (v, t) = self.literal(token, file.source, negative)?;
        let Some(&number) = file.numbers.get(&token.start) else {
            return Some((v, t));
        };
        let known = self.number_type(number)?;
        self.types.unify(t, known)?;
        Some((v, known))
    }

    fn group(&mut self, next: u16) -> Option<Value> {
        let held = self.held;
        self.held = self.kept_type(self.frame.at);
        let value = self.grouping(next)?;
        self.held = held;
        Some(value)
    }

    fn grouping(&mut self, next: u16) -> Option<Value> {
        self.frame.at += 1;
        let base = self.locals.len();
        let start = self.frame.at;
        self.bindings(next)?;
        let block = self.frame.at != start;
        let mut v = self.lines(next)?;
        if !block && self.eat(Comma).is_some() {
            let b = self.expr(next)?;
            if self.eat(Comma).is_some() && self.kind() != RParen {
                let mut fields = vec![v, b, self.expr(next)?];
                while self.eat(Comma).is_some() && self.kind() != RParen {
                    fields.push(self.expr(next)?);
                }
                v = self.written_tuple(&fields)?;
            } else {
                v = self.written_tuple(&[v, b])?;
            }
        }
        self.locals.truncate(base);
        self.eat(RParen)?;
        Some(v)
    }

    pub(super) fn expr(&mut self, limit: u16) -> Option<Value> {
        self.expression(limit, true)
    }

    fn expression(&mut self, limit: u16, conditional: bool) -> Option<Value> {
        let base = self.locals.len();
        let mut reader = Reader::new(self, limit)?;
        let value = faun_syntax::expression(&mut reader, conditional).ok()?;
        let failed = reader.failed;
        self.checked(value, failed, base)
    }

    /// The last expression of a block, or a condition before `else return`.
    pub(super) fn line(&mut self, limit: u16, failed: &mut Failed) -> Option<Value> {
        let mut reader = Reader::new(self, limit)?;
        let value = faun_syntax::expression(&mut reader, true).ok()?;
        if let Some(checks) = reader.failed {
            failed.append(*checks);
        }
        Some(value)
    }

    /// Go on only if a condition holds, with the names it binds.
    pub(super) fn condition(&mut self, limit: u16, failed: &mut Failed) -> Option<()> {
        let outer = std::mem::replace(&mut self.frame.outer, self.locals.len());
        let mut reader = Reader::new(self, limit)?;
        let (test, ty) = faun_syntax::expression(&mut reader, false).ok()?;
        if let Some(checks) = reader.failed {
            failed.append(*checks);
        }
        self.frame.outer = outer;
        if test != Val::NONE {
            self.types.unify(ty, BOOL)?;
            self.check(test, failed);
        }
        Some(())
    }

    fn operand(&mut self, next: u16) -> Option<Value> {
        let v = self.atom(next)?;
        if matches!(self.kind(), Dot | Question) {
            self.methods(v, next)
        } else {
            Some(v)
        }
    }

    /// Decide that a value of unknown type is a list if a method says so.
    fn receiver(&mut self, t: Ty) -> Option<()> {
        let root = self.types.root(t);
        if !variable(root) || self.types.undecided(root) {
            return Some(());
        }
        let op = self.peek_method(ty::LIST);
        if op != Some(Op::Append) && !(op.is_none() && self.names("prepend")) {
            return Some(());
        }
        let list = self.types.empty_list();
        self.types.unify(root, list)
    }

    /// The fields and method calls after a value.
    pub(super) fn methods(&mut self, mut v: Value, next: u16) -> Option<Value> {
        while matches!(self.kind(), Dot | Question) {
            self.resolve_argument(v)?;
            if self.eat(Question).is_some() {
                v = self.attempt(v)?;
                continue;
            }
            self.receiver(v.1)?;
            if let Some(value) = self.derived_method(v, next)? {
                v = value;
                continue;
            }
            v = match self.types.root(v.1) {
                t if t > LAST && self.types.template(t) == crate::check::RESULT => {
                    self.result_method((v.0, t), next)?
                }
                t if self.carries((v.0, t)) => self.result_method((v.0, t), next)?,
                t @ (RECORD..=END_RECORD) => self.project(v.0, t, next)?,
                HOST => self.host_member(next)?,
                TEXT => self.text_method(v.0, next)?,
                t if self.is_result(t) => self.result_method((v.0, t), next)?,
                STATUS => {
                    self.expect_method(ty::RESULT, Op::IsOk)?;
                    self.end_args()?;
                    (v.0, BOOL)
                }
                t if self.types.item(t).is_some() => self.list_method(v, next)?,
                t if Types::is_open(t) => self.project(v.0, t, next)?,
                F64 if self.peek_method(ty::F64) == Some(Op::Fixed) => {
                    let after = self.frame.tokens.get(self.frame.at + 5);
                    if after.is_some_and(|t| t.kind == Kind::InterpolationEnd) {
                        // Printing the text doesn't need to allocate it.
                        break;
                    }
                    (self.fixed(v.0, Host::FixedText)?, TEXT)
                }
                _ => self.numeric_method(v, next)?,
            };
        }
        Some(v)
    }

    /// Join two arms. The code after them can't use the fields that this reads in one.
    pub(super) fn join(
        &mut self,
        test: Val,
        yes: (BlockId, Value),
        no: (BlockId, Value),
    ) -> Option<Value> {
        let known = self.known.len();
        let result = self.joined(test, yes, no)?;
        self.known.truncate(known);
        Some(result)
    }

    fn joined(
        &mut self,
        test: Val,
        (yes, a): (BlockId, Value),
        (no, b): (BlockId, Value),
    ) -> Option<Value> {
        let a = if a.1 == F64 && !self.ssa.singles.is_empty() {
            self.in_arm(no, |front| front.decimal(a, b.1))?
        } else {
            a
        };
        let b = self.decimal(b, a.1)?;
        let a = if self.carries(b) && !self.carries(a) {
            self.in_arm(no, |front| front.halved_like(a, b))?
        } else {
            a
        };
        if let Some(members) = self.made_from(a)
            && self.made_from(b).is_some()
        {
            let a = self.in_arm(no, |front| front.regroup(a.1, &members))?;
            return self.join_tuple(test, (yes, a), (no, b));
        }
        let a = if untyped(a.1) {
            self.in_arm(no, |front| front.boxed(a))?
        } else {
            a
        };
        let b = self.agree(a, b)?;
        let errors = self.either_errors(a, b);
        let a = if a.1 == FAILED { (a.0, b.1) } else { a };
        let ty = self.types.common(b.1, a.1)?;
        let id = self.ssa.join(test, (yes, [a.0]), (no, [b.0]), [ty]);
        self.set_own_errors((id, ty), errors);
        if self.types.item(ty).is_some() {
            self.join_length(id, a.0, b.0);
        }
        Some((id, ty))
    }

    /// Add to the end of an arm that is already over, where the arm after it starts at
    /// `no` and is still open. That arm can't use the fields that this reads.
    fn in_arm<T>(&mut self, no: BlockId, add: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let known = self.known.len();
        let mark = self.ssa.arm_mark();
        let result = add(self)?;
        self.ssa.move_to_arm(mark, no);
        self.known.truncate(known);
        Some(result)
    }

    /// Join two tuples that this function made without storing either.
    fn join_tuple(
        &mut self,
        test: Val,
        (yes, a): (BlockId, Value),
        (no, b): (BlockId, Value),
    ) -> Option<Value> {
        let (mut left, mut right) = (vec![], vec![]);
        self.in_arm(no, |front| front.leaves(a, a, &mut left))?;
        self.leaves(a, b, &mut right)?;
        let types = left
            .iter()
            .zip(&right)
            .map(|(&x, &y)| self.types.common(y.1, x.1));
        let types: Vec<_> = types.collect::<Option<_>>()?;
        let values = |all: &[Value]| all.iter().map(|x| x.0).collect::<Vec<_>>();
        let (yes, no) = ((yes, values(&left)), (no, values(&right)));
        let first = self.ssa.join(test, yes, no, types.iter().copied());
        let mut joined = Vec::with_capacity(types.len());
        for (i, t) in types.into_iter().enumerate() {
            let value = (first + i, t);
            let errors = self.either_errors(left[i], right[i]);
            self.set_own_errors(value, errors);
            joined.push(value);
        }
        self.regrouped(a, &mut joined.into_iter())
    }

    pub(super) fn branch(&mut self, limit: u16) -> Option<Value> {
        self.conditional(|f| f.expression(limit, false))
    }

    /// An initializer can mention its own value on a path that needn't run.
    pub(super) fn conditional(
        &mut self,
        read: impl FnOnce(&mut Self) -> Option<Value>,
    ) -> Option<Value> {
        let old = std::mem::replace(&mut self.frame.conditional, true);
        let value = read(self);
        self.frame.conditional = old;
        value
    }

    pub(super) fn initializing(&self) -> bool {
        self.resolution == Resolution::Initializer || self.ssa.ssa().constant
    }

    /// The condition of a clause, which can't have effects.
    pub(super) fn guard(&mut self, next: u16, failed: &mut Failed) -> Option<()> {
        let effect = std::mem::take(&mut self.frame.effect);
        self.condition(next, failed)?;
        self.frame.effect = effect;
        Some(())
    }

    pub(super) fn guards(&mut self, limit: u16, end: usize) -> Option<Value> {
        let next = limit.checked_sub(1)?;
        self.eat(KwIf)?;
        let (base, known) = (self.locals.len(), self.known.len());
        let mut failed = Failed::default();
        if end == 0 {
            self.condition(next, &mut failed)?;
        } else {
            self.guard(next, &mut failed)?;
        }
        let outer = self.frame.outer;
        if end == 0 && self.kind() == KwThen {
            self.frame.outer = base;
        }
        let value = self.guarded(limit, end, (base, known), &failed);
        self.frame.outer = outer;
        value
    }

    /// The branches after a condition.
    fn guarded(
        &mut self,
        limit: u16,
        end: usize,
        (base, known): (usize, usize),
        failed: &Failed,
    ) -> Option<Value> {
        let next = limit.checked_sub(1)?;
        if end == 0 && self.eat(Kind::KwReturn).is_some() {
            self.early_return(next)?;
            self.locals.truncate(base);
            self.otherwise(failed)?;
            let value = self.lines(next)?;
            self.known.truncate(known);
            return Some(value);
        }
        let yes = self.ssa.block();
        let a = self.guarded_body(next, failed)?;
        // The other branch can give a list in memory.
        let a = self.materialize(a);
        self.locals.truncate(base);
        let no = self.otherwise(failed)?;
        let b = if self.kind() == KwIf {
            self.guards(next, end)?
        } else if self.eat(KwElse).is_some() {
            self.branch(next)?
        } else if self.frame.at < end {
            // The next clause binds its own names to the same parameters.
            self.next_clause()?;
            self.locals.truncate(self.frame.base);
            self.params()?;
            self.body(end, next)?
        } else {
            return self.types.fail("missing else or final clause");
        };
        self.known.truncate(known);
        self.join(Val::NONE, (yes, a), (no, b))
    }

    pub(super) fn lookup(&mut self, name: &str) -> Option<(Arg, Val)> {
        if let Some(local) = self.binding(name) {
            return Some(local);
        }
        let f = &self.frame;
        match f.file.find(f.at.saturating_sub(1), name) {
            Ok(def) => self.named(def?),
            Err(message) => self.types.fail(message),
        }
    }

    pub(super) fn named(&mut self, def: DefId) -> Option<(Arg, Val)> {
        let (file, d) = self.definition(def);
        if d.arity() != 0 {
            return Some((Arg::Callback(def), Val::NONE));
        }
        let value = d.start() + 2;
        (file.tokens[value - 1].kind == Kind::Eq).then_some(())?;
        let token = file.tokens[value];
        let literal = d.end() == value + 1
            && !(d.signature != 0 && token.kind == Kind::Decimal)
            && (!matches!(token.kind, Ident | TypeIdent)
                || matches!(token.text(file.source), ty::TRUE | ty::FALSE));
        if !literal {
            let number = |t: &Token| matches!(t.kind, Number | Kind::Char | Comma);
            if d.signature == 0
                && token.kind == LBracket
                && let [_, items @ .., _] = &file.tokens[value..d.end()]
                && items.iter().all(number)
            {
                // Each use decides the type of the numerals.
                let frame = self.frame;
                (self.frame.file, self.frame.tokens, self.frame.at) = (file, &file.tokens, value);
                let (v, t) = self.literal_list(EXPR_DEPTH)?;
                self.frame = frame;
                self.heads[def.index()] = u32::MAX;
                return Some((Arg::Data(t), v));
            }
            return self.global(def);
        }
        // It has no instance, but it's checked here.
        self.heads[def.index()] = u32::MAX;
        let (v, mut ty) = self.literal(token, file.source, false)?;
        if d.signature != 0 {
            let super::Type::Data(t) = file.signature(d)?.result else {
                return None;
            };
            self.types.unify(ty, t.into())?;
            ty = t.into();
        }
        Some((Arg::Data(ty), v))
    }

    /// A constant that the program computes when it starts.
    fn global(&mut self, def: DefId) -> Option<(Arg, Val)> {
        let (id, t) = self.instance(def, &mut [])?;
        if self.instances[id].state == STARTED {
            if self.ssa.ssa().constant && !self.frame.conditional && !self.attempts.skipped {
                return self.types.fail("recursive constant");
            }
            let ty = self.types.root(t);
            self.types.field(ty, true)?;
            // A function called during startup may also run after this constant
            // is ready. Only a read that actually runs can block initialization.
            let slot = self
                .ssa
                .int(-1 - i64::from(crate::ssa::narrow(self.demands.len())));
            self.demands.push((self.frame.id, id));
            return Some((Arg::Data(ty), self.ssa.host(Host::Demand, &[slot], ty)));
        }
        if self.instances[id].state == 0 {
            let prior = self.resolution;
            self.resolution = Resolution::Initializer;
            let outside = std::mem::replace(&mut self.outside, self.active.len());
            self.force(id)?;
            self.outside = outside;
            self.resolution = prior;
            // Constants have one instance. Its variant count stores the stack slot.
            self.constants += 1;
            (self.constants < STARTED).then_some(())?;
            self.instances[id].state |= self.constants;
        }
        let ty = self.types.root(t);
        self.types.field(ty, true)?;
        let slot = self.instances[id].state & !STARTED;
        Some((Arg::Data(ty), self.ssa.bind(Inst::Global(slot), ty)))
    }

    pub(super) fn binding(&self, name: &str) -> Option<(Arg, Val)> {
        let &(_, arg, v) = self.locals[self.frame.base..]
            .iter()
            .rev()
            .find(|p| p.0 == name)?;
        Some((arg, v))
    }

    pub(super) fn literal(&mut self, token: Token, source: &str, negative: bool) -> Option<Value> {
        let word = token.text(source);
        let numeral = |kind| Numeral {
            span: token.span(),
            kind,
        };
        let (bits, ty) = match token.kind {
            Number => return self.integer(numeral(NumeralKind::Number), source, negative),
            Kind::Char => {
                let c =
                    faun_syntax::literal::scalar(numeral(NumeralKind::Character), source).ok()?;
                let n = u32::from(c);
                // Character literals stand for ASCII when used as bytes.
                let bits = n.bit_width().max(if c.is_ascii() { 0 } else { 9 });
                return Some((self.ssa.int(n.into()), self.types.literal(bits.into())));
            }
            Kind::Decimal => {
                let n = word.parse::<f64>().ok()?;
                let bits = (if negative { -n } else { n }).to_bits().cast_signed();
                let v = self.ssa.bind(Inst::Num(bits), F64);
                if self.frame.file.scalar("F32").is_some() {
                    let n = word.parse::<f32>().ok()?;
                    self.ssa
                        .singles
                        .push((v, (if negative { -n } else { n }).to_bits()));
                }
                return Some((v, F64));
            }
            TypeIdent if matches!(word, ty::TRUE | ty::FALSE) => {
                (i64::from(word == ty::TRUE), BOOL)
            }
            _ => return None,
        };
        Some((self.ssa.bind(Inst::Num(bits), ty), ty))
    }

    /// A decimal can supply the word of an F32. A computed F64 never can.
    pub(super) fn decimal(&mut self, value: Value, expected: Ty) -> Option<Value> {
        if value.1 != F64 || self.ssa.singles.is_empty() {
            return Some(value);
        }
        let t = self.types.root(expected);
        if self.frame.file.scalar("F32") != Some(t)
            || !self.home(t).is_some_and(crate::index::Index::in_library)
        {
            return Some(value);
        }
        let &(_, bits) = self.ssa.singles.iter().rev().find(|p| p.0 == value.0)?;
        let c = self.constructors(t).next()?;
        let word = self.ssa.bind(Inst::Num(i64::from(bits)), U32);
        self.construct_from(c, &[(word, U32)])
    }

    fn numeral(&mut self, n: i64) -> Value {
        if n < 0 {
            return (self.ssa.bind(Inst::Num(n), INT), self.types.difference());
        }
        let bits = n.cast_unsigned().bit_width();
        (self.ssa.int(n), self.types.literal(bits.into()))
    }

    fn integer(&mut self, n: Numeral, source: &str, negative: bool) -> Option<Value> {
        let word = n.text(source);
        let number = if word.starts_with('0') {
            u64::from_str_radix(n.digits(source), n.radix(source))
        } else {
            word.parse()
        };
        if let Ok(x) = number {
            if x < SMALL.cast_unsigned() {
                let x = x.cast_signed();
                return Some(if negative {
                    (self.ssa.bind(Inst::Num(-x), INT), INT)
                } else {
                    self.numeral(x)
                });
            }
            if !negative {
                let ty = self.types.literal(x.bit_width().into());
                return Some((self.ssa.numeral([x.cast_signed()], ty), ty));
            }
        }
        let value = faun_syntax::literal::magnitude(n, source).ok()?;
        let ty = if negative {
            INT
        } else {
            self.types.literal(value.bits())
        };
        let v = self
            .ssa
            .numeral(value.iter_u64_digits().map(u64::cast_signed), ty);
        if !negative {
            return Some((v, ty));
        }
        let zero = self.ssa.int(0);
        Some((self.ssa.binary(Bin::Sub, zero, v, INT), INT))
    }

    /// Whether `args` means the arguments of the program here.
    fn reads_arguments(&self) -> bool {
        self.frame.running && self.binding("args").is_none()
    }

    fn arguments(&mut self, next: u16) -> Option<Value> {
        match self.peek_method(ty::LIST) {
            Some(Op::Get) if self.parses_argument() => {
                self.method(ty::LIST)?;
                self.argument_at(next)
            }
            Some(Op::Size) => {
                self.method(ty::LIST)?;
                self.eat(RParen)?;
                Some((self.ssa.bind(Inst::Argc, U64), NAT))
            }
            _ => Some(self.all_arguments()),
        }
    }

    /// Whether `.get(i).try_map(U64.from_utf8)` comes next, or the same with another
    /// word or with `Nat` and `ok_or`. Those need no list of the arguments.
    fn parses_argument(&self) -> bool {
        let tokens = &self.frame.tokens[self.frame.at + 2..];
        let source = &self.frame.file.source;
        let Some([dot, map, _, tag, _, from, _, rest @ ..]) =
            super::pairs::closing(tokens).and_then(|end| tokens.get(end + 1..))
        else {
            return false;
        };
        let default = || rest.get(1).is_some_and(|t| t.text(source) == "ok_or");
        dot.kind == Dot
            && map.text(source) == "try_map"
            && from.text(source) == "from_utf8"
            && match tag.text(source) {
                ty::U8 | ty::U16 | ty::U32 | ty::U64 => true,
                ty::NAT => default(),
                _ => false,
            }
    }

    pub(super) fn effects(&self) -> bool {
        self.frame.inline != Some(faun_syntax::ast::Arrow::Pure)
            && (self.frame.effect || self.frame.file.library)
            && !self.frame.running
    }

    pub(super) fn allow_effect(&mut self) -> Option<()> {
        if !self.effects() {
            return self.types.fail(if self.frame.effect || self.frame.running {
                "effect in a pure callback"
            } else {
                "effect in a guard or a pure function"
            });
        }
        Some(())
    }

    fn name(&mut self, next: u16) -> Option<Value> {
        let name = self.take_name()?;
        if name == "args" && self.reads_arguments() {
            return self.arguments(next);
        }
        match self.lookup(name) {
            Some((Arg::Data(HOST), _)) if self.kind() == Dot => self.host_member(next),
            Some((Arg::Data(HOST), _)) => Some((self.ssa.bind(Inst::Num(0), HOST), HOST)),
            Some((Arg::Data(t), v)) => Some((v, t)),
            Some((Arg::Callback(def), _)) => {
                let value = self.call(def, None, next)?;
                self.parameter_result(def, value)
            }
            Some((Arg::Type(t), _)) => self.type_function(t, next),
            None if name == "dbg" => self.debug_call(next),
            None => self.library_call(name, next),
        }
    }

    /// A field or a method of the host, from the dot.
    fn host_member(&mut self, next: u16) -> Option<Value> {
        self.allow_effect()?;
        let file = self.frame.file;
        let field = file.tokens.get(self.frame.at + 1)?.text(file.source);
        let method = file.tokens.get(self.frame.at + 3);
        let op = method.map(|t| t.text(file.source));
        let op = |owner| op.and_then(|name| lookup(owner, name)).and_then(|e| e.op);
        if field == "stdin" {
            use Op::{FoldLines, MapLines, ReadAll, ReadLines, ReadText};
            if let Some(ReadAll | ReadText | ReadLines | FoldLines | MapLines) = op(ty::STDIN) {
                return self.stdin(next);
            }
        }
        if let Some(&(_, _, name)) = HOST_FIELDS.iter().find(|f| f.0 == field)
            && (op(ty::STDOUT) != Some(Op::Write)
                || self
                    .files
                    .iter()
                    .take_while(|f| f.library)
                    .any(|f| f.scalar(name).is_some()))
        {
            return self.host_field(name, next);
        }
        if matches!(field, "stdout" | "stderr") {
            return self.write_stream(field == "stderr", next);
        }
        self.host_call(next)
    }

    fn host_call(&mut self, next: u16) -> Option<Value> {
        let op = self.method(ty::HOST)?;
        let code = match op {
            Op::Args => {
                self.eat(RParen)?;
                return self.arguments(next);
            }
            Op::Eprintln => return self.report_line(next),
            Op::Exit => self.exit_code()?,
            Op::Run | Op::TryRun | Op::RunStdin | Op::TryRunStdin => self.run_host(op)?,
            _ => {
                self.print_call(op)?;
                return self.tuple(&[]);
            }
        };
        self.end_args()?;
        let t = self.types.never();
        Some((self.ssa.host(Host::Exit, &[code.0], t), t))
    }

    /// A field that a library module implements, or its one method, from the dot.
    fn host_field(&mut self, name: &str, next: u16) -> Option<Value> {
        let mut library = self.files.iter().take_while(|f| f.library);
        if name.ends_with('!') {
            let def = library.find_map(|f| f.names.get(name))?;
            self.expect([Dot, EffectIdent, CallParen])?;
            let nothing = self.tuple(&[])?;
            return self.call(*def, Some(nothing), next);
        }
        let c = library.find_map(|f| {
            let mut all = f.constructors.iter();
            all.find(|c| c.name == name && f.scalar(name) == Some(c.ty))
        })?;
        self.expect([Dot, Ident])?;
        self.construct(c, next)
    }

    /// The text of `eprintln!`.
    fn report_line(&mut self, next: u16) -> Option<Value> {
        let text = self.typed(TEXT, next)?;
        self.end_args()?;
        let end = self.ssa.literal([i64::from(b'\n')], TEXT);
        let line = self.ssa.host(Host::Concat, &[text, end], TEXT);
        self.ssa.host(Host::ReportError, &[line], U64);
        self.tuple(&[])
    }

    /// `stdout.write!(bytes)` or `stderr.write!(bytes)`, from the first dot.
    fn write_stream(&mut self, errors: bool, next: u16) -> Option<Value> {
        self.expect([Dot, Ident])?;
        self.expect_method(ty::STDOUT, Op::Write)?;
        let bytes = self.typed(BYTES, next)?;
        self.end_args()?;
        if errors {
            let status = self.ssa.host(Host::ReportError, &[bytes], U64);
            let success = self.ssa.int(1);
            return Some((self.ssa.binary(Bin::Eq, status, success, STATUS), STATUS));
        }
        self.ssa.host(Host::WriteBytes, &[bytes], U64);
        Some((self.flush(), U64))
    }

    /// Another definition of the library type or module that the current one is in.
    fn neighbor(&self, name: &str) -> Option<&'static crate::standard::Entry> {
        let entry = self.frame.file.origin?;
        let (owner, _) = entry.key().rsplit_once('.')?;
        lookup(owner, name).or_else(|| lookup(entry.code().0, name))
    }

    /// A value or function that an argument names.
    pub(super) fn argument_named(&mut self, name: &str) -> Option<(Arg, Val)> {
        if let Some(found) = self.lookup(name) {
            return Some(found);
        }
        let def = self.library_def(self.neighbor(name)?)?;
        Some((Arg::Callback(def), Val::NONE))
    }

    fn library_call(&mut self, name: &str, next: u16) -> Option<Value> {
        (self.types.error.is_none()).then_some(())?;
        if self.frame.file.origin.is_some() {
            let Some(e) = self.neighbor(name) else {
                return self.system(name, next);
            };
            let owner = e.key().rsplit_once('.')?.0;
            if e.op == Some(Op::Wrap) {
                self.eat(CallParen)?;
                return self.conversion(Op::Wrap, owner, next);
            }
            if matches!(e.op, Some(Op::ShiftLeft | Op::ShiftRight)) {
                self.eat(CallParen)?;
                let v = self.expr(next)?;
                self.eat(Comma)?;
                return self.numeric_operation(e, v, next);
            }
            if e.arity == 0 {
                return self.scalar_constant(owner, e);
            }
            let def = self.library_def(e)?;
            return self.call(def, None, next);
        }
        if self.frame.file.library && matches!(name, "exp32" | "tanh32" | "log32") {
            let module = if name == "log32" {
                "float_log32"
            } else {
                "float_exp32"
            };
            let def = self.packed_def(module, name)?;
            return self.call(def, None, next);
        }
        if self.frame.file.library
            && let Some(value) = self.system(name, next)
        {
            return Some(value);
        }
        self.types.fail(format!("unknown name {name}"))
    }

    /// A call of a routine that takes and returns words.
    fn system_word(&mut self, routine: Host, count: usize, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        let mut args = Vec::with_capacity(count);
        for i in 0..count {
            self.separator(i)?;
            args.push(self.typed(U64, next)?);
        }
        self.end_args()?;
        Some((self.ssa.host(routine, &args, U64), U64))
    }

    /// `system_leave!` returns a value from the function with the given frame.
    /// `system_wrap!` puts one in a record, whose type then says nothing about it, and
    /// `system_unwrap!` takes it out. `system_any` is the same in a function that never runs.
    #[cold]
    fn system_value(&mut self, name: &str, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        let frame = if name == "system_leave!" {
            let frame = self.typed(U64, next)?;
            self.eat(Comma)?;
            Some(frame)
        } else {
            None
        };
        let value = self.expr(next)?;
        let value = self.boxed(value)?;
        self.end_args()?;
        let t = self.types.fresh();
        let v = match (frame, name) {
            (Some(frame), _) => self.ssa.host(Host::Leave, &[frame, value.0], t),
            (None, "system_wrap!") => {
                let fields = self.ssa.arguments([value.0]);
                self.ssa.bind(Inst::Record(fields), t)
            }
            _ => self.ssa.bind(Inst::Field(value.0, 0), t),
        };
        Some((v, t))
    }

    /// The routines that `system.fn` uses in `library/host`.
    #[cold]
    fn system(&mut self, name: &str, next: u16) -> Option<Value> {
        let (routine, count) = match name {
            "system_call!" => return self.system_call(None, next),
            "system_read!" => return self.system_call(Some(0), next),
            "system_fill!" => return self.system_call(Some(0x80000), next),
            "system_leave!" | "system_wrap!" | "system_unwrap!" | "system_any" => {
                return self.system_value(name, next);
            }
            "system_result!" => (Host::SystemResult, 0),
            "system_load!" => (Host::SystemLoad, 1),
            "system_store!" => (Host::SystemStore, 2),
            "system_start!" => (Host::SystemStart, 0),
            "system_open_task!" => (Host::OpenTask, 1),
            "system_pause_task!" => (Host::PauseTask, 1),
            "system_resume_task!" => (Host::ResumeTask, 2),
            "system_close_task!" => (Host::CloseTask, 0),
            "system_frame!" => (Host::Frame, 0),
            "system_enter!" => (Host::Enter, 1),
            _ => return None,
        };
        self.system_word(routine, count, next)
    }

    /// The arguments of `system_call!` are the number and up to six words or lists of
    /// bytes, which pass their address. `system_read!` first has a list, how many bytes
    /// to add and `here` as the argument with their address. `system_fill!` always adds
    /// them all.
    fn system_call(&mut self, fills: Option<i64>, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        let (routine, t, before, kept) = match fills {
            Some(_) => (Host::SystemRead, BYTES, 3, 2),
            None => (Host::SystemCall, U64, 1, 3),
        };
        let mut number = fills.unwrap_or(0);
        let (mut first, mut lists, mut words) = (Vec::new(), Vec::new(), Vec::new());
        let mut count = 0;
        while self.kind() != RParen {
            let name = self.frame.tokens[self.frame.at].text(self.frame.file.source);
            if first.is_empty() && fills.is_some() {
                first.push(self.typed(BYTES, next)?);
            } else if first.len() < before {
                first.push(self.expr(next)?.0);
            } else {
                if name == "here" {
                    self.eat(Ident)?;
                    number |= count << 16;
                } else {
                    let (v, t) = self.expr(next)?;
                    let is_list = self.types.root(t) == BYTES;
                    lists.extend(is_list.then_some(v));
                    words.push((count, v, is_list));
                }
                count += 1;
            }
            if self.kind() != RParen {
                self.eat(Comma)?;
            }
        }
        self.end_args()?;
        self.pass_words(&words);
        lists.resize(kept, self.ssa.int(0));
        let flags = self.ssa.int(number);
        let last = first.last_mut()?;
        *last = self.ssa.binary(Bin::Or, *last, flags, U64);
        first.extend(lists);
        Some((self.ssa.host(routine, &first, t), t))
    }

    /// Store the arguments of a system call, with whether each is a list.
    fn pass_words(&mut self, words: &[(i64, Val, bool)]) {
        for &(i, v, is_list) in words {
            let i = self.ssa.int(i);
            let store = [Host::SystemWord, Host::SystemList][usize::from(is_list)];
            self.ssa.host(store, &[i, v], U64);
        }
    }

    fn push_slots(&mut self, first: Val, count: usize) {
        self.inputs.extend((0..count).map(|i| first + i));
    }

    // A specialized callback is known statically. Only its free variables travel
    // at run time, as consecutive arguments in the callback's position.
    fn lambda(&mut self, effect: bool) -> Option<Arg> {
        let file = self.frame.file;
        let id = file.callback(self.frame.at)?;
        let d = file.defs[id];
        let def = DefId::new(file.base + id)?;
        let tokens = &file.tokens[d.start() + 1..d.end()];
        let section = file.tokens[d.start()].kind == Dot;
        let body = match tokens.iter().position(|t| t.kind == Bar) {
            _ if section => 1,
            bar => bar? + 1,
        };
        for t in &tokens[..if section { 0 } else { body }] {
            if t.kind == Ident {
                self.available(t.text(file.source), self.locals.len())?;
            }
        }
        let start = self.environment.len();
        let base = self.inputs.len();
        self.free_names(tokens, body, start, effect)?;
        self.frame.at = d.end();
        self.capture(def, start, self.inputs.len() - base)
            .map(Arg::Callback)
    }

    fn free_names(
        &mut self,
        tokens: &'a [Token],
        body: usize,
        start: usize,
        effect: bool,
    ) -> Option<()> {
        let file = self.frame.file;
        // A pattern can bind more names in the body. A call's head is a use
        // even when the surrounding expression introduces a name.
        let inner = tokens.get(body..)?;
        let patterns = std::cell::LazyCell::new(|| {
            inner
                .iter()
                .any(|t| matches!(t.kind, Kind::Eq | Kind::KwIs | LBrace | Bar))
        });
        let mentions = |part: &[Token], name| {
            part.iter()
                .any(|t| matches!(t.kind, Ident | EffectIdent) && t.text(file.source) == name)
        };
        for i in body..tokens.len() {
            if tokens[i].kind == EffectIdent && !effect {
                self.frame.at += i + 1;
                return self.types.fail("effect in a pure callback");
            }
            if !matches!(tokens[i].kind, Ident | EffectIdent) || tokens[i - 1].kind == Dot {
                continue;
            }
            let name = tokens[i].text(file.source);
            if let Some((arg, v)) = self.binding(name) {
                if !self.environment[start..].iter().any(|&(n, _)| n == name) {
                    self.capture_local(name, arg, v)?;
                }
            } else if !file.in_library()
                && name != "dbg"
                && !mentions(&tokens[..body], name)
                && file.find(self.frame.at, name) == Ok(None)
                && (!*patterns
                    || tokens.get(i + 1).is_some_and(|t| t.kind == CallParen)
                        && !mentions(&tokens[body..i], name))
            {
                self.frame.at += i + 1;
                return self.types.fail(format!("unknown name {name}"));
            }
        }
        Some(())
    }

    fn capture_local(&mut self, name: &'a str, mut arg: Arg, mut v: Val) -> Option<()> {
        if let Arg::Data(t) = arg
            && t != HOST
        {
            let (whole, t) = self.boxed((v, t))?;
            v = whole;
            let t = self.settle(t, NUM)?;
            self.types.field(t, true)?;
            arg = Arg::Data(self.types.root(t));
        }
        self.environment.push((name, arg));
        self.push_slots(v, self.slots(arg));
        Some(())
    }

    fn capture(&mut self, source: DefId, start: usize, slots: usize) -> Option<DefId> {
        let mut id = source;
        for _ in 0..256 {
            use std::collections::hash_map::Entry;
            let c = match self.closures.entry(id) {
                Entry::Occupied(e) => e.into_mut(),
                Entry::Vacant(e) => {
                    e.insert(super::Closure {
                        source,
                        next: None,
                        env: start.try_into().ok()?..self.environment.len().try_into().ok()?,
                        slots: slots.try_into().ok()?,
                    });
                    return Some(id);
                }
            };
            if self.environment[wide(c.env.start)..wide(c.env.end)] == self.environment[start..] {
                self.environment.truncate(start);
                return Some(id);
            }
            if c.next.is_none() {
                c.next = Some(DefId::new(self.heads.len())?);
                self.heads.push(0);
            }
            id = c.next?;
        }
        self.types.fail("too many capture variants")
    }

    #[inline]
    fn argument(&mut self, def: DefId, i: usize, next: u16, concrete: bool) -> Option<Arg> {
        if matches!(self.kind(), Bar | Dot) {
            let effect = self.takes_effect(def, i);
            return self.lambda(effect);
        }
        if self.kind() == TypeIdent
            && let Some(def) = self.method_argument().or_else(|| self.maker())
        {
            return Some(Arg::Callback(def));
        }
        let f = &self.frame;
        let value = if matches!(self.kind(), Ident | EffectIdent)
            && matches!(f.tokens[f.at + 1].kind, Comma | RParen)
        {
            let (arg, slot) = self.argument_named(f.tokens[f.at].text(f.file.source))?;
            self.frame.at += 1;
            let Arg::Data(t) = arg else {
                self.push_slots(slot, self.slots(arg));
                return Some(arg);
            };
            (slot, t)
        } else if matches!(self.kind(), TypeIdent | LBracket | LBrace) {
            self.written_argument(def, i, next)?
        } else {
            self.expr(next)?
        };
        let value = self.resolve_argument(value)?;
        self.pass(value, def, i, concrete)
    }

    /// A method such as `Nat.max` that an argument names.
    fn method_argument(&mut self) -> Option<DefId> {
        let f = &self.frame;
        let start = f.at;
        let kinds = f.tokens[start + 1..].iter().map(|t| t.kind);
        if !kinds.take(2).eq([Dot, Ident])
            || !matches!(f.tokens.get(start + 3)?.kind, Comma | RParen)
        {
            return None;
        }
        let own = f.file.scalar(f.tokens[start].text(f.file.source));
        let def = self.function_named(own);
        let def = def.filter(|&def| self.definition(def).1.arity() > 0);
        if def.is_none() {
            self.frame.at = start;
        }
        def
    }

    /// Whether a function that is argument `i` of a definition can have effects.
    fn takes_effect(&self, def: DefId, i: usize) -> bool {
        let (file, d) = self.definition(def);
        if self.frame.file.in_library() {
            return true;
        }
        if let Some(sig) = file.signature(d) {
            return sig.takes_effect(i);
        }
        let mut depth = 0;
        let mut at = 0;
        let head = file.tokens[d.start() + 1..d.end()].iter();
        let named = head.take_while(|t| {
            depth += i32::from(t.kind.is_opening()) - i32::from(t.kind.is_closing());
            at += usize::from(depth == 1 && t.kind == Comma);
            depth > 0 && at <= i
        });
        named.last().is_some_and(|t| t.kind == EffectIdent)
    }

    /// An argument that can start from the type in a signature.
    #[inline(never)]
    fn written_argument(&mut self, def: DefId, i: usize, next: u16) -> Option<Value> {
        let (file, d) = self.definition(def);
        let sig = file.signature(d);
        let sig =
            sig.filter(|s| d.concrete() || matches!(s.args.get(i), Some(super::Type::Data(_))));
        let expected = sig.and_then(|s| self.resolve(&s, s.args[i], None, &mut vec![]));
        if self.kind() == TypeIdent && expected == Some(ERRORS) {
            let errors = self.declared_errors(file, d, i);
            let start = self.frame.tokens[self.frame.at].start;
            self.place_errors = errors.map(|errors| (start, errors));
        }
        self.written(expected, next)
    }

    /// Whether a function can be checked before its caller. The caller may have
    /// to decide a type variable first.
    pub(super) fn early(&mut self, id: usize) -> bool {
        let Some(instance) = self.instances.get(id) else {
            return false;
        };
        instance.state & STARTED == 0
            && self.varied.get(&id) != Some(&true)
            && !(instance.result > LAST
                && self.types.unsettled(instance.result)
                && self.args[instance.args()]
                    .iter()
                    .any(|arg| matches!(arg, Arg::Callback(_))))
    }

    #[inline]
    pub(super) fn resolve_argument(&mut self, value: Value) -> Option<Value> {
        if value.1 <= LAST {
            return Some(value);
        }
        self.resolve_call(value)
    }

    fn resolve_call(&mut self, value: Value) -> Option<Value> {
        // An argument's representation is part of the callee's specialization.
        if self.unknown(value.1)
            && let Some((id, _)) = self.ssa.call_args(value.0)
            && self.early(id)
        {
            self.force(id)?;
            let output = self.tuple_calls.get(&id).and_then(|a| a.output);
            let t = self.types.root(value.1);
            return self.call_result(value.0, t, output);
        }
        Some(value)
    }

    /// The result inferred for a call just after its opening parenthesis.
    fn result_hint(&self, def: DefId, receiver: Option<Value>) -> Option<Def> {
        let caller = self.frame.file;
        if receiver.is_some() || caller.empties.is_empty() || !self.varied_result(def) {
            return None;
        }
        let name = self.frame.tokens[self.frame.at.checked_sub(2)?];
        caller.empties.get(&name.start).copied()
    }

    pub(super) fn call(&mut self, def: DefId, receiver: Option<Value>, next: u16) -> Option<Value> {
        if receiver.is_none() && self.eat(CallParen).is_none() {
            return self.builder(def, next);
        }
        let (file, d) = self.definition(def);
        let result = self.result_hint(def, receiver);
        let arity = d.arity();
        (arity > 0).then_some(())?;
        let mut local = [Arg::Data(INT); 4];
        let mut spill = Vec::new();
        let args = if let Some(args) = local.get_mut(..arity) {
            args
        } else {
            spill = std::mem::take(&mut self.spill);
            spill.resize(arity, Arg::Data(INT));
            &mut spill[..]
        };
        let eager = receiver.is_some() || d.matched() || file.origin.is_some();
        let base = self.inputs.len();
        for (i, arg) in args.iter_mut().enumerate() {
            *arg = if let (0, Some(v)) = (i, receiver) {
                self.pass(v, def, 0, true)?
            } else {
                self.separator(i - usize::from(receiver.is_some()))?;
                self.argument(def, i, next, eager || d.signature != 0)?
            };
        }
        self.end_args()?;
        if args
            .iter()
            .any(|&a| matches!(a, Arg::Data(t) if variable(self.types.root(t))))
        {
            self.parameter_types(def, args)?;
        }
        let value = self.dispatch(def, args, base, eager, result);
        if !spill.is_empty() {
            self.spill = spill;
        }
        value
    }

    pub(super) fn dispatch(
        &mut self,
        def: DefId,
        args: &mut [Arg],
        base: usize,
        eager: bool,
        result: Option<Def>,
    ) -> Option<Value> {
        let force = eager || (1..32).contains(&self.depth);
        let (id, mut t) = self.instance(def, args)?;
        // A call of `make(n)` can need a particular record layout even
        // before the caller passes it to the function that decides it.
        if let Some(d) = result {
            let sig = self.frame.file.signature(d)?;
            let ty = self.resolve(&sig, sig.result, None, &mut vec![])?;
            self.types.unify(t, ty)?;
        }
        // Check readers early to propagate borrows up the call chain. Main
        // has no parameters to lend and should constrain inferred results first.
        let reader = self.depth == 0
            && (crate::check::scalar(t) || t > LAST && self.frame.id != 0)
            && args
                .iter()
                .any(|a| matches!(*a, Arg::Data(t) if !crate::check::scalar(t)));
        if (force || reader) && self.early(id) {
            self.force(id)?;
            t = self.vary(id, t);
        }
        self.invoke(id, t, base)
    }

    pub(super) fn invoke(&mut self, id: usize, t: Ty, base: usize) -> Option<Value> {
        let callback = Arg::Callback(self.instances[id].def);
        let count = self.slots(callback);
        if count != 0 {
            let &(_, _, slot) = self.locals[self.frame.base..]
                .iter()
                .rev()
                .find(|p| p.1 == callback)?;
            self.push_slots(slot, count);
        }
        self.call_bound(id, t, base)
    }

    fn resolve_callee(&mut self, id: usize, t: Ty) -> Option<()> {
        // Initializers must see all dependencies before claiming a global slot.
        // A queued callee could still introduce another constant.
        if self.instances[id].state & STARTED == 0
            && (self.resolution == Resolution::Initializer
                || (self.ssa.loops != 0
                    || matches!(
                        self.kind(),
                        Dot | Question | Kind::KwIs | Kind::InterpolationEnd
                    ))
                    && self.unknown(t)
                    && self.early(id))
        {
            self.force(id)?;
        }
        if id != self.frame.id && self.instances[id].state & READY == 0 {
            if self.resolution == Resolution::Initializer {
                return self.read_dependencies(id);
            }
            self.waits.push((self.frame.id, id));
            self.frame.pending = true;
        }
        Some(())
    }

    /// Read everything that a function calls, so that every constant it uses comes
    /// before the current one.
    #[cold]
    fn read_dependencies(&mut self, id: usize) -> Option<()> {
        let mut all = vec![id];
        let mut next = 0;
        while let Some(&id) = all.get(next) {
            next += 1;
            if self.active[..self.outside].contains(&id) {
                return self.types.fail("unresolved constant dependency");
            }
            if self.instances[id].state & STARTED == 0 {
                self.force(id)?;
            }
            for &(_, callee) in self.waits.iter().filter(|w| w.0 == id) {
                if self.instances[callee].state & READY == 0 && !all.contains(&callee) {
                    all.push(callee);
                }
            }
        }
        // A function being read can still call others.
        if !all.iter().any(|id| self.active.contains(id)) {
            for id in all {
                self.instances[id].state |= READY;
            }
        }
        Some(())
    }

    fn call_bound(&mut self, id: usize, t: Ty, base: usize) -> Option<Value> {
        self.resolve_callee(id, t)?;
        let call = self.tuple_calls.get(&id);
        let output = call.and_then(|a| a.output);
        if call.is_some_and(|a| a.inputs) {
            self.pass_members(id, base)?;
        }
        let t = self.types.root(t);
        let pure = crate::check::scalar(t) && !self.effects();
        let v = self
            .ssa
            .call(id, &self.inputs[base..], output.unwrap_or(t), pure);
        self.inputs.truncate(base);
        let value = self.call_result(v, t, output)?;
        if crate::check::scalar(t) {
            return Some(value);
        }
        let (file, d) = self.definition(self.instances[id].def);
        let found = self.failures.get(&id).copied();
        if file.origin.is_none()
            && !d.fails()
            && !(self.valued && d.needs_caller())
            && found.is_none()
        {
            return Some(value);
        }
        let errors = self.declared_errors(file, d, d.arity());
        let errors = errors.or_else(|| (self.valued && file.never_fails(d)).then_some(0));
        let errors = errors.or(found);
        self.declare_errors(errors, value);
        self.declare_value(file, d, value);
        Some(value)
    }

    fn call_result(&mut self, v: Val, t: Ty, output: Option<Ty>) -> Option<Value> {
        if output.is_none() {
            return Some((v, t));
        }
        let types = self.few_members(t)?;
        for (&t, read) in types[1..].iter().zip([Inst::Result(1), Inst::Result(2)]) {
            self.ssa.bind(read, t);
        }
        Some((self.assembled(v, &types)?, t))
    }

    /// Whether a call hasn't returned enough to tell how to use its result.
    pub(super) fn unknown(&mut self, t: Ty) -> bool {
        let ty = self.types.root(t);
        ty > LAST && !self.types.undecided(ty)
    }
}

impl Front<'_, '_> {
    pub(super) fn arithmetic(&mut self, op: Bin, a: Value, b: Value) -> Option<Value> {
        let mut ty = self.types.binary(op, a.1, b.1)?;
        // Only these operations form a numeral. A difference after a
        // remainder, for instance, can be a saturating Nat subtraction.
        if matches!(op, Bin::Add | Bin::Sub | Bin::Mul | Bin::Shl)
            && self.types.exact(a.1)
            && self.types.exact(b.1)
        {
            if let Some(n) = self.fold(op, a.0, b.0) {
                // The operands and the result must all fit the chosen word.
                let (v, result) = self.numeral(n);
                return Some((v, self.types.operand(ty, result)?));
            }
            if let Some(left) = self.ssa.integer(a.0)
                && let Some(right) = self.ssa.integer(b.0)
                && let Some(n) = op.exact(left, right)
            {
                if n.sign() == Sign::Minus {
                    let signed = self.types.difference();
                    self.types.unify(ty, signed)?;
                } else {
                    let width = self.types.literal(n.bits());
                    ty = self.types.operand(ty, width)?;
                    if n.bits() <= 61 {
                        return Some((self.ssa.int(i64::try_from(n).unwrap()), ty));
                    }
                    if n.bits() <= Bin::LONGEST {
                        let v = self
                            .ssa
                            .numeral(n.iter_u64_digits().map(u64::cast_signed), ty);
                        return Some((v, ty));
                    }
                }
            }
        }
        let ty = self.types.open(ty);
        let v = self.ssa.binary(op, a.0, b.0, ty);
        Some((v, ty))
    }

    // Keep arithmetic on small literals allocation free.
    fn fold(&self, op: Bin, a: Val, b: Val) -> Option<i64> {
        let repr = &self.ssa.ssa().repr;
        if repr[a.index()].ty() != NUM || repr[b.index()].ty() != NUM {
            return None;
        }
        op.fold(self.ssa.number(a)?, self.ssa.number(b)?)
    }
}

impl Bin {
    // Match the limit on exact arithmetic in the stock checker. A larger
    // shift already rules out every word type. Leave its value to runtime.
    pub(crate) const LONGEST: u64 = 1024;

    pub(crate) fn exact(self, a: BigInt, b: BigInt) -> Option<BigInt> {
        Some(match self {
            Self::Add => a + b,
            Self::Sub => a - b,
            Self::Mul => a * b,
            Self::Shl => a << u64::try_from(b).unwrap_or(Self::LONGEST).min(Self::LONGEST),
            _ => return None,
        })
    }

    pub(crate) fn fold(self, a: i64, b: i64) -> Option<i64> {
        let n = match self {
            Self::Add => a.checked_add(b),
            Self::Sub => a.checked_sub(b),
            Self::Mul => a.checked_mul(b),
            Self::Div => Some(a.checked_div_euclid(b).unwrap_or(0)),
            Self::Rem => Some(a.checked_rem_euclid(b).unwrap_or(a)),
            Self::And => Some(a & b),
            Self::Or => Some(a | b),
            Self::Xor => Some(a ^ b),
            Self::Min => Some(a.min(b)),
            Self::Max => Some(a.max(b)),
            Self::Shl if (0..61).contains(&b) => a.checked_mul(1 << b),
            Self::Shr if b >= 0 => Some(if b < 64 { a >> b } else { 0 }),
            _ => None,
        }?;
        (-SMALL..SMALL).contains(&n).then_some(n)
    }
}

// Parsing a right operand can emit extra blocks, for example in a & b.
struct Reader<'r, 'a, 's> {
    front: &'r mut Front<'a, 's>,
    /// Where the names that this expression binds start.
    base: usize,
    next: u16,
    remaining: u16,
    previous: Option<BinaryOp>,
    failed: Checks,
}

impl<'r, 'a, 's> Reader<'r, 'a, 's> {
    fn new(front: &'r mut Front<'a, 's>, limit: u16) -> Option<Self> {
        let next = limit.checked_sub(1)?;
        Some(Self {
            base: front.locals.len(),
            front,
            next,
            remaining: next.min(254),
            previous: None,
            failed: None,
        })
    }

    /// When `a is A(n) | b is B(n)` holds, either side supplies `n`.
    fn alternative(&mut self, left: Value, infix: Infix) -> Option<Value> {
        let f = &mut *self.front;
        let mut failed = self.failed.take().unwrap_or_default();
        if left.0 != Val::NONE {
            f.check(left.0, &mut failed);
        }
        let mut names = Vec::new();
        let values = f.same_names(self.base, true, &mut names)?;
        let yes = f.ssa.exit([]);
        f.otherwise(&failed)?;
        let (value, checks) = right(f, self.next, infix).ok()?;
        let mut no = checks.unwrap_or_default();
        f.types.unify(value.1, BOOL)?;
        if value.0 != Val::NONE {
            f.check(value.0, &mut no);
        }
        let mut others = Vec::new();
        let supplied = f.same_names(self.base, true, &mut others)?;
        let second = f.ssa.exit([]);
        let mut both = Vec::new();
        for ((name, t), v) in names.into_iter().zip(values) {
            if let Some(i) = others.iter().position(|n| n.0 == name) {
                let t = f.types.common(t, others[i].1)?;
                f.ssa.exit_with(yes, v);
                f.ssa.exit_with(second, supplied[i]);
                both.push((name, t));
            }
        }
        no.known = no.known.min(failed.known);
        f.known.truncate(no.known);
        let first = f.ssa.meet(&[yes, second], both.iter().map(|n| n.1));
        for (i, (name, t)) in both.into_iter().enumerate() {
            f.locals.push((name, Arg::Data(t), first + i));
        }
        self.failed = Some(no);
        Some((Val::NONE, BOOL))
    }
}

impl ExpressionParser for Reader<'_, '_, '_> {
    type Value = Value;
    type Error = ();
    #[inline]
    fn look(&self) -> Kind {
        self.front.kind()
    }

    #[inline]
    fn operand(&mut self) -> Result<Value, ()> {
        self.front.operand(self.next).ok_or(())
    }

    #[inline]
    fn conditional(&mut self) -> Result<Value, ()> {
        self.front.guards(self.next, 0).ok_or(())
    }

    fn is_pattern(&mut self, v: Value) -> Result<Value, ()> {
        let f = &mut *self.front;
        f.frame.at += 1;
        if f.has_arms() {
            return f.arms(v, self.next).ok_or(());
        }
        f.matches(v, self.failed.get_or_insert_default()).ok_or(())
    }

    #[inline]
    fn combine(&mut self, left: Value, infix: Infix) -> Result<Value, ()> {
        self.remaining = self.remaining.checked_sub(1).ok_or(())?;
        self.front.frame.at += 1;
        let op = Bin::from(infix.op);
        let conflicts = move |other| faun_syntax::have_no_order(infix.op, other);
        if self.previous.replace(infix.op).is_some_and(conflicts) {
            return Err(());
        }
        let f = &mut *self.front;
        if op == Bin::And && f.types.root(left.1) == BOOL {
            if left.0 != Val::NONE {
                f.check(left.0, self.failed.get_or_insert_default());
            }
            let (value, failed) = right(f, self.next, infix)?;
            if let Some(checks) = failed {
                self.failed.get_or_insert_default().append(*checks);
            }
            f.types.unify(value.1, BOOL).ok_or(())?;
            return Ok((value.0, BOOL));
        }
        if op == Bin::Or && f.locals.len() > self.base && f.types.root(left.1) == BOOL {
            return self.alternative(left, infix).ok_or(());
        }
        let left = f.checked(left, self.failed.take(), self.base).ok_or(())?;
        let t = f.types.root(left.1);
        if matches!(op, Bin::And | Bin::Or) && !integer(t) && !f.types.undecided(t) {
            return either_side(f, (op, left), self.next, infix);
        }
        let equality = matches!(op, Bin::Eq | Bin::Ne);
        let mut left = left;
        if equality {
            left = f.resolve_argument(left).ok_or(())?;
        }
        let b = if equality && f.kind() == TypeIdent {
            compared(f, left.1, self.next, infix)?
        } else {
            operand(f, self.next, infix)?
        };
        f.note_sides(left, b);
        f.infix(op, left, b).ok_or(())
    }
}

/// The constructor on the right of `==`. The left side says which type it belongs to.
fn compared(f: &mut Front<'_, '_>, left: Ty, next: u16, infix: Infix) -> Result<Value, ()> {
    f.compared = Some((f.frame.tokens[f.frame.at].start, left));
    let held = f.held.replace(left);
    let value = operand(f, next, infix);
    f.held = held;
    value
}

/// `a & b` or `a | b`, which reads `b` only if `a` doesn't decide it, or a call of the
/// type's method.
fn either_side(
    f: &mut Front<'_, '_>,
    (op, left): (Bin, Value),
    next: u16,
    infix: Infix,
) -> Result<Value, ()> {
    let name = if op == Bin::Or { "or" } else { "and" };
    let template = f.types.template(left.1);
    if let Some(def) = f.method_named(template, name) {
        let b = operand(f, next, infix)?;
        f.types.unify(left.1, b.1).ok_or(())?;
        return f.invoke_values(def, &[left, b]).ok_or(());
    }
    f.types.unify(left.1, BOOL).ok_or(())?;
    // A field read on the right may never run.
    let known = f.known.len();
    let yes = f.ssa.start();
    let (a, no, b) = if op == Bin::Or {
        let a = (f.ssa.bind(Inst::Num(1), BOOL), BOOL);
        (a, f.ssa.start(), operand(f, next, infix)?)
    } else {
        let a = operand(f, next, infix)?;
        let no = f.ssa.start();
        (a, no, (f.ssa.bind(Inst::Num(0), BOOL), BOOL))
    };
    f.known.truncate(known);
    f.join(left.0, (yes, a), (no, b)).ok_or(())
}

fn operand(f: &mut Front<'_, '_>, next: u16, infix: Infix) -> Result<Value, ()> {
    let base = f.locals.len();
    let (value, failed) = right(f, next, infix)?;
    f.checked(value, failed, base).ok_or(())
}

/// The operand after an operator, with the checks that it depends on.
fn right(f: &mut Front<'_, '_>, next: u16, infix: Infix) -> Result<(Value, Checks), ()> {
    let mut reader = Reader::new(f, next).ok_or(())?;
    let op = infix.op;
    let skipped = reader.front.attempts.skipped;
    reader.front.attempts.skipped |= matches!(op, BinaryOp::And | BinaryOp::Or);
    let value = infix.right(&mut reader)?;
    reader.front.attempts.skipped = skipped;
    let conflicts = |other| faun_syntax::have_no_order(op, other);
    if reader.previous.is_some_and(conflicts) {
        return Err(());
    }
    Ok((value, reader.failed))
}

/// The methods that operators call.
const OPERATORS: [(Bin, &str); 8] = [
    (Bin::Add, "add"),
    (Bin::Sub, "sub"),
    (Bin::Mul, "mul"),
    (Bin::Div, "div"),
    (Bin::Rem, "mod"),
    (Bin::And, "and"),
    (Bin::Or, "or"),
    (Bin::Xor, "xor"),
];

/// The operator that calls a method.
pub(super) fn operator(method: &str) -> Option<Bin> {
    Some(OPERATORS.iter().find(|o| o.1 == method)?.0)
}

impl From<BinaryOp> for Bin {
    fn from(op: BinaryOp) -> Self {
        use BinaryOp as B;
        match op {
            B::Add => Self::Add,
            B::Subtract => Self::Sub,
            B::Multiply => Self::Mul,
            B::Divide => Self::Div,
            B::Remainder => Self::Rem,
            B::Equal => Self::Eq,
            B::NotEqual => Self::Ne,
            B::Greater => Self::Gt,
            B::GreaterEqual => Self::Ge,
            B::Less => Self::Lt,
            B::LessEqual => Self::Le,
            B::ShiftLeft => Self::Shl,
            B::ShiftRight => Self::Shr,
            B::And => Self::And,
            B::Or => Self::Or,
            B::Xor => Self::Xor,
        }
    }
}

impl Front<'_, '_> {
    #[inline]
    fn infix(&mut self, op: Bin, left: Value, b: Value) -> Option<Value> {
        let left = self.decimal(left, b.1)?;
        let b = self.decimal(b, left.1)?;
        let t = self.types.root(left.1);
        let number = crate::check::scalar(t) || self.types.undecided(t);
        if number {
            return self.arithmetic(op, left, b);
        }
        if op.compares() {
            return self.ordering(op, left, b);
        }
        let template = self.types.template(left.1);
        if let Some(owner) = self.declared_type(template) {
            let name = OPERATORS.iter().find(|o| o.0 == op)?.1;
            let def = *owner.names.get(name)?;
            self.types.unify(left.1, b.1)?;
            return self.invoke_values(def, &[left, b]);
        }
        self.arithmetic(op, left, b)
    }
}
