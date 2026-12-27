//! Values are SSA numbers during
//! direct emission and expression indices when a caller needs a summary.
use super::{Arg, BOOL, Bin, DATA, Data, Def, Expr, Front, INT, Value};
use crate::standard::ty;
use crate::{
    Inst,
    check::{F64, FLAGS, LONGS, RANGE, U64, WORDS},
    facts::Op,
    lower,
};
use faun_syntax::lex::Kind::{
    self, Amp, Arrow, Bar, CallParen, Comma, Dot, EffectIdent, EqEq, Ge, Gt, Ident, KwElse, KwIf,
    KwThen, LBracket, LParen, Le, Lt, Minus, Ne, Number, Plus, RParen, Star, TypeIdent, Wild,
};

impl<'a, const DIRECT: bool> Front<'a, '_, DIRECT> {
    pub(super) fn kind(&self) -> Kind {
        self.frame.file.tokens[self.frame.at].kind
    }

    #[inline]
    pub(super) fn take(&mut self, k: Kind) -> Option<&'a str> {
        let f = &mut self.frame;
        let token = f.file.tokens[f.at];
        if token.kind != k {
            return None;
        }
        f.at += 1;
        Some(token.text(f.file.source))
    }

    // In direct mode the operands are already SSA values.
    #[inline]
    fn emit(&mut self, e: Expr) -> usize {
        if !DIRECT {
            return self.add(e);
        }
        let inst = match e {
            Expr::Num(n) => Inst::Num(n),
            Expr::Bool(b) => Inst::Num(i64::from(b)),
            Expr::Empty => Inst::Num(0),
            Expr::Argc => Inst::Argc,
            Expr::Param(i) => return i,
            Expr::Field(i) => return self.frame.arity + i,
            Expr::Binary(op, a, b) => Inst::Binary(op, a, b),
            Expr::Node(v, m) => Inst::Alloc(v, m),
            Expr::Resolved(id, args) => Inst::Call(id, args),
            _ => unreachable!(),
        };
        self.ssa.bind(inst)
    }

    pub(super) fn clauses(&mut self, d: Def) -> Option<Value> {
        if self.frame.id == 0 {
            let v = self.entry()?;
            return (d.second == 0 && self.frame.at == d.end).then_some(v);
        }
        if DIRECT && self.frame.file.tokens[d.start].kind == Bar {
            self.frame.at -= 1;
            self.params(0)?;
            self.take(Bar)?;
            if let Some(env) = self.captures.get(&self.instances[self.frame.id].def) {
                let first = self.frame.arity - env.len();
                for (i, &(name, t)) in env.iter().enumerate() {
                    self.locals.push((name, Arg::Data(t), first + i));
                }
            }
            let body = self.expr(0, 128)?;
            return (self.frame.at == d.end).then_some(body);
        }
        if self.frame.file.tokens[d.start].kind != Ident {
            return None;
        }
        if DIRECT && d.matched {
            return self.matching(d.end, u64::MAX);
        }
        if d.second != 0 {
            return self.case(d, self.frame.file.data?);
        }
        self.params(0)?;
        self.body(d.end, 128)
    }

    fn params(&mut self, start: usize) -> Option<()> {
        let id = self.frame.id;
        let mut slot = start;
        let range = self.instances[id].args.clone();
        for i in start..range.len() {
            let arg = self.args[range.start + i];
            self.local(i, arg, slot)?;
            slot += self.slots(arg);
        }
        Some(())
    }

    pub(super) fn local(&mut self, i: usize, arg: Arg, slot: usize) -> Option<()> {
        if i > 0 {
            self.take(Comma)?;
        }
        if let Arg::Pair(a, b) = arg {
            let v = self.pair((slot, a), (slot + 1, b))?;
            return self.pattern(v);
        }
        if DIRECT
            && self.kind() == Kind::LBrace
            && let Arg::Data(t) = arg
        {
            return self.record_pattern((slot, t));
        }
        let name = if self.take(Wild).is_some() {
            ""
        } else {
            let name = self.take(Ident)?;
            if self.locals[self.frame.base..].iter().any(|p| p.0 == name) {
                return self.types.fail(format!("duplicate parameter {name}"));
            }
            name
        };
        self.locals.push((name, arg, slot));
        Some(())
    }

    fn body(&mut self, end: usize, limit: u16) -> Option<Value> {
        self.end_args()?;
        let result = if self.take(Arrow).is_some() {
            self.expr(0, if DIRECT { 128 } else { 512 })?
        } else {
            self.guards(limit, end)?
        };
        (self.frame.at == end).then_some(result)
    }

    pub(super) fn end_args(&mut self) -> Option<()> {
        self.take(Comma);
        self.take(RParen)?;
        Some(())
    }

    pub(super) fn peek_method(&self, owner: &str) -> Option<Op> {
        let f = &self.frame;
        let name = f.file.tokens.get(f.at + 1)?;
        if self.kind() != Dot || !matches!(name.kind, Ident | EffectIdent) {
            return None;
        }
        crate::standard::lookup(owner, name.text(f.file.source))?.op
    }

    pub(super) fn reference(&mut self, owner: &str) -> Option<Op> {
        let op = self.peek_method(owner)?;
        self.frame.at += 2;
        Some(op)
    }

    pub(super) fn method(&mut self, owner: &str) -> Option<Op> {
        let op = self.reference(owner)?;
        self.take(CallParen)?;
        Some(op)
    }

    pub(super) fn expect_method(&mut self, owner: &str, op: Op) -> Option<()> {
        (self.method(owner)? == op).then_some(())
    }

    fn entry(&mut self) -> Option<Value> {
        let host = self.take(Ident)?;
        self.frame.host = Some(host);
        self.end_args()?;
        self.take(Arrow)?;
        let mut groups = 0;
        while self.take(LParen).is_some() {
            groups += 1;
        }
        let method = loop {
            if DIRECT && groups > 0 {
                self.bindings(128)?;
            }
            (self.take(Ident)? == host).then_some(())?;
            let method = self.method(ty::HOST)?;
            if !DIRECT || groups == 0 || method != Op::Print {
                break method;
            }
            self.print()?;
            self.end_args()?;
        };
        let result = match method {
            Op::Run if DIRECT => {
                self.run_host()?;
                (self.emit(Expr::Num(0)), INT)
            }
            Op::Exit if self.kind() == Number => {
                let n = self.take(Number)?.parse::<u8>().ok()?;
                (self.emit(Expr::Num(n.into())), INT)
            }
            Op::Exit => {
                (self.take(TypeIdent)? == ty::U8).then_some(())?;
                self.expect_method(ty::U8, Op::Wrap)?;
                let v = self.expr(0, if DIRECT { 128 } else { 512 })?;
                self.types.scalar(v.1)?;
                self.end_args()?;
                v
            }
            _ => return None,
        };
        self.end_args()?;
        for _ in 0..groups {
            self.take(RParen)?;
        }
        Some(result)
    }

    fn case(&mut self, d: Def, data: Data<'a>) -> Option<Value> {
        let id = self.frame.id;
        let args = &self.args[self.instances[id].args.clone()];
        let Arg::Data(t) = args[0] else {
            return None;
        };
        self.types.unify(t, DATA)?;
        for a in &args[1..] {
            if let Arg::Data(t) = *a
                && self.types.root(t) > BOOL
            {
                return None;
            }
        }
        let first = (d.start + 2, d.second);
        let second = (d.second + 2, d.end);
        let node_first = self.frame.file.tokens[first.0].text(self.frame.file.source) == data.node;
        let (present, absent) = if node_first {
            (first, second)
        } else {
            (second, first)
        };
        let yes = self.start();
        if DIRECT {
            lower::unpack(&mut self.ssa, data.fields);
        }
        let (node, t) = self.arm(present, d.second, data, true)?;
        let no = self.start();
        let (empty, u) = self.arm(absent, d.second, data, false)?;
        self.types.unify(t, u)?;
        let v = if DIRECT {
            self.ssa.join(0, yes, node, no, empty)
        } else {
            self.add(Expr::Case {
                empty,
                node,
                mask: data.mask,
                fields: data.fields,
            })
        };
        Some((v, t))
    }

    fn arm(
        &mut self,
        (start, end): (usize, usize),
        second: usize,
        data: Data<'a>,
        node: bool,
    ) -> Option<Value> {
        self.frame.at = start;
        self.locals.truncate(self.frame.base);
        if start != second + 2 || self.take(Wild).is_none() {
            let tag = if node { data.node } else { data.empty };
            (self.take(TypeIdent)? == tag).then_some(())?;
            if node {
                self.take(CallParen)?;
                for i in 0..usize::from(data.fields) {
                    self.local(i, Arg::Data(data.field(i)), self.frame.arity + i)?;
                }
                self.end_args()?;
            }
        }
        self.params(1)?;
        self.body(end, 128)
    }

    #[inline]
    fn atom(&mut self, next: u16) -> Option<Value> {
        Some(match self.kind() {
            Number | Minus | Kind::Decimal => {
                let start = self.frame.at;
                if self.take(Minus).is_some() && !matches!(self.kind(), Number | Kind::Decimal) {
                    let (v, t) = self.expr(6, next)?;
                    self.types.unify(t, INT)?;
                    let zero = self.emit(Expr::Num(0));
                    return Some((self.emit(Expr::Binary(Bin::Sub, zero, v)), INT));
                }
                if DIRECT && self.take(Kind::Decimal).is_some() {
                    let n = self
                        .frame
                        .file
                        .text(start, self.frame.at)
                        .parse::<f64>()
                        .ok()?;
                    (self.emit(Expr::Num(n.to_bits().cast_signed())), F64)
                } else {
                    self.take(Number)?;
                    let text = self.frame.file.text(start, self.frame.at);
                    if let Some(hex) = text.strip_prefix("0x") {
                        let n = u64::from_str_radix(hex, 16).ok()?;
                        (self.emit(Expr::Num(n.cast_signed())), U64)
                    } else {
                        (self.emit(Expr::Num(text.parse().ok()?)), INT)
                    }
                }
            }
            Ident => self.name(next)?,
            TypeIdent => self.tag(next)?,
            Kind::LBrace if DIRECT => self.record(next, None)?,
            LBracket if DIRECT => self.literal_list(next)?,
            LBracket => self.literal()?,
            LParen => {
                self.frame.at += 1;
                let base = self.locals.len();
                if DIRECT {
                    self.bindings(next)?;
                }
                let mut v = self.expr(0, next)?;
                if DIRECT && self.take(Comma).is_some() {
                    let b = self.expr(0, next)?;
                    v = self.pair(v, b)?;
                }
                self.locals.truncate(base);
                self.take(RParen)?;
                v
            }
            _ => return None,
        })
    }

    pub(super) fn expr(&mut self, min: u8, limit: u16) -> Option<Value> {
        let next = limit.checked_sub(1)?;
        if self.kind() == KwIf && min == 0 {
            return self.guards(next, 0);
        }
        let mut v = self.atom(next)?;
        while self.kind() == Dot {
            v = match self.types.root(v.1) {
                _ if !DIRECT => self.sequence(v, next)?,
                crate::check::NATURAL => self.peano_method(v, next)?,
                crate::check::RECORD => self.project(v.0)?,
                FLAGS => self.flags_method(v.0, next)?,
                crate::check::EMPTY | RANGE | WORDS..=LONGS => self.list_method(v, next)?,
                F64 if self.peek_method(ty::F64) == Some(Op::Fixed) => break,
                _ => self.numeric_method(v, next)?,
            };
        }
        let mut remaining = next.min(254);
        let mut comparison = false;
        while let Some((prec, op)) = operator(self.kind()) {
            if prec < min {
                break;
            }
            remaining = remaining.checked_sub(1)?;
            self.frame.at += 1;
            let op = match op {
                None if matches!(self.types.root(v.1), U64 | INT) => {
                    Some(if prec == 1 { Bin::Or } else { Bin::And })
                }
                _ => op,
            };
            if let Some(op) = op {
                if prec == 3 && comparison {
                    return None;
                }
                let (b, t) = self.expr(prec + 1, next)?;
                if DIRECT
                    && self.frame.file.natural.is_some()
                    && self.types.root(v.1) == crate::check::NATURAL
                {
                    v = self.peano_binary(op, v, (b, t))?;
                    continue;
                }
                let (op, ty) = self.types.binary(op, v.1, t)?;
                v = (self.emit(Expr::Binary(op, v.0, b)), ty);
            } else {
                v = self.logical(v, prec, next)?;
            }
            comparison = prec == 3;
        }
        Some(v)
    }

    fn start(&mut self) -> usize {
        if DIRECT { self.ssa.start(None) } else { 0 }
    }

    pub(super) fn join(
        &mut self,
        test: usize,
        yes: usize,
        a: Value,
        no: usize,
        b: Value,
    ) -> Option<Value> {
        let ty = self.types.common(a.1, b.1)?;
        if ty == crate::check::PAIR {
            let ((first, x), (second, y)) = self.split(a)?;
            let ((c, t), (d, u)) = self.split(b)?;
            let x = self.types.common(x, t)?;
            let y = self.types.common(y, u)?;
            let v = self.ssa.join_pair(test, yes, (first, second), no, (c, d));
            return self.pair((v, x), (v + 1, y));
        }
        let id = if DIRECT {
            self.ssa.join(test, yes, a.0, no, b.0)
        } else {
            self.add(Expr::If(test, a.0, b.0))
        };
        Some((id, ty))
    }

    pub(super) fn guards(&mut self, limit: u16, end: usize) -> Option<Value> {
        let next = limit.checked_sub(1)?;
        self.take(KwIf)?;
        let (test, ty) = self.expr(1, next)?;
        self.types.unify(ty, BOOL)?;
        if DIRECT && end == 0 && self.take(Kind::KwReturn).is_some() {
            let yes = self.start();
            let result = self.expr(0, next)?;
            let no = self.start();
            self.bindings(next)?;
            let rest = self.expr(0, next)?;
            return self.join(test, yes, result, no, rest);
        }
        self.take(KwThen)?;
        let yes = self.start();
        let a = self.expr(1, next)?;
        let no = self.start();
        let b = if self.kind() == KwIf {
            self.guards(next, end)?
        } else if self.take(KwElse).is_some() {
            self.expr(1, next)?
        } else if self.frame.at < end {
            // The next clause binds its own names to the same parameters.
            self.take(Ident)?;
            self.take(CallParen)?;
            self.locals.truncate(self.frame.base);
            self.params(0)?;
            self.body(end, next)?
        } else {
            return self.types.fail("missing else or final clause");
        };
        self.join(test, yes, a, no, b)
    }

    fn logical(&mut self, (test, t): Value, prec: u8, next: u16) -> Option<Value> {
        self.types.unify(t, BOOL)?;
        let or = prec == 1;
        let yes = self.start();
        let a = if or {
            (self.emit(Expr::Bool(true)), BOOL)
        } else {
            self.expr(prec + 1, next)?
        };
        let no = self.start();
        let b = if or {
            self.expr(prec + 1, next)?
        } else {
            (self.emit(Expr::Bool(false)), BOOL)
        };
        self.join(test, yes, a, no, b)
    }

    pub(super) fn lookup(&self, name: &str) -> Option<(Arg, usize)> {
        if self.frame.element == Some(name) || self.frame.host == Some(name) {
            return None;
        }
        if let Some(&(_, arg, v)) = self.locals[self.frame.base..]
            .iter()
            .rev()
            .find(|p| p.0 == name)
        {
            return Some((arg, v));
        }
        Some((Arg::Callback(*self.frame.file.names.get(name)?), 0))
    }

    fn arguments(&mut self, next: u16) -> Option<Value> {
        match self.method(ty::LIST)? {
            Op::Get if DIRECT => self.arg_nat(next),
            Op::Size => {
                self.take(RParen)?;
                Some((self.emit(Expr::Argc), INT))
            }
            _ => None,
        }
    }

    fn name(&mut self, next: u16) -> Option<Value> {
        let name = self.take(Ident)?;
        if DIRECT && self.frame.id == 0 && name == "args" && self.frame.host.is_none() {
            return self.arguments(next);
        }
        if self.frame.host == Some(name) {
            if DIRECT
                && self
                    .frame
                    .file
                    .tokens
                    .get(self.frame.at + 1)?
                    .text(self.frame.file.source)
                    == "stdout"
            {
                self.take(Dot)?;
                self.take(Ident)?;
                self.expect_method(ty::STDOUT, Op::Write)?;
                let bytes = self.typed(WORDS, next)?;
                self.end_args()?;
                return Some((
                    self.ssa
                        .bind(Inst::Call(crate::native::WRITE_BYTES, vec![bytes])),
                    INT,
                ));
            }
            self.expect_method(ty::HOST, Op::Args)?;
            self.take(RParen)?;
            return self.arguments(next);
        }
        if self.frame.element == Some(name) {
            return Some((self.add(Expr::Element), INT));
        }
        let Some((arg, v)) = self.lookup(name) else {
            if DIRECT
                && let Some(&(entry, _)) = self
                    .loaded
                    .iter()
                    .find(|(_, f)| f.base == self.frame.file.base)
            {
                let (owner, _) = entry.key().rsplit_once('.')?;
                let e = crate::standard::lookup(owner, name)
                    .or_else(|| crate::standard::lookup(entry.code().0, name))?;
                let def = self.library_def(e)?;
                return self.call(def, None, next);
            }
            return self.types.fail(format!("unknown name {name}"));
        };
        match arg {
            Arg::Data(t) => {
                if self.frame.element.is_some() && self.data.is_some() && self.types.root(t) >= DATA
                {
                    return self
                        .types
                        .fail("cannot capture an owned value in a list callback");
                }
                if DIRECT && self.types.root(t) == FLAGS {
                    self.flags |= 1u128.checked_shl(u32::try_from(v).ok()?)?;
                }
                let e = if v < self.frame.arity {
                    Expr::Param(v)
                } else {
                    Expr::Field(v - self.frame.arity)
                };
                Some((self.emit(e), t))
            }
            Arg::Callback(def) => self.call(def, None, next),
            Arg::Pair(..) => unreachable!("pair parameters are bound as locals"),
        }
    }

    // A specialized callback is known statically. Only its free variables travel
    // at run time, as consecutive arguments in the callback's position.
    fn lambda(&mut self, values: &mut Vec<usize>) -> Option<Arg> {
        let file = self.frame.file;
        let id = file.defs.iter().rposition(|d| d.start == self.frame.at)?;
        let d = file.defs[id];
        let def = file.base + id;
        let tokens = &file.tokens[d.start + 1..d.end];
        let bar = tokens.iter().position(|t| t.kind == Bar)?;
        let mut env = vec![];
        for i in bar + 1..tokens.len() {
            if tokens[i].kind != Ident || tokens[i - 1].kind == Dot {
                continue;
            }
            let name = tokens[i].text(file.source);
            if tokens[..bar].iter().any(|t| t.text(file.source) == name)
                || env.iter().any(|&(n, _)| n == name)
            {
                continue;
            }
            if let Some((Arg::Data(t), v)) = self.lookup(name) {
                self.types.field(t, true)?;
                env.push((name, self.types.root(t)));
                values.push(v);
            }
        }
        if !env.is_empty() {
            if let Some(prior) = self.captures.get(&def) {
                (prior == &env).then_some(())?;
            } else {
                self.captures.insert(def, env);
            }
        }
        self.frame.at = d.end;
        Some(Arg::Callback(def))
    }

    #[inline]
    fn argument(&mut self, next: u16, values: &mut Vec<usize>) -> Option<Arg> {
        if DIRECT && self.kind() == Bar {
            return self.lambda(values);
        }
        let f = &self.frame;
        if self.kind() == Ident
            && matches!(f.file.tokens[f.at + 1].kind, Comma | RParen)
            && let Some((arg @ Arg::Callback(_), slot)) =
                self.lookup(f.file.tokens[f.at].text(f.file.source))
        {
            self.frame.at += 1;
            values.extend(slot..slot + self.slots(arg));
            return Some(arg);
        }
        let value = self.expr(0, next)?;
        Some(self.pass(value, values))
    }

    pub(super) fn call(&mut self, def: usize, receiver: Option<Value>, next: u16) -> Option<Value> {
        if receiver.is_none() {
            self.take(CallParen)?;
        }
        let d = self.definition(def).1;
        if DIRECT
            && let Some(op) = d.op
            && self.recognize
            && receiver.is_none()
        {
            let v = self.expr(0, next)?;
            if d.arity > 1 {
                self.take(Comma)?;
            }
            return self.sequence_call(v, op, next);
        }
        let arity = d.arity;
        let mut values = Vec::with_capacity(arity);
        let mut first = if let Some(v) = receiver {
            self.pass(v, &mut values)
        } else {
            self.argument(next, &mut values)?
        };
        let mut many = Vec::new();
        if arity != 1 {
            many.push(first);
            for _ in 1..arity {
                if receiver.is_none() || many.len() > 1 {
                    self.take(Comma)?;
                }
                many.push(self.argument(next, &mut values)?);
            }
        }
        self.end_args()?;
        let args: &mut [Arg] = if arity == 1 {
            std::slice::from_mut(&mut first)
        } else {
            &mut many
        };
        let eager = DIRECT && (d.matched || self.depth > 0 || receiver.is_some());
        if eager {
            let mut pos = 0;
            for arg in args.iter_mut() {
                if *arg == Arg::Data(crate::check::EMPTY) {
                    *arg = Arg::Data(self.types.empty_list());
                }
                if *arg == Arg::Data(RANGE) {
                    let v = self.materialize((values[pos], RANGE));
                    values[pos] = v.0;
                    *arg = Arg::Data(v.1);
                }
                pos += self.slots(*arg);
            }
        }

        // Recursive consumers can fuse with their producers.
        if DIRECT
            && self.fuse
            && def == self.instances[self.frame.id].def
            && values.len() == arity
            && args.contains(&Arg::Data(DATA))
        {
            return None;
        }
        let fresh = self.instances.len();
        let (id, t) = self.instance(def, args)?;
        if eager && id == fresh {
            self.force(id)?;
        }
        // Inline short numeric callbacks while a loop exit is still open.
        if DIRECT
            && self.depth < 2
            && id != self.frame.id
            && !self.captures.contains_key(&def)
            && self.data.is_none()
            && matches!(self.types.root(t), INT | U64 | F64)
            && args
                .iter()
                .all(|a| matches!(a, Arg::Data(INT | U64 | F64 | WORDS..=LONGS)))
            && self
                .ssa
                .blocks
                .iter()
                .rev()
                .any(|b| matches!(b.end, crate::End::Branch(_, _, 0)))
        {
            let (file, d) = self.definition(def);
            let lambda = file.tokens[d.start].kind == Bar;
            if d.end - d.start <= 32
                && (lambda
                    || d.signature != 0 && file.tokens[d.start + 2 * arity + 2].kind == Arrow)
                && !file.tokens[d.start..d.end]
                    .iter()
                    .any(|t| t.kind == Kind::KwReturn)
            {
                let caller = self.frame;
                let at = d.start + if lambda { 1 } else { 2 };
                self.frame = super::Frame::new(file, at, id, self.locals.len(), 0);
                let start = self.instances[id].args.start;
                for (p, &slot) in values.iter().enumerate() {
                    self.local(p, self.args[start + p], slot)?;
                }
                self.depth += 1;
                let v = if lambda {
                    self.take(Bar)?;
                    self.expr(0, next)?
                } else {
                    self.body(d.end, next)?
                };
                self.depth -= 1;
                self.locals.truncate(self.frame.base);
                self.frame = caller;
                self.types.unify(t, v.1)?;
                return Some(v);
            }
        }
        if !DIRECT
            && self.fuse
            && self.frame.element.is_none()
            && let Some(expr) = self.fuse(id, &values)
        {
            return Some((self.add(expr), t));
        }
        self.invoke(id, t, values)
    }

    pub(super) fn invoke(&mut self, id: usize, t: usize, mut values: Vec<usize>) -> Option<Value> {
        let callback = Arg::Callback(self.instances[id].def);
        let count = self.slots(callback);
        if count != 0 {
            let &(_, _, slot) = self.locals[self.frame.base..]
                .iter()
                .rev()
                .find(|p| p.1 == callback)?;
            values.extend(slot..slot + count);
        }
        if DIRECT && self.consumes(id) {
            values[0] = self.copy_list(values[0]);
        }
        let v = self.emit(Expr::Resolved(id, values));
        if DIRECT && self.types.root(t) == crate::check::PAIR {
            let &(x, y) = self.results.get(&id)?;
            let w = self.ssa.bind(Inst::Second);
            return self.pair((v, x), (w, y));
        }
        Some((v, t))
    }

    fn tag(&mut self, next: u16) -> Option<Value> {
        let tag = self.take(TypeIdent)?;
        if DIRECT
            && self
                .frame
                .file
                .natural
                .as_ref()
                .is_some_and(|n| [n.name, n.zero, n.succ].contains(&tag))
        {
            return self.peano_tag(tag, next);
        }
        if matches!(tag, ty::TRUE | ty::FALSE) {
            return Some((self.emit(Expr::Bool(tag == ty::TRUE)), BOOL));
        }
        if tag == ty::LIST {
            return if DIRECT {
                self.list(next)
            } else {
                self.range(next)
            };
        }
        if DIRECT && tag == ty::OK {
            self.take(CallParen)?;
            let v = self.typed(BOOL, next)?;
            self.end_args()?;
            return Some((v, crate::check::FOUND));
        }
        if DIRECT && matches!(tag, ty::F64 | ty::INT | ty::U8 | ty::U64) {
            let op = self.method(tag)?;
            let a = self.expr(0, next)?;
            self.end_args()?;
            if op == Op::Wrap && tag == ty::U8 {
                return self.wrap_byte(a);
            }
            self.types.unify(a.1, INT)?;
            return match op {
                Op::Wrap => Some((a.0, U64)),
                Op::OfNat => Some(a),
                Op::Round => Some((self.emit(Expr::Binary(Bin::Float, a.0, a.0)), F64)),
                _ => None,
            };
        }
        if tag == ty::U64 {
            self.expect_method(ty::U64, Op::Wrap)?;
            let v = self.typed(INT, next)?;
            self.end_args()?;
            return Some((v, U64));
        }
        let data = self.frame.file.data?;
        if tag == data.empty {
            return Some((self.emit(Expr::Empty), DATA));
        }
        (tag == data.node).then_some(())?;
        self.take(CallParen)?;
        self.node(data, next)
    }

    pub(super) fn wrap_byte(&mut self, (v, t): Value) -> Option<Value> {
        self.types.common(t, U64)?;
        let mask = self.emit(Expr::Num(255));
        Some((self.emit(Expr::Binary(Bin::And, v, mask)), INT))
    }

    pub(super) fn numeric_method(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        use Op::{Add, Max, Min, Mul, OfNat, Select, Sqrt, Sub, Times, ToNat};
        self.take(Dot)?;
        let name = self.take(Ident)?;
        self.take(CallParen)?;
        let ty = self.types.root(t);
        let owner = match ty {
            INT => ty::NAT,
            BOOL => ty::BOOL,
            U64 => ty::U64,
            F64 => ty::F64,
            _ => return None,
        };
        let entry = crate::standard::lookup(owner, name)?;
        if entry.op.is_none() && entry.body.is_empty() && entry.pure {
            let def = self.library_def(entry)?;
            return self.call(def, Some((v, t)), next);
        }
        let result = match entry.op {
            Some(Times) => return self.sequence_call((v, ty), Times, next),
            Some(ToNat | OfNat) => (v, INT),
            Some(Sqrt) => (self.emit(Expr::Binary(Bin::Sqrt, v, v)), F64),
            Some(Select) => {
                let a = self.expr(0, next)?;
                self.take(Comma)?;
                let b = self.expr(0, next)?;
                let yes = self.start();
                let no = self.start();
                self.join(v, yes, a, no, b)?
            }
            Some(op @ (Min | Max)) => {
                let (b, u) = self.expr(0, next)?;
                let cmp = if op == Max { Bin::Gt } else { Bin::Lt };
                let (test, _) = self.types.binary(cmp, ty, u)?;
                let cond = self.emit(Expr::Binary(test, v, b));
                let yes = self.start();
                let no = self.start();
                self.join(cond, yes, (v, t), no, (b, u))?
            }
            Some(op @ (Add | Sub | Mul)) => {
                let b = self.typed(INT, next)?;
                (self.natural_arithmetic(op, v, b)?, INT)
            }
            None if !entry.body.is_empty() => {
                let b = if entry.arity == 2 {
                    let (b, t) = self.expr(0, next)?;
                    (self.types.common(ty, t)? == ty).then_some(b)?
                } else {
                    v
                };
                self.scalar_body(entry.body, [v, b], ty)?
            }
            _ => return None,
        };
        self.end_args()?;
        Some(result)
    }

    // Compiled expressions contain only total operations. Both operands of
    // a selection are available before emitting its join.
    fn scalar_body(
        &mut self,
        body: &[crate::facts::Step],
        args: [usize; 2],
        ty: usize,
    ) -> Option<Value> {
        use crate::facts::Step;
        let mut stack = [0; crate::facts::MAX_STEPS];
        let mut n = 0;
        let mut result = ty;
        for step in body {
            let value = match *step {
                Step::Param(i) => args[usize::from(i)],
                Step::Num(x) => self.ssa.bind(Inst::Num(x)),
                Step::Choose => {
                    n -= 3;
                    self.ssa
                        .branch(stack[n], |_, yes| stack[n + if yes { 1 } else { 2 }])
                }
                Step::AsBool | Step::AsNat => {
                    result = if matches!(step, Step::AsBool) {
                        BOOL
                    } else {
                        INT
                    };
                    continue;
                }
                Step::NaturalSubtract => {
                    n -= 2;
                    self.natural_arithmetic(Op::Sub, stack[n], stack[n + 1])?
                }
                binary => {
                    n -= 2;
                    let op = match binary {
                        Step::Add => Bin::Add,
                        Step::Subtract => Bin::Sub,
                        Step::Multiply => Bin::Mul,
                        Step::Equal => Bin::Eq,
                        Step::Less => Bin::Lt,
                        Step::LessEqual => Bin::Le,
                        _ => return None,
                    };
                    let (op, _) = self.types.binary(op, ty, ty)?;
                    self.ssa.bind(Inst::Binary(op, stack[n], stack[n + 1]))
                }
            };
            stack[n] = value;
            n += 1;
        }
        debug_assert_eq!(n, 1);
        Some((stack[0], result))
    }

    fn node(&mut self, data: Data<'a>, next: u16) -> Option<Value> {
        let mut fields = Vec::with_capacity(data.fields.into());
        let mut child = None;
        for i in 0..usize::from(data.fields) {
            if i > 0 {
                self.take(Comma)?;
            }
            let ty = data.field(i);
            if DIRECT
                && ty == DATA
                && let Some((start, end, v)) = child
                && self.repeat(start, end)
            {
                self.ssa.bind(Inst::Retain(v));
                fields.push(v);
                continue;
            }
            let start = self.frame.at;
            let (v, t) = self.expr(0, next)?;
            self.types.unify(ty, t)?;
            if DIRECT
                && ty == DATA
                && v >= self.frame.arity
                && self.definition(self.instances[self.frame.id].def).1.second == 0
            {
                child = Some((start, self.frame.at, v));
            }
            fields.push(v);
        }
        self.end_args()?;
        Some((self.emit(Expr::Node(fields, data.mask)), DATA))
    }
    // Constructor arguments are pure. Share identical computed children.
    // The ownership pass already handles repeated parameters and fields.
    fn repeat(&mut self, start: usize, end: usize) -> bool {
        let tokens = &self.frame.file.tokens;
        let after = self.frame.at + (end - start);
        if after >= tokens.len() || !matches!(tokens[after].kind, Comma | RParen) {
            return false;
        }
        for (a, b) in tokens[start..end].iter().zip(&tokens[self.frame.at..after]) {
            if a.kind != b.kind || a.text(self.frame.file.source) != b.text(self.frame.file.source)
            {
                return false;
            }
        }
        self.frame.at = after;
        true
    }
}

const fn operator(k: Kind) -> Option<(u8, Option<Bin>)> {
    Some(match k {
        Bar => (1, None),
        Amp => (2, None),
        EqEq => (3, Some(Bin::Eq)),
        Ne => (3, Some(Bin::Ne)),
        Lt => (3, Some(Bin::Lt)),
        Le => (3, Some(Bin::Le)),
        Gt => (3, Some(Bin::Gt)),
        Ge => (3, Some(Bin::Ge)),
        Kind::Caret => (1, Some(Bin::Xor)),
        Kind::Shl => (4, Some(Bin::Shl)),
        Kind::Shr => (4, Some(Bin::Shr)),
        Kind::Slash => (5, Some(Bin::Div)),
        Kind::Percent => (5, Some(Bin::Rem)),
        Plus => (4, Some(Bin::Add)),
        Minus => (4, Some(Bin::Sub)),
        Star => (5, Some(Bin::Mul)),
        _ => return None,
    })
}
