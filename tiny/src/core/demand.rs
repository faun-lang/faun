//! Compile a closed first-order subset from token ranges. If any construct
//! needs the full checker, abandon the partial image and let it take over.
use super::check::{BOOL, DATA, INT, Types};
use super::index::{Data, Def, Index};
use super::{Bin, Inst, Ssa, lower, native};
use faun_syntax::lex::Kind::{
    self, Arrow, CallParen, Comma, Dot, EffectIdent, EqEq, Ge, Gt, Ident, KwElse, KwIf, KwThen,
    LParen, Le, Lt, Minus, Ne, Number, Plus, RParen, Star, TypeIdent, Wild,
};

type Value = (usize, usize); // SSA value and type variable

struct Parser<'a> {
    source: &'a str,
    index: Index<'a>,
    types: Types,
    queue: Vec<usize>,
    locals: Vec<(&'a str, usize)>,
    host: Option<&'a str>,
    recursive_reader: Option<usize>,
    at: usize,
    ssa: Ssa,
}

pub(super) fn compile(source: &str, index: Index<'_>) -> Option<(native::Code, usize)> {
    let entry = *index.names.get("main!")?;
    let n = index.defs.len();
    let mut p = Parser {
        source,
        index,
        types: Types::new(),
        queue: Vec::with_capacity(n),
        locals: vec![],
        host: None,
        recursive_reader: None,
        at: 0,
        ssa: Ssa::default(),
    };
    let mut code = native::Code::new(entry);
    p.demand(entry);
    let mut i = 0;
    while let Some(&id) = p.queue.get(i) {
        p.function(id, id == entry)?;
        code.push(id, &p.ssa);
        i += 1;
    }
    if i < n {
        p.index.check_unused(source)?;
    }
    Some((code, i))
}

impl<'a> Parser<'a> {
    // Install a signature before the body. Forward and recursive calls use
    // the same consecutive slots for the result and its parameters.
    fn demand(&mut self, id: usize) -> usize {
        let def = &mut self.index.defs[id];
        if def.result == 0 {
            def.result = self.types.fresh(def.arity);
            self.queue.push(id);
        }
        def.result
    }

    fn kind(&self) -> Kind {
        self.index.tokens[self.at].kind
    }

    #[inline]
    fn take(&mut self, k: Kind) -> Option<&'a str> {
        let token = self.index.tokens[self.at];
        if token.kind != k {
            return None;
        }
        self.at += 1;
        Some(token.text(self.source))
    }

    fn function(&mut self, id: usize, entry: bool) -> Option<()> {
        let d = self.index.defs[id];
        let ret = d.result;
        self.at = d.start + 2;
        self.locals.clear();
        self.host = None;
        self.recursive_reader = None;
        self.ssa.begin(if entry { 0 } else { d.arity });
        let mut owners = 0;
        let mut pattern = None;
        let (body, ty) = if entry && d.second == 0 {
            self.types.unify(ret, INT).ok()?;
            let result = self.entry()?;
            (self.at == d.end).then_some(result)?
        } else if self.index.tokens[d.start].kind != Ident || d.arity > 64 {
            return None;
        } else if d.second != 0 {
            let data = self.index.data?;
            if d.arity != 1 {
                return None;
            }
            self.types.unify(ret + 1, DATA).ok()?;
            pattern = Some((data.mask, data.fields));
            owners = 1;
            self.recursive_reader = Some(id);
            self.case(d, data)?
        } else {
            owners = self.params(ret, d.arity)?;
            self.recursive_reader = (owners != 0).then_some(id);
            self.body(d.end)?
        };
        self.types.unify(ret, ty).ok()?;
        self.ssa.finish(body, owners, pattern);
        Some(())
    }

    fn params(&mut self, ret: usize, arity: usize) -> Option<u64> {
        let mut owners = 0;
        for i in 0..arity {
            let ty = self.types.root(ret + 1 + i);
            // Later constraints could turn an unknown argument into an owner.
            if self.index.data.is_some() && ty > DATA {
                return None;
            }
            if ty == DATA {
                owners |= 1 << i;
            }
            self.local(i, ty)?;
        }
        Some(owners)
    }

    fn local(&mut self, i: usize, ty: usize) -> Option<()> {
        if i > 0 {
            self.take(Comma)?;
        }
        let name = if self.take(Wild).is_some() {
            ""
        } else {
            let name = self.take(Ident)?;
            if self.locals.iter().any(|p| p.0 == name) {
                return None;
            }
            name
        };
        self.locals.push((name, ty));
        Some(())
    }

    fn body(&mut self, end: usize) -> Option<Value> {
        self.take(RParen)?;
        self.take(Arrow)?;
        let result = self.expr(0, 128)?;
        (self.at == end).then_some(result)
    }

    fn method(&mut self, kind: Kind, name: &str) -> Option<()> {
        self.take(Dot)?;
        (self.take(kind)? == name).then_some(())?;
        self.take(CallParen)?;
        Some(())
    }

    fn entry(&mut self) -> Option<Value> {
        let host = self.take(Ident)?;
        self.host = Some(host);
        self.take(RParen)?;
        self.take(Arrow)?;
        let mut closing = 1;
        while self.take(LParen).is_some() {
            closing += 1;
        }
        (self.take(Ident)? == host).then_some(())?;
        self.method(EffectIdent, "exit!")?;
        let result = if let Some(n) = self.take(Number) {
            (self.ssa.bind(Inst::Num(n.parse::<u8>().ok()?.into())), INT)
        } else {
            (self.take(TypeIdent)? == "U8").then_some(())?;
            self.method(Ident, "wrap")?;
            closing += 1;
            self.expr(0, 128)?
        };
        for _ in 0..closing {
            self.take(RParen)?;
        }
        Some(result)
    }

    fn case(&mut self, d: Def, data: Data<'a>) -> Option<Value> {
        let first = (d.start + 2, d.second);
        let second = (d.second + 2, d.end);
        let (node, empty) = if self.index.tokens[first.0].text(self.source) == data.node {
            (first, second)
        } else {
            (second, first)
        };
        self.at = node.0;
        (self.take(TypeIdent)? == data.node).then_some(())?;
        self.take(CallParen)?;
        self.locals.push(("", DATA));
        for i in 0..usize::from(data.fields) {
            self.local(i, data.field(i))?;
        }
        self.take(RParen)?;
        let yes = self.ssa.start(None);
        lower::unpack(&mut self.ssa, data.fields);
        let (a, ty) = self.body(node.1)?;
        self.at = empty.0;
        (self.take(TypeIdent)? == data.empty).then_some(())?;
        self.locals.clear();
        let no = self.ssa.start(None);
        let (b, t) = self.body(empty.1)?;
        self.types.unify(ty, t).ok()?;
        Some((self.ssa.join(0, yes, a, no, b), ty))
    }

    fn expr(&mut self, min: u8, limit: u8) -> Option<Value> {
        let next = limit.checked_sub(1)?;
        let (mut value, mut ty) = match self.kind() {
            Number => {
                let n = self.take(Number)?.parse().ok()?;
                (self.ssa.bind(Inst::Num(n)), INT)
            }
            Ident => self.name(next)?,
            TypeIdent => self.tag(next)?,
            KwIf if min == 0 => return self.branch(next),
            LParen => {
                self.at += 1;
                let v = self.expr(0, next)?;
                self.take(RParen)?;
                v
            }
            _ => return None,
        };
        let mut remaining = next;
        while let Some((prec, op)) = operator(self.kind()) {
            if prec < min {
                break;
            }
            remaining = remaining.checked_sub(1)?;
            self.at += 1;
            let (other, t) = self.expr(prec + 1, next)?;
            ty = self
                .types
                .binary(op, ty, t, self.index.data.is_some())
                .ok()?;
            value = self.ssa.bind(Inst::Binary(op, value, other));
            if prec == 1 {
                break;
            }
        }
        Some((value, ty))
    }

    fn branch(&mut self, next: u8) -> Option<Value> {
        self.at += 1;
        let (test, ty) = self.expr(1, next)?;
        self.types.unify(ty, BOOL).ok()?;
        self.take(KwThen)?;
        let yes = self.ssa.start(None);
        let (a, ty) = self.expr(1, next)?;
        self.take(KwElse)?;
        let no = self.ssa.start(None);
        let (b, t) = self.expr(1, next)?;
        self.types.unify(ty, t).ok()?;
        Some((self.ssa.join(test, yes, a, no, b), ty))
    }

    fn name(&mut self, next: u8) -> Option<Value> {
        let name = self.take(Ident)?;
        if self.host == Some(name) {
            self.method(EffectIdent, "args!")?;
            self.take(RParen)?;
            self.method(Ident, "size")?;
            self.take(RParen)?;
            return Some((self.ssa.bind(Inst::Argc), INT));
        }
        if let Some(i) = self.locals.iter().position(|p| p.0 == name) {
            return Some((i, self.locals[i].1));
        }
        self.take(CallParen)?;
        let id = *self.index.names.get(name)?;
        // Recursive readers can fuse with constructors in the full front end.
        if self.recursive_reader == Some(id) {
            return None;
        }
        let ret = self.demand(id);
        let arity = self.index.defs[id].arity;
        let args = self.args(next, arity, |i| ret + 1 + i)?;
        Some((self.ssa.bind(Inst::Call(id, args)), ret))
    }

    fn tag(&mut self, next: u8) -> Option<Value> {
        let tag = self.take(TypeIdent)?;
        if matches!(tag, "True" | "False") {
            return Some((self.ssa.bind(Inst::Num(i64::from(tag == "True"))), BOOL));
        }
        let data = self.index.data?;
        if tag == data.empty {
            return Some((self.ssa.bind(Inst::Num(0)), DATA));
        }
        if tag != data.node {
            return None;
        }
        self.take(CallParen)?;
        let fields = self.args(next, data.fields.into(), |i| data.field(i))?;
        Some((self.ssa.bind(Inst::Alloc(fields, data.mask)), DATA))
    }

    fn args(
        &mut self,
        next: u8,
        count: usize,
        slot: impl Fn(usize) -> usize,
    ) -> Option<Vec<usize>> {
        let mut args = Vec::with_capacity(count);
        let mut child = None;
        for i in 0..count {
            if i > 0 {
                self.take(Comma)?;
            }
            let ty = slot(i);
            if ty == DATA
                && let Some((start, end, v)) = child
                && self.repeat(start, end)
            {
                self.ssa.bind(Inst::Retain(v));
                args.push(v);
                continue;
            }
            let start = self.at;
            let (v, t) = self.expr(0, next)?;
            self.types.unify(ty, t).ok()?;
            if ty == DATA && v >= self.locals.len() {
                child = Some((start, self.at, v));
            }
            args.push(v);
        }
        self.take(RParen)?;
        Some(args)
    }

    // Constructor arguments are pure. Share identical computed children.
    // The ownership pass already handles repeated parameters and fields.
    fn repeat(&mut self, start: usize, end: usize) -> bool {
        let tokens = &self.index.tokens;
        let after = self.at + (end - start);
        if after >= tokens.len() || !matches!(tokens[after].kind, Comma | RParen) {
            return false;
        }
        for (a, b) in tokens[start..end].iter().zip(&tokens[self.at..after]) {
            if a.kind != b.kind || a.text(self.source) != b.text(self.source) {
                return false;
            }
        }
        self.at = after;
        true
    }
}

const fn operator(k: Kind) -> Option<(u8, Bin)> {
    Some(match k {
        EqEq => (1, Bin::Eq),
        Ne => (1, Bin::Ne),
        Lt => (1, Bin::Lt),
        Le => (1, Bin::Le),
        Gt => (1, Bin::Gt),
        Ge => (1, Bin::Ge),
        Plus => (2, Bin::Add),
        Minus => (2, Bin::Sub),
        Star => (3, Bin::Mul),
        _ => return None,
    })
}
