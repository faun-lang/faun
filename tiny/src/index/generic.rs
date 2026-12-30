//! Check the variables of a declared function while its clauses are still
//! in the syntax batch. A call can bind its own variables, never the caller's.
use super::{
    Batch, Def, Diagnostic, Index, SCHEMA, Type,
    Type::{Applied, Callback, Data, Variable},
};
use crate::{
    check::{BOOL, NAT, NUM, TEXT, Ty, U8, U64, minimum, tuple},
    front::loops,
    ssa::Bin,
    standard::{lookup, ty},
    wide,
};
use faun_syntax::ast::{
    BinaryOp as Op, Clause, ExprId, ExprKind as E, Name, NumeralKind, Pattern, PatternId,
    Statement, Tree,
};

type Check<T> = Result<T, &'static str>;
const UNKNOWN: Type = Data(0);
const WRONG: &str = "wrong generic result";

struct Body<'a, 'b> {
    file: &'b mut Index<'a>,
    tree: &'b Tree,
    /// A nested call appends its bindings after those of its caller.
    bindings: Vec<Type>,
    locals: Vec<(&'a str, Type)>,
    def: Def,
    depth: u32,
}

impl Index<'_> {
    // A method unique to Nat settles an otherwise untyped receiver.
    pub(super) fn receiver(&self, tree: &Tree, id: ExprId) -> Result<(), Diagnostic> {
        if let E::Method { receiver, name, .. } = tree[id].kind
            && matches!(tree[tree.bare(receiver)].kind, E::Binary { .. })
            && let Ok(Some(n)) = self.word(tree, receiver, NAT, false)
            && n < 0
            && lookup(ty::NAT, name.text(self.source)).is_some()
            && lookup(ty::INT, name.text(self.source)).is_none()
        {
            return Err(self.at(tree[receiver].span, "negative result needs Int"));
        }
        Ok(())
    }

    // A bound can supply the operation at specialization. Its written
    // operands still have to fit the declared word.
    fn word(&self, tree: &Tree, id: ExprId, ty: Ty, bounded: bool) -> Check<Option<i64>> {
        const LARGE: &str = "integer literal too large";
        let source = self.source;
        let n = match tree[tree.bare(id)].kind {
            E::Number(n) => match n.kind {
                NumeralKind::Number => {
                    u64::from_str_radix(n.digits(source), n.radix(source)).map_err(|_| LARGE)?
                }
                NumeralKind::Character => {
                    let c = faun_syntax::literal::scalar(n, source).map_err(|_| LARGE)?;
                    if ty == U8 && !c.is_ascii() {
                        return Err(LARGE);
                    }
                    u64::from(c)
                }
                NumeralKind::Decimal => return Ok(None),
            },
            E::Binary { left, op, right } => {
                let shift = matches!(op, Op::ShiftLeft | Op::ShiftRight);
                let a = self.word(tree, left, ty, bounded)?;
                let amount = if shift && ty != NAT { NUM } else { ty };
                let b = self.word(tree, right, amount, bounded)?;
                let Some((a, b)) = a.zip(b) else {
                    return Ok(None);
                };
                let op = Bin::from(op);
                match op.fold(a, b) {
                    _ if bounded || op.compares() => return Ok(None),
                    // A negative operand already rules out Nat.
                    _ if ty == NAT && a.min(b) < 0 => return Ok(Some(a.min(b))),
                    value if ty == NAT => return Ok(value),
                    Some(n) => u64::try_from(n).map_err(|_| LARGE)?,
                    None if ty >= U64 || a == 0 => return Ok(None),
                    None => return Err(LARGE),
                }
            }
            _ => return Ok(None),
        };
        if ty != NAT && minimum(n.bit_width().into()) > ty {
            return Err(LARGE);
        }
        Ok(i64::try_from(n).ok())
    }

    /// In `first(x, _) -> x` the caller already has the result type.
    fn projection(&self, d: Def) -> Option<usize> {
        use faun_syntax::lex::Kind::{Arrow, Ident, LParen, RParen};
        let params = self.tokens.get(d.start() + 2..d.end())?;
        let (params, mut body) = params.split_at_checked(2 * d.arity() + 1)?;
        (params.last()?.kind == Arrow).then_some(())?;
        while let [l, inner @ .., r] = body {
            (l.kind == LParen && r.kind == RParen).then_some(())?;
            body = inner;
        }
        let [name] = body else { return None };
        (name.kind == Ident).then_some(())?;
        params
            .iter()
            .step_by(2)
            .take(d.arity())
            .position(|p| p.text(self.source) == name.text(self.source))
    }

    pub(super) fn check_signatures(&mut self, batch: Batch<'_, '_>) -> Result<(), Diagnostic> {
        // Substitutions are scratch space. No inferred types survive a clause.
        let base = self.signatures.len();
        let mut body = Body {
            file: self,
            tree: batch.tree,
            bindings: vec![],
            locals: vec![],
            def: Def::default(),
            depth: 0,
        };
        for (def, c) in batch.signed {
            body.def = def;
            body.locals.clear();
            let result = body.check(c);
            body.file.signatures.truncate(base);
            if let Err(mut why) = result {
                let sig = body.file.signature(def);
                if why == WRONG
                    && sig.is_some_and(|s| s.args.iter().any(|t| matches!(t, Callback(..))))
                {
                    why = "wrong generic callback result";
                }
                return Err(body.file.error(def.end() - 1, why));
            }
        }
        Ok(())
    }
}

impl Body<'_, '_> {
    fn check(&mut self, c: &Clause) -> Check<()> {
        let start = wide(self.def.signature - 1);
        let host = self.def.parameters() - self.def.arity();
        let (host, params) = self.tree[c.patterns].split_at(host);
        for &p in host {
            self.bind(p, UNKNOWN)?;
        }
        for (i, &p) in params.iter().enumerate() {
            self.bind(p, self.file.signatures[start + i])?;
        }
        let base = self.locals.len();
        for g in &self.tree[c.results.guarded] {
            self.condition(g.condition)?;
            self.result(g.result)?;
            self.locals.truncate(base);
        }
        if let Some(id) = c.results.otherwise {
            self.result(id)?;
        }
        Ok(())
    }

    fn result(&mut self, id: ExprId) -> Check<()> {
        self.expect(
            id,
            self.file.signatures[wide(self.def.signature - 1) + self.def.arity()],
        )
    }

    fn expect(&mut self, id: ExprId, expected: Type) -> Check<()> {
        let t = self.expr(id)?;
        if t == data(NUM)
            && let Data(word) = expected
            && matches!(Ty::from(word), U8..=U64)
        {
            self.file.word(
                self.tree,
                id,
                word.into(),
                self.file.bounds(self.def).is_some(),
            )?;
        }
        self.fit(expected, t, None)
    }

    fn bind(&mut self, pat: PatternId, t: Type) -> Check<()> {
        let tree = self.tree;
        match tree[pat] {
            Pattern::Bind(n) => self.locals.push((n.text(self.file.source), t)),
            Pattern::As { name, pattern, .. } => {
                self.locals.push((name.text(self.file.source), t));
                self.bind(pattern, t)?;
            }
            Pattern::Paren { pattern, .. } => self.bind(pattern, t)?,
            Pattern::List { .. }
            | Pattern::Tuple { .. }
            | Pattern::Constructor { .. }
            | Pattern::Number { .. }
                if matches!(t, Variable(_, false)) =>
            {
                return Err("cannot match a type variable against a concrete pattern");
            }
            Pattern::List { elements, rest, .. } => {
                for &p in &tree[elements] {
                    self.bind(p, self.item(t).unwrap_or(UNKNOWN))?;
                }
                if let Some(p) = rest {
                    self.bind(p, t)?;
                }
            }
            Pattern::Tuple { members, .. }
            | Pattern::Constructor {
                fields: members, ..
            } if let Applied(at, n) = t => {
                for (i, &p) in tree[members].iter().enumerate() {
                    let field = self.project(tree[pat], at, n, i);
                    self.bind(p, field)?;
                }
            }
            _ => tree.try_for_each_subpattern(pat, |p| self.bind(p, UNKNOWN))?,
        }
        Ok(())
    }

    fn project(&mut self, pat: Pattern, at: u32, n: u16, i: usize) -> Type {
        let all = self.file.all_types();
        let (ty, params) = all.applied(at, n);
        let Pattern::Constructor { name, .. } = pat else {
            return params.get(i).copied().unwrap_or(UNKNOWN);
        };
        let tag = name.text(self.file.source);
        let ctor = self
            .file
            .constructors
            .iter()
            .find(|ctor| ctor.ty == ty && ctor.name == tag);
        let Some(&field) = ctor.and_then(|ctor| ctor.fields.get(i)) else {
            return UNKNOWN;
        };
        let base = self.bindings.len();
        self.bindings.extend_from_slice(params);
        let projected = self
            .file
            .substitute(self.field(field), &self.bindings[base..]);
        self.bindings.truncate(base);
        projected.unwrap_or(UNKNOWN)
    }

    fn field(&self, t: Ty) -> Type {
        if t & SCHEMA == 0 {
            data(t)
        } else {
            self.file.schema_type(t)
        }
    }

    fn item(&self, t: Type) -> Option<Type> {
        match t {
            Variable(i, true) => Some(Variable(i, false)),
            Type::List(i) => Some(self.file.signatures[wide(i)]),
            Data(t) => loops::item(t.into()).map(data),
            _ => None,
        }
    }

    fn fit(&mut self, expected: Type, actual: Type, base: Option<usize>) -> Check<()> {
        if expected == UNKNOWN || actual == UNKNOWN {
            return Ok(());
        }
        if let Variable(i, false) = expected
            && let Some(base) = base
        {
            let i = base + usize::from(i);
            let bindings = &mut self.bindings;
            bindings.resize(bindings.len().max(i + 1), UNKNOWN);
            let prev = bindings[i];
            if prev == UNKNOWN {
                bindings[i] = actual;
                return Ok(());
            }
            return self.fit(prev, actual, None);
        }
        if let (Some(a), Some(b)) = (self.item(expected), self.item(actual)) {
            return self.fit(a, b, base);
        }
        let strict = |v| matches!(Ty::from(v), BOOL | TEXT);
        match (expected, actual) {
            (Applied(a, n), Applied(b, m)) | (Callback(a, n), Callback(b, m)) => {
                let ty = &self.file.signatures;
                if n != m || matches!(expected, Applied(..)) && ty[wide(a)] != ty[wide(b)] {
                    return Err(WRONG);
                }
                // An application starts with the constructor. A callback ends with the result.
                for i in 0..=usize::from(n) {
                    let ty = &self.file.signatures;
                    self.fit(ty[wide(a) + i], ty[wide(b) + i], base)?;
                }
            }
            (Variable(..), _) | (_, Variable(..)) if expected != actual => return Err(WRONG),
            (Data(a), Data(b)) if a != b && (strict(a) || strict(b)) => return Err(WRONG),
            _ => (),
        }
        Ok(())
    }

    fn lookup(&mut self, n: Name) -> (Type, Option<Def>) {
        let name = n.text(self.file.source);
        if matches!(name, "True" | "False") {
            return (data(BOOL), None);
        }
        if n.is_capitalised(self.file.source) {
            return (UNKNOWN, None);
        }
        if let Some(&(_, ty)) = self.locals.iter().rev().find(|p| p.0 == name) {
            return (ty, None);
        }
        if let Some(id) = self.file.find(self.def.start(), name) {
            return (UNKNOWN, Some(self.file.defs[id.index() - self.file.base]));
        }
        self.file.unresolved.push(n);
        (UNKNOWN, None)
    }

    fn tuple(&mut self, items: &[ExprId]) -> Check<Type> {
        let base = self.bindings.len();
        for &item in items {
            let field = self.expr(item)?;
            self.bindings.push(field);
        }
        let result = tuple(items.len()).and_then(|t| self.file.apply(t, &self.bindings[base..]));
        self.bindings.truncate(base);
        Ok(result.unwrap_or(UNKNOWN))
    }

    fn expr(&mut self, id: ExprId) -> Check<Type> {
        let base = self.locals.len();
        let t = self.test(id)?;
        self.locals.truncate(base);
        Ok(t)
    }

    fn condition(&mut self, id: ExprId) -> Check<()> {
        let t = self.test(id)?;
        self.fit(data(BOOL), t, None)
    }

    fn test(&mut self, id: ExprId) -> Check<Type> {
        if self.depth == faun_syntax::DEEPEST {
            return Err("expression nested too deeply");
        }
        self.depth += 1;
        let t = self.expression(id);
        self.depth -= 1;
        t
    }

    fn expression(&mut self, id: ExprId) -> Check<Type> {
        let tree = self.tree;
        Ok(match tree[tree.bare(id)].kind {
            E::Name(n) => self.lookup(n).0,
            E::Number(_) => data(NUM),
            E::String(_) => data(TEXT),
            E::Call(f, args) => self.call(f, &tree[args])?,
            E::If { condition, yes, no } => {
                let base = self.locals.len();
                self.condition(condition)?;
                let a = self.expr(yes)?;
                self.locals.truncate(base);
                let b = self.expr(no)?;
                self.fit(a, b, None)?;
                if a == UNKNOWN { b } else { a }
            }
            E::Is(value, pattern) => {
                let t = self.expr(value)?;
                self.bind(pattern, t)?;
                data(BOOL)
            }
            E::Binary { left, right, op } => self.binary(left, op, right)?,
            E::Block(lines) => self.block(&tree[lines])?,
            E::Return(e) => {
                self.result(e)?;
                UNKNOWN
            }
            E::List(items, tail) => self.list(&tree[items], tail)?,
            E::Tuple(items) => self.tuple(&tree[items])?,
            E::Member(v, name) => self.method(v, name.text(self.file.source), &[])?,
            E::Method {
                receiver,
                name,
                arguments,
            } => self.method(receiver, name.text(self.file.source), &tree[arguments])?,
            _ => UNKNOWN,
        })
    }

    fn method(&mut self, v: ExprId, name: &str, args: &[ExprId]) -> Check<Type> {
        let receiver = if let E::Name(n) = self.tree[self.tree.bare(v)].kind
            && let Some(names) = self.file.bounded(self.def)
            && let Some(i) = names.iter().position(|&s| s == n.text(self.file.source))
            && let Ok(i) = u16::try_from(i)
        {
            Variable(i, false)
        } else {
            self.expr(v)?
        };
        for &id in args {
            self.expr(id)?;
        }
        self.require(receiver, name)
    }

    fn list(&mut self, items: &[ExprId], tail: Option<ExprId>) -> Check<Type> {
        let rest = tail.map(|e| self.expr(e)).transpose()?;
        let mut t = rest.and_then(|v| self.item(v)).unwrap_or(UNKNOWN);
        for &item in items {
            let v = self.expr(item)?;
            if t == UNKNOWN {
                t = v;
            } else {
                self.fit(t, v, None)?;
            }
        }
        let list = self.file.list_type(t).unwrap_or_else(|| {
            self.file.signatures.push(t);
            Type::List(crate::ssa::narrow(self.file.signatures.len() - 1))
        });
        if let Some(v) = rest {
            self.fit(list, v, None)?;
        }
        Ok(list)
    }

    fn block(&mut self, lines: &[Statement]) -> Check<Type> {
        let base = self.locals.len();
        let mut t = UNKNOWN;
        for &line in lines {
            match line {
                Statement::Value(id) => t = self.expr(id)?,
                Statement::Binding { pattern, value } => {
                    let t = self.expr(value)?;
                    self.bind(pattern, t)?;
                }
                Statement::If {
                    condition,
                    early_return,
                    ..
                } => {
                    let before = self.locals.len();
                    self.condition(condition)?;
                    self.expr(early_return)?;
                    self.locals.truncate(before);
                }
                Statement::Else {
                    condition,
                    early_return,
                    ..
                } => {
                    self.expr(early_return)?;
                    self.condition(condition)?;
                }
            }
        }
        self.locals.truncate(base);
        Ok(t)
    }

    fn callback(&mut self, at: u32, n: u16, args: &[ExprId]) -> Check<Type> {
        if usize::from(n) != args.len() {
            return Err("wrong generic callback argument");
        }
        for (i, &arg) in args.iter().enumerate() {
            self.expect(arg, self.file.signatures[wide(at) + i])
                .map_err(|_| "wrong generic callback argument")?;
        }
        Ok(self.file.signatures[wide(at) + args.len()])
    }

    fn call(&mut self, f: ExprId, args: &[ExprId]) -> Check<Type> {
        let E::Name(n) = self.tree[self.tree.bare(f)].kind else {
            self.expr(f)?;
            return Ok(UNKNOWN);
        };
        let (t, def) = self.lookup(n);
        match t {
            Callback(at, n) => return self.callback(at, n, args),
            Variable(..) => return Err("expected a function"),
            _ => (),
        }
        let name = n.text(self.file.source);
        // Two sets can have a tag in common. The expected type will decide it.
        let mut tags = self.file.constructors.iter();
        let ctor = tags
            .position(|c| c.name == name)
            .filter(|_| !tags.any(|c| c.name == name));
        if def.is_some_and(|d| d.parameters() != args.len())
            || ctor.is_some_and(|j| self.file.constructors[j].fields.len() != args.len())
        {
            return Err("wrong number of arguments");
        }
        let args = &args[def.map_or(0, |d| d.parameters() - d.arity())..];
        let base = self.bindings.len();
        for (i, &e) in args.iter().enumerate() {
            let t = self.expr(e)?;
            let expected = if let Some(j) = ctor {
                Some(self.field(self.file.constructors[j].fields[i]))
            } else {
                def.and_then(|d| self.file.signature(d)).map(|s| s.args[i])
            };
            if let Some(p) = expected {
                self.fit(p, t, Some(base))?;
            } else if def.is_some_and(|d| d.signature == 0) {
                self.bindings.push(t);
            }
        }
        let result = self.output(ctor, def, base);
        self.bindings.truncate(base);
        result
    }

    fn output(&mut self, ctor: Option<usize>, def: Option<Def>, base: usize) -> Check<Type> {
        if let Some(j) = ctor {
            let ty = self.file.constructors[j].ty;
            self.bindings
                .resize(base + self.file.parameters(ty), UNKNOWN);
            let fields = &self.bindings[base..];
            return Ok(self.file.apply(ty, fields).unwrap_or(UNKNOWN));
        }
        if let Some(d) = def
            && d.signature == 0
            && let Some(i) = self.file.projection(d)
        {
            return Ok(self.bindings[base + i]);
        }
        if let Some(d) = def
            && let Some(sig) = self.file.signature(d)
        {
            let result = sig.result;
            let types = &self.bindings[base..];
            if let Some(bounds) = self.file.bounds(d) {
                for b in &bounds.members {
                    if let Some(&t) = types.get(b.variable) {
                        self.require(t, b.name)?;
                    }
                }
            }
            return Ok(self.file.substitute(result, types).unwrap_or(UNKNOWN));
        }
        Ok(UNKNOWN)
    }

    fn require(&self, t: Type, name: &str) -> Check<Type> {
        let Variable(i, false) = t else {
            return Ok(UNKNOWN);
        };
        self.file
            .bounds(self.def)
            .and_then(|b| {
                b.members
                    .iter()
                    .find(|m| m.variable == usize::from(i) && m.name == name)
            })
            .map(|m| m.result)
            .ok_or("the operation needs a constraint on the type variable")
    }

    fn binary(&mut self, left: ExprId, op: Op, right: ExprId) -> Check<Type> {
        let base = self.locals.len();
        let a = self.test(left)?;
        let b = match op {
            Op::And => self.test(right)?,
            Op::Or => {
                let names = self.locals.split_off(base);
                let b = self.test(right)?;
                self.locals
                    .extract_if(base.., |p| !names.iter().any(|q| p.0 == q.0))
                    .for_each(drop);
                b
            }
            _ => {
                self.locals.truncate(base);
                self.expr(right)?
            }
        };
        self.fit(a, b, None)?;
        let name = member(op);
        let result = self.require(a, name)?;
        Ok(if matches!(name, "equals" | "compare") {
            data(BOOL)
        } else if matches!(a, Variable(_, false)) {
            result
        } else {
            a
        })
    }
}

const fn member(op: Op) -> &'static str {
    match op {
        Op::Equal | Op::NotEqual => "equals",
        Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual => "compare",
        Op::Or => "or",
        Op::Xor => "xor",
        Op::And => "and",
        Op::ShiftLeft => "shift_left",
        Op::ShiftRight => "shift_right",
        Op::Add => "add",
        Op::Subtract => "sub",
        Op::Multiply => "mul",
        Op::Divide => "div",
        Op::Remainder => "mod",
    }
}

fn data(t: Ty) -> Type {
    t.try_into().map_or(UNKNOWN, Data)
}

#[test]
fn check_words_before_a_caller_supplies_the_type_or_callback() {
    for (signature, body, fits, large) in [
        ("a -> U8 where a.to_nat : a -> Nat", "0xff", "0xff", "0x100"),
        ("(U8 -> U8) -> U8", "x(15 * 17)", "15 * 17", "16 * 16"),
    ] {
        let text = format!("f : {signature}\nf(x) -> {body}\nmain!(h) -> h.exit!(0)");
        crate::verify::build("main.fn", &text).unwrap();
        assert!(crate::verify::build("main.fn", &text.replace(fits, large)).is_err());
    }
}
