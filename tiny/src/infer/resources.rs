//! Follow a file from the open call to its close, even in unused bodies.
//! An argument belongs to the caller until the function moves it. At every
//! return, a moved argument and every local file must be accounted for.
use super::{Error, GENERIC, Head, Infer, Known, Scoped, T, Term, wide};
use faun_syntax::ast::{
    self, ExprId, ExprKind as E, Item, Pattern as P, PatternId, Span, Statement, Tree,
};
use std::mem;

/// The types returned by the open methods of `Files`.
const FILES: &[&str] = &["InputFile", "OutputFile", "EditFile"];
pub(crate) fn resource(name: &str) -> bool {
    FILES.contains(&name)
}

#[derive(Clone, PartialEq, Eq, Default)]
enum Held<'a> {
    #[default]
    Plain,
    File,
    Files,
    List(Box<Self>),
    Result(Box<Self>),
    Parts(Vec<(&'a str, Self)>),
    Gone,
}
use Held::{File, Gone, Parts, Plain};

type Check<T = ()> = Result<T, &'static str>;

impl<'a> Held<'a> {
    fn parts(fields: Vec<(&'a str, Self)>) -> Self {
        if fields.iter().any(|f| f.1.live()) {
            Parts(fields)
        } else {
            Plain
        }
    }

    fn live(&self) -> bool {
        match self {
            Plain | Gone | Self::Files => false,
            Parts(fields) => fields.iter().any(|f| f.1.live()),
            _ => true,
        }
    }

    fn used(&self) -> bool {
        match self {
            Gone => true,
            Parts(fields) => fields.iter().any(|f| f.1.used()),
            _ => false,
        }
    }

    fn discard(&self) -> Check {
        if self.live() {
            Err("this file still needs to be closed")
        } else {
            Ok(())
        }
    }

    fn wrap(self, kind: fn(Box<Self>) -> Self) -> Self {
        if self.live() {
            kind(Box::new(self))
        } else {
            Plain
        }
    }

    fn join(&mut self, other: Self) -> Check {
        if *self == Plain {
            *self = other;
        } else if other.live() && *self != other {
            return Err("the branches return different files");
        }
        Ok(())
    }
}

/// The shapes that can carry files, and which arguments move into the call.
struct Contract<'a> {
    args: Vec<Held<'a>>,
    takes: Vec<bool>,
    result: Held<'a>,
}

impl<'a> Infer<'a> {
    fn held(&self, t: T, seen: &mut Vec<u32>) -> Held<'a> {
        let item = |x, seen: &mut Vec<u32>| self.held(x, seen);
        let args = self.terms.args(t);
        match self.terms.get(t) {
            Term::Apply(Head::Tuple, _) => {
                Held::parts(args.iter().map(|&t| ("", item(t, seen))).collect())
            }
            Term::Record(..) => Held::parts(
                self.terms
                    .row(t)
                    .0
                    .iter()
                    .map(|&(name, ts)| (name, item(self.terms[ts][0], seen)))
                    .collect(),
            ),
            Term::Apply(Head::Named(id), _) if !seen.contains(&id) => {
                let ty = &self.types[wide(id)];
                if ty.file.is_none() {
                    return match (ty.name, args) {
                        (name, _) if resource(name) => File,
                        ("Files", _) => Held::Files,
                        ("Result", [ok, ..]) => item(*ok, seen).wrap(Held::Result),
                        ("List", [x]) => item(*x, seen).wrap(Held::List),
                        _ => Plain,
                    };
                }
                seen.push(id);
                let mut fields = ty.constructors.iter().flat_map(|c| &c.1).chain(args);
                let held = if let Some(r) = ty.record {
                    item(r, seen)
                } else if fields.any(|&t| item(t, seen).live()) {
                    File
                } else {
                    Plain
                };
                seen.pop();
                held
            }
            _ => Plain,
        }
    }

    fn contract(&mut self, id: usize) -> Contract<'a> {
        let def = &self.defs[id];
        let (index, at) = self.indexed(id);
        let mut args = vec![Plain; index.functions()[at].arity()];
        let file = def.file;
        let result = def.signature.map_or(Plain, |signature| {
            let mut scope = self.scope_of(file, GENERIC);
            let tree = scope.tree;
            let mut shape = |t| {
                self.written(&mut scope, t)
                    .map_or(Plain, |t| self.held(t, &mut vec![]))
            };
            for (arg, &ty) in args.iter_mut().zip(&tree[signature.ty.parameters]) {
                *arg = shape(ty);
            }
            shape(signature.ty.result)
        });
        Contract {
            takes: vec![false; args.len()],
            args,
            result,
        }
    }

    pub(super) fn resources(&mut self) -> Result<(), Error> {
        let mut calls: Vec<_> = (0..self.defs.len()).map(|id| self.contract(id)).collect();
        // A call can move a file on another function's behalf. Repeat only
        // while a caller or a callee learns of such a transfer.
        loop {
            let mut changed = false;
            let mut first = None;
            for (id, def) in self.defs.iter().enumerate() {
                let scope = &self.files[def.file];
                let module = scope.file.body(def.at);
                let mut walk = Walk {
                    scope,
                    tree: &module.tree,
                    id,
                    calls: &mut calls,
                    changed: &mut changed,
                    locals: vec![],
                    frozen: 0,
                    pending: false,
                    at: Span::default(),
                };
                for item in &module.items {
                    if let Item::Clause(c) = item
                        && let Err(e) = walk.clause(*c)
                    {
                        first.get_or_insert((def.file, walk.at, e));
                    }
                }
            }
            if !changed {
                return first.map_or(Ok(()), |(file, span, e)| Err((file, span, e.to_owned())));
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Local<'a> {
    name: &'a str,
    held: Held<'a>,
    param: Option<usize>,
}

struct Walk<'b, 'a> {
    scope: &'b Scoped<'a>,
    tree: &'a Tree,
    id: usize,
    calls: &'b mut [Contract<'a>],
    changed: &'b mut bool,
    locals: Vec<Local<'a>>,
    /// A lambda can borrow the names before this point.
    frozen: usize,
    /// A file already passed to a call or constructor still being evaluated.
    pending: bool,
    at: Span,
}

impl<'a> Walk<'_, 'a> {
    fn clause(&mut self, c: ast::Clause) -> Check {
        for branch in self.tree.branches(c.results) {
            self.at = c.span;
            self.frozen = 0;
            self.pending = false;
            self.locals.clear();
            for (i, &p) in self.tree[c.patterns].iter().enumerate() {
                let arg = self.calls[self.id].args.get(i).cloned().unwrap_or_default();
                self.bind(p, arg, Some(i))?;
            }
            if let Some(g) = branch.guard {
                self.expr(g)?.discard()?;
            }
            let result = self.expr(branch.result)?;
            let saved = &mut self.calls[self.id].result;
            *self.changed |= result != Plain && *saved == Plain;
            saved.join(result)?;
            self.finish()?;
        }
        Ok(())
    }

    fn finish(&self) -> Check {
        if self.pending {
            return Err("returning here would leave an earlier file argument open");
        }
        for local in &self.locals[self.frozen..] {
            if local.param.is_none_or(|i| self.calls[self.id].takes[i]) {
                local.held.discard()?;
            }
        }
        Ok(())
    }

    fn bind(&mut self, p: PatternId, held: Held<'a>, param: Option<usize>) -> Check {
        let t = self.tree;
        let p = t[t.bare_pattern(p)];
        self.at = p.span();
        match (p, held) {
            (P::Bind(_) | P::Wild(_), held) => {
                let name = p.span().text(self.scope.source);
                self.locals.push(Local { name, held, param });
            }
            (_, Plain | Held::Files) => {}
            (P::Constructor { name, fields, .. }, Held::Result(ok)) => {
                if name.text(self.scope.source) == "Ok" {
                    self.bind(*t[fields].first().ok_or("missing file")?, *ok, param)?;
                }
            }
            (P::Tuple { members, .. }, Parts(parts)) => {
                return t[members]
                    .iter()
                    .zip(parts)
                    .try_for_each(|(&p, (_, h))| self.bind(p, h, param));
            }
            (P::List { elements, rest, .. }, Held::List(item)) => {
                for &p in &t[elements] {
                    self.bind(p, (*item).clone(), param)?;
                }
                if let Some(p) = rest {
                    self.bind(p, Held::List(item), param)?;
                }
            }
            (P::Record { fields, .. }, Parts(mut parts)) => {
                for field in &t[fields] {
                    let name = field.name.text(self.scope.source);
                    if let Some(f) = parts.iter_mut().find(|f| f.0 == name) {
                        self.bind(field.pattern, mem::take(&mut f.1), param)?;
                    }
                }
                Held::parts(parts).discard()?;
            }
            _ => return Err("this pattern cannot take a file apart"),
        }
        Ok(())
    }

    fn read(&mut self, id: ExprId, take: bool) -> Check<Held<'a>> {
        let t = self.tree;
        let mut path = vec![];
        let mut root = id;
        while let E::Member(x, name) = t[t.bare(root)].kind {
            path.push(name.text(self.scope.source));
            root = x;
        }

        if let E::Name(name) = t[t.bare(root)].kind {
            let name = name.text(self.scope.source);
            let local = self.locals.iter().rposition(|l| l.name == name);
            if path.first() == Some(&"files") && local.is_none_or(|i| self.locals[i].held == Plain)
            {
                return Ok(Held::Files);
            }
            let Some(i) = local else {
                return Ok(Plain);
            };
            return self.place(i, path, take);
        }
        let pending = self.pending;
        let val = self.value(root)?;
        self.pending = pending;
        if !path.is_empty() || !take {
            val.discard()?;
        }
        Ok(val)
    }

    fn place(&mut self, i: usize, path: Vec<&str>, take: bool) -> Check<Held<'a>> {
        let local = &mut self.locals[i];
        let mut place = &mut local.held;
        for field in path.into_iter().rev() {
            if let Parts(parts) = place {
                let Some(f) = parts.iter_mut().find(|f| f.0 == field) else {
                    return Ok(Plain);
                };
                place = &mut f.1;
            }
        }
        if place.used() {
            return Err("this file has already been closed or moved");
        }
        if !take || !place.live() {
            return Ok(place.clone());
        }
        if i < self.frozen {
            return Err("a lambda can only borrow this file");
        }
        if let Some(p) = local.param {
            *self.changed |= !mem::replace(&mut self.calls[self.id].takes[p], true);
        }
        Ok(mem::replace(place, Gone))
    }

    fn expr(&mut self, id: ExprId) -> Check<Held<'a>> {
        self.at = self.tree[id].span;
        self.read(id, true)
    }

    fn part(&mut self, id: ExprId) -> Check<Held<'a>> {
        let h = self.expr(id)?;
        self.pending |= h.live();
        Ok(h)
    }

    fn value(&mut self, id: ExprId) -> Check<Held<'a>> {
        let t = self.tree;
        match t[t.bare(id)].kind {
            E::Block(lines) => self.lines(&t[lines]),
            E::Try(x) => {
                let h = self.expr(x)?;
                self.finish()?;
                if let Held::Result(ok) = h {
                    Ok(*ok)
                } else {
                    h.discard()?;
                    Ok(Plain)
                }
            }
            E::Call(head, args) => {
                let name = match t[t.bare(head)].kind {
                    E::Name(n) | E::Member(_, n) => n.text(self.scope.source),
                    _ => "",
                };
                self.call(name, &t[args])
            }
            E::Method {
                receiver,
                name,
                arguments,
            } => {
                let mut args = vec![receiver];
                args.extend_from_slice(&t[arguments]);
                self.call(name.text(self.scope.source), &args)
            }
            E::Lambda(_, body) | E::Section(body) => self.lambda(None, body),
            E::If { condition, yes, no } => self.branch(condition, yes, no),
            E::Match(x, arms) => self.arms(x, &t[arms]),
            _ => self.construct(id),
        }
    }

    fn construct(&mut self, id: ExprId) -> Check<Held<'a>> {
        let t = self.tree;
        match t[t.bare(id)].kind {
            E::List(xs, rest) => {
                let mut item = Plain;
                for &x in &t[xs] {
                    item.join(self.part(x)?)?;
                }
                let mut list = item.wrap(Held::List);
                if let Some(rest) = rest {
                    list.join(self.expr(rest)?)?;
                }
                Ok(list)
            }
            E::Tuple(xs) => Ok(Held::parts(
                t[xs]
                    .iter()
                    .map(|&x| Ok(("", self.part(x)?)))
                    .collect::<Check<_>>()?,
            )),
            E::Record(fields) => Ok(Held::parts(
                t[fields]
                    .iter()
                    .map(|f| Ok((t[f.path][0].text(self.scope.source), self.part(f.value)?)))
                    .collect::<Check<_>>()?,
            )),
            _ => {
                t.try_for_each_child(id, |x| self.expr(x)?.discard())?;
                Ok(Plain)
            }
        }
    }

    fn lines(&mut self, lines: &[Statement]) -> Check<Held<'a>> {
        let mut last = Plain;
        for &line in lines {
            last.discard()?;
            last = Plain;
            match line {
                Statement::Binding { pattern, value } => {
                    let v = self.expr(value)?;
                    self.bind(pattern, v, None)?;
                }
                Statement::Value(x) => last = self.expr(x)?,
                Statement::Else {
                    condition,
                    early_return,
                    ..
                } => {
                    let base = self.locals.clone();
                    self.test(condition)?;
                    let yes = mem::replace(&mut self.locals, base);
                    self.failure(condition)?;
                    self.expr(early_return)?;
                    self.finish()?;
                    self.locals = yes;
                }
                Statement::If {
                    condition,
                    early_return,
                    ..
                } => {
                    let base = self.locals.clone();
                    self.test(condition)?;
                    self.expr(early_return)?;
                    self.finish()?;
                    self.locals = base;
                    self.failure(condition)?;
                }
            }
        }
        Ok(last)
    }

    fn test(&mut self, id: ExprId) -> Check {
        if let E::Is(x, p) = self.tree[self.tree.bare(id)].kind {
            let h = self.expr(x)?;
            self.bind(p, h, None)
        } else {
            self.expr(id)?.discard()
        }
    }

    fn failure(&mut self, id: ExprId) -> Check {
        if let E::Is(x, p) = self.tree[self.tree.bare(id)].kind {
            let h = self.expr(x)?;
            let t = self.tree;
            if matches!(h, Held::Result(_))
                && let P::Constructor { name, fields, .. } = t[t.bare_pattern(p)]
                && name.text(self.scope.source) == "Ok"
                && let [only] = t[fields]
                && matches!(t[only], P::Bind(_) | P::Wild(_))
            {
                return Ok(());
            }
            h.discard()
        } else {
            self.expr(id)?.discard()
        }
    }

    fn trim(&mut self, base: usize) -> Check {
        for local in self.locals.drain(base..) {
            local.held.discard()?;
        }
        Ok(())
    }

    fn branch(&mut self, c: ExprId, y: ExprId, n: ExprId) -> Check<Held<'a>> {
        let base = self.locals.clone();
        self.test(c)?;
        let mut value = self.expr(y)?;
        self.trim(base.len())?;
        let yes = mem::replace(&mut self.locals, base);
        self.failure(c)?;
        value.join(self.expr(n)?)?;
        self.trim(yes.len())?;
        if yes != self.locals {
            return Err("the two branches must agree on closing the file");
        }
        Ok(value)
    }

    fn arms(&mut self, x: ExprId, arms: &[ast::Arm]) -> Check<Held<'a>> {
        let h = self.expr(x)?;
        let base = self.locals.clone();
        let mut end = None;
        let mut value = Plain;
        for arm in arms {
            for b in self.tree.branches(arm.results) {
                self.locals.clone_from(&base);
                self.bind(arm.pattern, h.clone(), None)?;
                if let Some(g) = b.guard {
                    self.expr(g)?.discard()?;
                }
                value.join(self.expr(b.result)?)?;
                self.trim(base.len())?;
                if *end.get_or_insert_with(|| self.locals.clone()) != self.locals {
                    return Err("the arms must agree on closing the file");
                }
            }
        }
        Ok(value)
    }

    fn lambda(&mut self, lent: Option<PatternId>, body: ExprId) -> Check<Held<'a>> {
        let base = self.locals.len();
        if let Some(p) = lent {
            self.bind(p, File, None)?;
        }
        let frozen = mem::replace(&mut self.frozen, self.locals.len());
        self.pending = false;
        self.expr(body)?.discard()?;
        self.trim(self.frozen)?;
        self.frozen = frozen;
        self.locals.truncate(base);
        Ok(Plain)
    }

    fn call(&mut self, name: &str, args: &[ExprId]) -> Check<Held<'a>> {
        if let Some(Known::Def(id)) = self.scope.names.get(name) {
            return self.user(*id, args);
        }
        match (name, args) {
            ("Ok", [x]) => Ok(self.expr(*x)?.wrap(Held::Result)),
            ("close!" | "release!", [x]) => {
                self.expr(*x)?;
                Ok(Plain)
            }
            ("close_after!", [x, f]) => self.close_after(*x, *f),
            ("append" | "prepend" | "concat" | "reverse", [x, rest @ ..]) => {
                let mut result = self.part(*x)?;
                for &y in rest {
                    let item = self.expr(y)?;
                    result.join(if name == "concat" {
                        item
                    } else {
                        item.wrap(Held::List)
                    })?;
                }
                Ok(result)
            }
            _ => self.library(name, args),
        }
    }

    fn close_after(&mut self, x: ExprId, f: ExprId) -> Check<Held<'a>> {
        let held = self.expr(x)?;
        if let E::Lambda(params, body) = self.tree[self.tree.bare(f)].kind
            && let [p] = self.tree[params]
        {
            return self.lambda(held.live().then_some(p), body);
        }
        if held.live()
            && let E::Section(body) = self.tree[self.tree.bare(f)].kind
        {
            self.locals.push(Local {
                name: ".",
                held,
                param: None,
            });
            self.lambda(None, body)?;
            self.locals.pop();
            return Ok(Plain);
        }
        if let E::Name(n) = self.tree[f].kind
            && let Some(Known::Def(id)) = self.scope.names.get(n.text(self.scope.source))
            && self.calls[*id].takes.first() == Some(&true)
        {
            return Err("close_after! only lends its file");
        }
        self.expr(f)?.discard()?;
        Ok(Plain)
    }

    fn library(&mut self, name: &str, args: &[ExprId]) -> Check<Held<'a>> {
        let mut answer = Plain;
        for (i, &x) in args.iter().enumerate() {
            let borrows = i == 0
                && (matches!(name, "size" | "is_empty")
                    || FILES
                        .iter()
                        .any(|owner| crate::standard::lookup(owner, name).is_some()));
            let held = self.read(x, !borrows)?;
            if !borrows {
                held.discard()?;
            }
            if i == 0
                && matches!(held, Held::Files)
                && matches!(name, "open!" | "open_output!" | "open_edit!")
            {
                answer = Held::Result(Box::new(File));
            }
        }
        Ok(answer)
    }

    fn user(&mut self, id: usize, args: &[ExprId]) -> Check<Held<'a>> {
        for (i, &x) in args.iter().enumerate() {
            let take = self.calls[id].takes.get(i).copied().unwrap_or(false);
            let h = if take {
                self.part(x)?
            } else {
                self.read(x, false)?
            };
            if h.live() || matches!(h, Held::Files) {
                let Some(param) = self.calls[id].args.get_mut(i) else {
                    return Err("unexpected file argument");
                };
                if *param == Plain {
                    *param = h;
                    *self.changed = true;
                } else if *param != h {
                    return Err("this parameter takes files of another shape");
                }
            }
        }
        Ok(self.calls[id].result.clone())
    }
}
