//! Lower the production syntax tree directly to the tiny compiler's resolved
//! expressions. Every call determines the data types and the callback targets
//! of one instance. Only data arguments reach the machine calling convention.
mod data;
mod reduce;
mod signature;
mod tree;

use super::check::{BOOL, DATA, INT, ITEMS, RANGE, Types};
use super::{Bin, Expr, Fun, Module};
use data::Data;
use faun_syntax::ast::{self, BinaryOp as Op, ExprId, ExprKind as E, Imported, Item, Pattern};
use std::{collections::HashMap, fs, path::Path};

type Result<T> = std::result::Result<T, String>;
type Def = (usize, usize); // file and item
type Value = (usize, usize); // expression and type

pub(super) struct File {
    source: String,
    ast: ast::Module,
    imports: HashMap<String, usize>,
}

pub(super) fn load(path: &str, source: String) -> Result<Vec<File>> {
    let root = Path::new(path);
    let mut paths = vec![root.to_owned()];
    let mut files = vec![];
    let mut first = Some(source);
    while files.len() < paths.len() {
        let path = &paths[files.len()];
        let source = match first.take() {
            Some(text) => text,
            None => fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?,
        };
        let ast = faun_syntax::parse(&source).map_err(|errors| {
            let error = &errors[0];
            let pos = error.span.start;
            format!("{} at byte {pos}: {}", path.display(), error.message.text)
        })?;
        let mut imports = HashMap::new();
        for item in &ast.items {
            if let Item::Import(import) = item {
                let [name] = ast.tree[import.path] else {
                    return Err("expected a sibling import".into());
                };
                let name = name.text(&source);
                let path = root.with_file_name(format!("{name}.fn"));
                let index = paths.iter().position(|p| *p == path).unwrap_or_else(|| {
                    paths.push(path);
                    paths.len() - 1
                });
                imports.insert(name.to_owned(), index);
            }
        }
        files.push(File {
            source,
            ast,
            imports,
        });
    }
    Ok(files)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arg {
    Data(usize),
    Callback(Def),
}

// A completed specialization can tell the caller how long its list is,
// even after its expression tree has been released.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Length {
    Exact(usize),
    Parameter(usize),
}

type Scope<'a> = rustc_hash::FxHashMap<&'a str, Def>;

// Most functions have just one instance. Look only at the other signatures
// of this definition, using the same indices as the output functions.
struct Instance {
    args: Vec<Arg>,
    result: usize,
    length: Option<Length>,
    fact: Option<tree::Fact>,
    previous: Option<usize>,
}

type Sink<'s> = &'s mut dyn FnMut(usize, &Module<'_>, &Fun<'_>);

struct Front<'a, 's> {
    data: Option<Data<'a>>,
    fuse: bool,
    folds: reduce::Folds,
    sink: Option<Sink<'s>>,
    files: &'a [File],
    names: Vec<Scope<'a>>,
    heads: Vec<Vec<Option<usize>>>,
    instances: Vec<Instance>,
    types: Types,
    pending: Vec<(Def, usize)>,
    nesting: usize,
    out: Module<'a>,
}

pub(super) fn check<'a>(files: &'a [File], sink: Option<Sink<'_>>) -> Result<Module<'a>> {
    let mut data = None;
    let mut names = vec![Scope::default(); files.len()];
    let mut exports = vec![Scope::default(); files.len()];
    for (m, file) in files.iter().enumerate() {
        file.declare(m, &mut data, &mut names[m], &mut exports[m])?;
    }
    for (file, scope) in files.iter().zip(&mut names) {
        file.link(scope, &exports)?;
    }
    let main = *names[0]
        .get("main!")
        .filter(|(m, _)| *m == 0)
        .ok_or("missing main!")?;
    let mut front = Front {
        folds: reduce::Folds::default(),
        fuse: data.is_some() && std::env::var_os("TINY_MATERIALIZE").is_none(),
        data,
        sink,
        files,
        names,
        heads: files
            .iter()
            .map(|file| vec![None; file.ast.items.len()])
            .collect(),
        instances: Vec::with_capacity(files[0].ast.items.len()),
        types: Types::new(),
        pending: vec![],
        nesting: 0,
        out: Module::default(),
    };
    let (_, ty) = front.instance(main, vec![])?;
    front.types.unify(ty, INT)?;
    while let Some((def, id)) = front.pending.pop() {
        front.compile(def, id)?;
    }
    Ok(front.out)
}

struct Frame<'a, 's> {
    file: usize,
    params: &'a [&'s str],
    element: Option<&'s str>,
    instance: usize,
}

impl<'a> Front<'a, '_> {
    fn instance(&mut self, (file, item): Def, args: Vec<Arg>) -> Result<Value> {
        let head = &mut self.heads[file][item];
        let mut next = *head;
        while let Some(id) = next {
            let old = &self.instances[id];
            if old.args == args {
                return Ok((id, old.result));
            }
            next = old.previous;
        }
        // Register the result variable before a recursive call can ask for it.
        let id = self.instances.len();
        self.instances.push(Instance {
            args,
            result: self.types.fresh(0),
            length: None,
            fact: None,
            previous: head.replace(id),
        });
        self.schedule((file, item), id)?;
        Ok((id, self.instances[id].result))
    }

    fn schedule(&mut self, (m, i): Def, id: usize) -> Result<()> {
        let file = &self.files[m];
        let Item::Clause(c) = file.ast.items[i] else {
            unreachable!()
        };
        let name = c.name.text(&file.source);
        let arity = self.instances[id].args.len() + usize::from(id == 0);
        if c.patterns.len() != arity || (id != 0 && name.ends_with('!')) {
            return Err(format!("invalid call to {name}"));
        }
        if self.sink.is_none() {
            self.out.funs.push(Fun::default());
        }
        self.constrain(m, i, id)?;
        // A declared scalar return type lets us finish the caller without
        // recursing through an entire chain of calls. Tree consumers still
        // need the callee's structural summary before we emit the caller.
        if self.data.is_none()
            && self.nesting >= 32
            && self.types.root(self.instances[id].result) <= BOOL
        {
            self.pending.push(((m, i), id));
            return Ok(());
        }
        self.compile((m, i), id)
    }

    fn compile(&mut self, (m, i): Def, id: usize) -> Result<()> {
        let ty = self.instances[id].result;
        let file = &self.files[m];
        let Item::Clause(c) = file.ast.items[i] else {
            unreachable!()
        };
        let name = c.name.text(&file.source);
        let start = self.out.exprs.len();
        let (mut params, mut body) = self.clauses(m, i, id, c)?;
        if id == 0 && self.fuse {
            body = self.reduce(body).unwrap_or(body);
        }
        // Parameters with known targets generate direct calls. Erase those parameters.
        let mut kinds = self.instances[id].args.iter();
        params.retain(|_| matches!(kinds.next(), Some(Arg::Data(_))));
        if self.types.root(ty) == ITEMS {
            self.instances[id].length = self.length(body);
        }

        let owned = self.owned(id)?;
        if self.fuse {
            self.summarize(id, body, owned, params.len());
            self.share(id, body);
        }
        self.finish(
            id,
            start,
            Fun {
                name,
                owned,
                params,
                body,
            },
        );
        Ok(())
    }

    fn finish(&mut self, id: usize, start: usize, fun: Fun<'a>) {
        if let Some(send) = &mut self.sink {
            send(id, &self.out, &fun);
            self.out.exprs.truncate(start);
        } else {
            self.out.funs[id] = fun;
        }
    }

    fn length(&self, value: usize) -> Option<Length> {
        match &self.out.exprs[value] {
            Expr::Literal(values) => Some(Length::Exact(values.len())),
            Expr::Param(i) => Some(Length::Parameter(*i)),
            Expr::If(_, yes, no) => {
                let left = self.length(*yes)?;
                (self.length(*no) == Some(left)).then_some(left)
            }
            Expr::Resolved(fun, args) => match self.instances[*fun].length? {
                Length::Parameter(i) => self.length(args[i]),
                exact @ Length::Exact(_) => Some(exact),
            },
            _ => None,
        }
    }

    fn body(&mut self, frame: &Frame<'_, 'a>, results: ast::Results, ty: usize) -> Result<usize> {
        let file = &self.files[frame.file];
        let tree = &file.ast.tree;
        if results.guarded.len() > 128 {
            return Err("too many guards".into());
        }
        let mut body = results.otherwise.ok_or("missing else")?;
        if frame.instance == 0 {
            if !results.guarded.is_empty() {
                return Err("guarded entry".into());
            }
            body = file.exit(body, frame.params[0])?;
        }
        let (mut value, ret) = self.expr(frame, body)?;
        self.types.unify(ty, ret)?;
        for guard in tree[results.guarded].iter().rev() {
            let (test, t) = self.expr(frame, guard.condition)?;
            self.types.unify(t, BOOL)?;
            let (yes, t) = self.expr(frame, guard.result)?;
            self.types.unify(t, ty)?;
            value = self.add(Expr::If(test, yes, value));
        }
        Ok(value)
    }

    fn add(&mut self, e: Expr<'a>) -> usize {
        self.out.exprs.push(e);
        self.out.exprs.len() - 1
    }

    fn binding(&self, f: &Frame<'_, 'a>, name: &str) -> Option<Arg> {
        if f.element == Some(name) {
            return None;
        }
        if let Some(i) = f.params.iter().position(|p| *p == name) {
            return self.instances[f.instance].args.get(i).copied();
        }
        self.names[f.file].get(name).copied().map(Arg::Callback)
    }

    fn expr(&mut self, f: &Frame<'_, 'a>, id: ExprId) -> Result<Value> {
        if self.nesting >= 256 {
            return Err("expression too deep".into());
        }
        self.nesting += 1;
        let file = &self.files[f.file];
        let tree = &file.ast.tree;
        let text = &file.source;
        let id = tree.bare(id);
        let (expr, ty) = match tree[id].kind {
            E::Number(_) | E::Unary(ast::UnaryOp::Negate, _) => (Expr::Num(file.integer(id)?), INT),
            E::List(items, None) => {
                let data = tree[items]
                    .iter()
                    .map(|&item| file.integer(item))
                    .collect::<Result<_>>()?;
                (Expr::Literal(data), ITEMS)
            }
            E::Name(n) => self.variable(f, n.text(text))?,
            E::Method { .. } => self.method(f, id)?,
            E::If { condition, yes, no } => {
                let (predicate, t) = self.expr(f, condition)?;
                self.types.unify(t, BOOL)?;
                let (left, left_ty) = self.expr(f, yes)?;
                let (right, right_ty) = self.expr(f, no)?;
                self.types.unify(left_ty, right_ty)?;
                (Expr::If(predicate, left, right), left_ty)
            }
            E::Binary { op, left, right } => self.binary(f, op, left, right)?,
            E::Call(head, arguments) => self.call(f, head, &tree[arguments])?,
            _ => {
                return Err(format!(
                    "unsupported expression: {}",
                    tree[id].span.text(text)
                ));
            }
        };
        self.nesting -= 1;
        Ok((self.add(expr), ty))
    }

    // A range is represented by its bound. Intermediate lists stay in the
    // syntax tree until the selected lowering processes the consumer.
    fn method(&mut self, f: &Frame<'_, 'a>, id: ExprId) -> Result<(Expr<'a>, usize)> {
        let file = &self.files[f.file];
        if f.instance == 0 && file.argc(id, f.params[0]) {
            return Ok((Expr::Argc(f.params[0]), INT));
        }
        if let Some(&[limit]) = file.method(id, "List", "range") {
            let (bound, ty) = self.expr(f, limit)?;
            self.types.unify(ty, INT)?;
            return Ok((Expr::Range(bound), RANGE));
        }
        let E::Method {
            receiver,
            name,
            arguments,
        } = file.ast.tree[id].kind
        else {
            unreachable!()
        };
        if name.text(&file.source) != "sum" || !arguments.is_empty() || f.element.is_some() {
            return Err("expected a list pipeline ending in sum()".into());
        }
        let input = self.sequence(f, receiver, 0)?;
        Ok((Expr::Sum(input), INT))
    }

    fn sequence(&mut self, f: &Frame<'_, 'a>, id: ExprId, depth: usize) -> Result<usize> {
        let file = &self.files[f.file];
        let tree = &file.ast.tree;
        if depth >= 128 {
            return Err("too many list operations".into());
        }
        if let E::Method {
            receiver,
            name,
            arguments,
        } = tree[tree.bare(id)].kind
            && let op @ ("map" | "keep_if" | "filter") = name.text(&file.source)
        {
            let input = self.sequence(f, receiver, depth + 1)?;
            let [callback] = tree[arguments] else {
                return Err("expected one callback".into());
            };
            let (body, ty) = self.callback(f, callback)?;
            let step = if op == "map" {
                self.types.unify(ty, INT)?;
                Expr::Map(input, body)
            } else {
                self.types.unify(ty, BOOL)?;
                Expr::Filter(input, body)
            };
            return Ok(self.add(step));
        }
        let (input, ty) = self.expr(f, id)?;
        if self.types.root(ty) == ITEMS {
            let length = match self.length(input) {
                Some(Length::Exact(n)) => Some(n),
                _ => None,
            };
            return Ok(self.add(Expr::Items(input, length)));
        }
        self.types.unify(ty, RANGE)?;
        Ok(match self.out.exprs[input] {
            Expr::Param(_) | Expr::Range(_) => input,
            _ => self.add(Expr::Range(input)),
        })
    }

    fn callback(&mut self, f: &Frame<'_, 'a>, id: ExprId) -> Result<Value> {
        let file = &self.files[f.file];
        let tree = &file.ast.tree;
        match tree[tree.bare(id)].kind {
            E::Lambda(params, body) => {
                let [param] = tree[params] else {
                    return Err("expected a unary lambda".into());
                };
                let Pattern::Bind(n) = tree[param] else {
                    return Err("expected an element name".into());
                };
                let inner = Frame {
                    element: Some(n.text(&file.source)),
                    ..*f
                };
                self.expr(&inner, body)
            }
            E::Name(n) if let Some(Arg::Callback(def)) = self.binding(f, n.text(&file.source)) => {
                let (target, ty) = self.instance(def, vec![Arg::Data(INT)])?;
                let value = self.add(Expr::Element);
                Ok((self.add(Expr::Resolved(target, vec![value])), ty))
            }
            _ => Err("expected a unary callback".into()),
        }
    }

    fn variable(&mut self, f: &Frame<'_, 'a>, name: &str) -> Result<(Expr<'a>, usize)> {
        if f.element == Some(name) {
            return Ok((Expr::Element, INT));
        }
        if matches!(name, "True" | "False") {
            return Ok((Expr::Bool(name == "True"), BOOL));
        }
        if self.local_data(f.file).is_some_and(|d| name == d.empty) {
            return Ok((Expr::Empty, DATA));
        }
        let args = &self.instances[f.instance].args;
        let i = f
            .params
            .iter()
            .position(|p| *p == name)
            .ok_or_else(|| format!("expected a value, found {name}"))?;
        let value = match args.get(i) {
            Some(Arg::Data(ty)) => {
                let index = args[..i]
                    .iter()
                    .filter(|a| matches!(a, Arg::Data(_)))
                    .count();
                (Expr::Param(index), *ty)
            }
            None if f.instance != 0 => {
                let field = i - args.len();
                (
                    Expr::Field(field),
                    self.local_data(f.file).unwrap().field(field),
                )
            }
            _ => return Err(format!("expected a value, found {name}")),
        };
        if f.element.is_some() && self.data.is_some() && self.types.root(value.1) >= DATA {
            return Err("cannot capture an owned value in a list callback".into());
        }
        Ok(value)
    }

    fn binary(
        &mut self,
        f: &Frame<'_, 'a>,
        op: Op,
        left: ExprId,
        right: ExprId,
    ) -> Result<(Expr<'a>, usize)> {
        let (a, lhs) = self.expr(f, left)?;
        let (b, rhs) = self.expr(f, right)?;
        if matches!(op, Op::And | Op::Or) {
            self.types.unify(lhs, BOOL)?;
            self.types.unify(rhs, BOOL)?;
            let fallback = self.add(Expr::Bool(op == Op::Or));
            let expr = if op == Op::Or {
                Expr::If(a, fallback, b)
            } else {
                Expr::If(a, b, fallback)
            };
            return Ok((expr, BOOL));
        }
        let op = match op {
            Op::Add => Bin::Add,
            Op::Subtract => Bin::Sub,
            Op::Multiply => Bin::Mul,
            Op::Less => Bin::Lt,
            Op::Greater => Bin::Gt,
            Op::LessEqual => Bin::Le,
            Op::GreaterEqual => Bin::Ge,
            Op::Equal => Bin::Eq,
            Op::NotEqual => Bin::Ne,
            _ => return Err("unsupported operator".into()),
        };
        let ty = self.types.binary(op, lhs, rhs)?;
        if self.data.is_some() && self.types.root(lhs) > BOOL {
            return Err("comparison requires known scalar types".into());
        }
        Ok((Expr::Binary(op, a, b), ty))
    }

    fn call(
        &mut self,
        f: &Frame<'_, 'a>,
        head: ExprId,
        arguments: &[ExprId],
    ) -> Result<(Expr<'a>, usize)> {
        let file = &self.files[f.file];
        let tree = &file.ast.tree;
        let E::Name(n) = tree[tree.bare(head)].kind else {
            return Err("expected named callee".into());
        };
        let name = n.text(&file.source);
        if let Some(data) = self.local_data(f.file)
            && name == data.node
        {
            if arguments.len() != usize::from(data.fields) {
                return Err(format!("wrong number of fields in {name}"));
            }
            let mut fields = Vec::with_capacity(arguments.len());
            for (index, &arg) in arguments.iter().enumerate() {
                let (value, ty) = self.expr(f, arg)?;
                self.types.unify(ty, data.field(index))?;
                fields.push(value);
            }
            return Ok((Expr::Node(fields, data.mask), DATA));
        }
        self.function(f, name, arguments)
    }

    fn function(
        &mut self,
        f: &Frame<'_, 'a>,
        name: &str,
        arguments: &[ExprId],
    ) -> Result<(Expr<'a>, usize)> {
        let file = &self.files[f.file];
        let tree = &file.ast.tree;
        let Some(Arg::Callback(def)) = self.binding(f, name) else {
            return Err(format!("unknown function {name}"));
        };
        let mut args = Vec::with_capacity(arguments.len());
        let mut values = Vec::with_capacity(arguments.len());
        for &arg in arguments {
            if let E::Name(n) = tree[tree.bare(arg)].kind
                && let Some(callback @ Arg::Callback(_)) = self.binding(f, n.text(&file.source))
            {
                args.push(callback);
            } else {
                let (value, ty) = self.expr(f, arg)?;
                values.push(value);
                args.push(Arg::Data(self.types.root(ty)));
            }
        }
        let (target, ty) = self.instance(def, args)?;
        let fused = if self.fuse && f.element.is_none() {
            self.fuse(target, &values)
        } else {
            None
        };
        let expr = fused.unwrap_or(Expr::Resolved(target, values));
        Ok((expr, ty))
    }
}

impl File {
    fn integer(&self, id: ExprId) -> Result<i64> {
        let e = &self.ast.tree[self.ast.tree.bare(id)];
        e.span
            .text(&self.source)
            .parse()
            .map_err(|_| "expected a decimal integer literal".into())
    }

    fn argc(&self, id: ExprId, host: &str) -> bool {
        let E::Method {
            receiver,
            name,
            arguments,
        } = self.ast.tree[id].kind
        else {
            return false;
        };
        name.text(&self.source) == "size"
            && arguments.is_empty()
            && self
                .method(receiver, host, "args!")
                .is_some_and(<[_]>::is_empty)
    }

    fn parameters<'a>(
        &'a self,
        patterns: &[ast::PatternId],
        params: &mut Vec<&'a str>,
    ) -> Result<()> {
        for &p in patterns {
            let name = match self.ast.tree[self.ast.tree.bare_pattern(p)] {
                Pattern::Bind(param) => param.text(&self.source),
                Pattern::Wild(_) => "",
                _ => return Err("expected a named parameter or wildcard".into()),
            };
            if !name.is_empty() && params.contains(&name) {
                return Err(format!("duplicate parameter {name}"));
            }
            params.push(name);
        }
        Ok(())
    }

    fn method(&self, id: ExprId, host: &str, method: &str) -> Option<&[ExprId]> {
        let tree = &self.ast.tree;
        let E::Method {
            receiver,
            name,
            arguments,
        } = tree[tree.bare(id)].kind
        else {
            return None;
        };
        let E::Name(n) = tree[tree.bare(receiver)].kind else {
            return None;
        };
        (n.text(&self.source) == host && name.text(&self.source) == method)
            .then_some(&tree[arguments])
    }

    fn exit(&self, id: ExprId, host: &str) -> Result<ExprId> {
        let Some(&[value]) = self.method(id, host, "exit!") else {
            return Err("expected host.exit!(byte)".into());
        };
        if let Some(&[arg]) = self.method(value, "U8", "wrap") {
            return Ok(arg);
        }
        if let E::Number(n) = self.ast.tree[value].kind
            && n.text(&self.source).parse::<u8>().is_ok()
        {
            return Ok(value);
        }
        Err("expected a byte or U8.wrap(number)".into())
    }

    fn starts_case(&self, index: usize) -> bool {
        let tree = &self.ast.tree;
        let Item::Clause(c) = self.ast.items[index] else {
            return false;
        };
        tree[c.patterns]
            .first()
            .is_some_and(|&p| matches!(tree[tree.bare_pattern(p)], Pattern::Constructor { .. }))
    }

    fn declare<'a>(
        &'a self,
        m: usize,
        data: &mut Option<Data<'a>>,
        names: &mut Scope<'a>,
        exports: &mut Scope<'a>,
    ) -> Result<()> {
        names.reserve(self.ast.items.len());
        for (i, item) in self.ast.items.iter().enumerate() {
            match item {
                Item::Clause(c) => {
                    let name = c.name.text(&self.source);
                    let entry = names.entry(name);
                    if let std::collections::hash_map::Entry::Occupied(ref old) = entry {
                        let first = old.get().1;
                        if first + 1 == i && name != "main!" && self.starts_case(first) {
                            continue;
                        }
                        return Err(format!("duplicate definition of {name}"));
                    }
                    entry.or_insert((m, i));
                }
                Item::Signature(sig) => self.signature(i, *sig)?,
                Item::Data(d) if data.is_none() => *data = Some(Data::read(self, m, *d)?),
                Item::Data(_) => return Err("only one recursive type is supported".into()),
                Item::Import(_) | Item::Exports(_) => {}
                _ => return Err("expected a type, function, import or export".into()),
            }
        }
        for item in &self.ast.items {
            if let Item::Exports(list) = item {
                for e in &self.ast.tree[list.exports] {
                    let name = e.name.text(&self.source);
                    let def = names
                        .get(name)
                        .ok_or_else(|| format!("unknown export {name}"))?;
                    if e.constructors || exports.insert(name, *def).is_some() {
                        return Err(format!("invalid export {name}"));
                    }
                }
            }
        }

        Ok(())
    }

    fn link<'a>(&'a self, names: &mut Scope<'a>, exports: &[Scope<'a>]) -> Result<()> {
        for item in &self.ast.items {
            if let Item::Import(import) = item {
                let tree = &self.ast.tree;
                let origin = tree[import.path][0].text(&self.source);
                let from = self.imports[origin];
                let Imported::Names(list) = import.imported else {
                    return Err("expected an explicit list of imported names".into());
                };
                for e in &tree[list] {
                    let name = e.exported.text(&self.source);
                    let local = e.local.text(&self.source);
                    let def = exports[from]
                        .get(name)
                        .ok_or_else(|| format!("{origin} does not export {name}"))?;
                    if e.constructors || names.insert(local, *def).is_some() {
                        return Err(format!("invalid import {local}"));
                    }
                }
            }
        }

        Ok(())
    }
}
