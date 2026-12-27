//! Lower the production syntax tree directly to the tiny compiler's resolved
//! expressions. Every call determines the data types and the callback targets
//! of one instance. Only data arguments reach the machine calling convention.
use super::check::{BOOL, INT, Types};
use super::{Bin, Expr, Fun, Module};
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

type Scope<'a> = HashMap<&'a str, Def>;

// Most functions have just one instance. Look only at the other signatures
// of this definition, using the same indices as the output functions.
struct Instance {
    args: Vec<Arg>,
    result: usize,
    previous: Option<usize>,
}

struct Front<'a> {
    files: &'a [File],
    names: Vec<Scope<'a>>,
    heads: Vec<Vec<Option<usize>>>,
    instances: Vec<Instance>,
    types: Types,
    nesting: usize,
    out: Module<'a>,
}

pub(super) fn check(files: &[File]) -> Result<Module<'_>> {
    let mut names = vec![Scope::new(); files.len()];
    let mut exports = vec![Scope::new(); files.len()];
    for (m, file) in files.iter().enumerate() {
        file.declare(m, &mut names[m], &mut exports[m])?;
    }
    for (file, scope) in files.iter().zip(&mut names) {
        file.link(scope, &exports)?;
    }
    let main = *names[0]
        .get("main!")
        .filter(|(m, _)| *m == 0)
        .ok_or("missing main!")?;
    let mut front = Front {
        files,
        names,
        heads: files
            .iter()
            .map(|file| vec![None; file.ast.items.len()])
            .collect(),
        instances: vec![],
        types: Types::new(),
        nesting: 0,
        out: Module::default(),
    };
    let (_, ty) = front.instance(main, vec![])?;
    front.types.unify(ty, INT)?;
    Ok(front.out)
}

struct Frame<'a, 's> {
    file: usize,
    params: &'a [&'s str],
    instance: usize,
}

impl<'a> Front<'a> {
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
            previous: head.replace(id),
        });
        self.compile((file, item), id)?;
        Ok((id, self.instances[id].result))
    }

    fn compile(&mut self, (m, i): Def, id: usize) -> Result<()> {
        let ty = self.instances[id].result;
        let file = &self.files[m];
        let Item::Clause(c) = file.ast.items[i] else {
            unreachable!()
        };
        let name = c.name.text(&file.source);
        let mut params = file.parameters(c.patterns)?;
        let entry = id == 0;
        let arity = if entry {
            1
        } else {
            self.instances[id].args.len()
        };
        if params.len() != arity || (!entry && name.ends_with('!')) {
            return Err(format!("invalid call to {name}"));
        }
        self.out.funs.push(Fun {
            name,
            params: vec![],
            body: 0,
        });
        let frame = Frame {
            file: m,
            params: &params,
            instance: id,
        };
        self.out.funs[id].body = self.body(&frame, c.results, ty)?;
        // Parameters with known targets generate direct calls. Erase those parameters.
        let mut kinds = self.instances[id].args.iter();
        params.retain(|_| matches!(kinds.next(), Some(Arg::Data(_))));
        self.out.funs[id].params = params;
        Ok(())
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
            E::Number(n) => (
                Expr::Num(
                    n.text(text)
                        .parse()
                        .map_err(|_| "expected decimal integer")?,
                ),
                INT,
            ),
            E::Name(n) => self.variable(f, n.text(text))?,
            E::Method { .. } if f.instance == 0 && file.argc(id, f.params[0]) => {
                (Expr::Argc(f.params[0]), INT)
            }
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

    fn variable(&self, f: &Frame<'_, 'a>, name: &str) -> Result<(Expr<'a>, usize)> {
        Ok(match name {
            "True" | "False" => (Expr::Bool(name == "True"), BOOL),
            _ => {
                let Some(Arg::Data(ty)) = self.binding(f, name) else {
                    return Err(format!("expected a value, found {name}"));
                };
                let index = f
                    .params
                    .iter()
                    .zip(&self.instances[f.instance].args)
                    .take_while(|(p, _)| **p != name)
                    .filter(|(_, a)| matches!(a, Arg::Data(_)))
                    .count();
                (Expr::Param(index), ty)
            }
        })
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
        Ok((Expr::Binary(op, a, b), self.types.binary(op, lhs, rhs)?))
    }

    fn call(
        &mut self,
        f: &Frame<'_, 'a>,
        head: ExprId,
        arguments: &[ExprId],
    ) -> Result<(Expr<'a>, usize)> {
        let file = &self.files[f.file];
        let tree = &file.ast.tree;
        let text = &file.source;

        let E::Name(n) = tree[tree.bare(head)].kind else {
            return Err("expected named callee".into());
        };
        let name = n.text(text);
        let Some(Arg::Callback(def)) = self.binding(f, name) else {
            return Err(format!("unknown function {name}"));
        };
        let mut args = Vec::with_capacity(arguments.len());
        let mut values = Vec::with_capacity(arguments.len());
        for &arg in arguments {
            if let E::Name(n) = tree[tree.bare(arg)].kind
                && let Some(callback @ Arg::Callback(_)) = self.binding(f, n.text(text))
            {
                args.push(callback);
            } else {
                let (value, ty) = self.expr(f, arg)?;
                values.push(value);
                args.push(Arg::Data(self.types.root(ty)));
            }
        }
        let (target, ty) = self.instance(def, args)?;
        Ok((Expr::Resolved(target, values), ty))
    }
}

impl File {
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

    fn parameters(&self, patterns: ast::Run<ast::PatternId>) -> Result<Vec<&str>> {
        let mut params = Vec::with_capacity(patterns.len());
        for &p in &self.ast.tree[patterns] {
            let Pattern::Bind(param) = self.ast.tree[p] else {
                return Err("expected a named parameter".into());
            };
            let p = param.text(&self.source);
            if params.contains(&p) {
                return Err(format!("duplicate parameter {p}"));
            }
            params.push(p);
        }
        Ok(params)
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

    fn declare<'a>(
        &'a self,
        m: usize,
        names: &mut Scope<'a>,
        exports: &mut Scope<'a>,
    ) -> Result<()> {
        names.reserve(self.ast.items.len());
        for (i, item) in self.ast.items.iter().enumerate() {
            match item {
                Item::Clause(c) => {
                    let name = c.name.text(&self.source);
                    if names.insert(name, (m, i)).is_some() {
                        return Err(format!("duplicate definition of {name}"));
                    }
                }
                Item::Import(_) | Item::Exports(_) => {}
                _ => return Err("expected a function, import or export".into()),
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
