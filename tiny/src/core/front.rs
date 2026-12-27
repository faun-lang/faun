//! One token parser. Ordinary calls queue their bodies and emit SSA immediately.
//! Fusion needs callee summaries, so it finishes callees before their callers.
mod data;
mod flags;
mod host;
mod lists;
mod loops;
mod pairs;
mod parse;
mod patterns;
mod peano;
mod records;
mod reduce;
mod tree;
mod update;

use super::check::{BOOL, DATA, EMPTY, INT, ITEMS, LONGS, PAIR, Types, U64, WORDS};
use super::index::{Def, DefId, Index, Type};
use super::{Bin, Expr, Fun, Module, Ssa};
use crate::{check::Ty, wide};
pub(crate) use data::Data;
use rustc_hash::FxHashMap;

type Value = (usize, Ty); // value and type
type Sink<'s> = &'s mut dyn FnMut(usize, &Ssa);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Arg {
    Data(Ty),
    Pair(Ty, Ty),
    Callback(DefId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Length {
    Exact(usize),
    Parameter(usize),
}

const EMITTED: u16 = 1 << 15;

struct Instance {
    def: DefId,
    start: u32,
    result: Ty,
    count: u16,
    state: u16, // EMITTED and the number of extra variants, capped at 256
}

impl Instance {
    fn args(&self) -> std::ops::Range<usize> {
        let start = wide(self.start);
        start..start + usize::from(self.count)
    }
}

#[derive(Clone, Copy)]
struct Frame<'a> {
    file: &'a Index<'a>,
    at: usize,
    id: usize,
    base: usize,
    arity: usize,
    host: Option<&'a str>,
    element: Option<&'a str>,
}

impl<'a> Frame<'a> {
    const fn new(file: &'a Index<'a>, at: usize, id: usize, base: usize, arity: usize) -> Self {
        Self {
            file,
            at,
            id,
            base,
            arity,
            host: None,
            element: None,
        }
    }
}

struct Front<'a, 's, const DIRECT: bool> {
    files: &'a [Index<'a>],
    frame: Frame<'a>,
    inputs: Vec<usize>,
    spill: Vec<Arg>,
    locals: Vec<(&'a str, Arg, usize)>,
    types: Types,
    library: &'a patterns::Library,
    loaded: Vec<(&'static crate::standard::Entry, &'a Index<'a>)>,
    heads: Vec<u32>, // first instance + 1, zero if unreachable
    extra: FxHashMap<(DefId, u32, Arg), u32>,
    args: Vec<Arg>,
    instances: Vec<Instance>,
    depth: usize,
    pending: Vec<usize>,
    data: Option<Data<'a>>,
    fuse: bool,
    recognize: bool,
    flags: u128,
    captures: FxHashMap<DefId, Vec<(&'a str, Ty)>>,
    pairs: Vec<(Value, Value)>,
    results: FxHashMap<usize, (Ty, Ty)>,
    bounds: FxHashMap<usize, usize>, // numeric list SSA value to its length
    facts: Vec<Option<tree::Fact>>,
    lengths: Vec<Option<Length>>,
    folds: reduce::Folds,
    out: Module,
    ssa: Ssa,
    sink: Option<Sink<'s>>,
}

pub(super) fn check<const DIRECT: bool>(
    files: &[Index<'_>],
    sink: Option<Sink<'_>>,
) -> Result<(Module, Vec<u32>), String> {
    let n = files.iter().map(|f| f.defs.len()).sum();
    let data = files.iter().find_map(|f| f.data);
    let file = &files[0];
    let entry = *file
        .names
        .get("main!")
        .filter(|&&id| id.index() < file.defs.len())
        .ok_or("missing main!")?;
    let mut p = Front::<DIRECT> {
        files,
        frame: Frame::new(file, 0, 0, 0, 0),
        inputs: vec![],
        spill: vec![],
        locals: vec![],
        types: Types::new(),
        library: &patterns::Library::default(),
        loaded: vec![],
        heads: vec![0; n],
        extra: FxHashMap::default(),
        args: Vec::with_capacity(n),
        instances: Vec::with_capacity(n),
        depth: 0,
        pending: vec![],
        data,
        flags: 0,
        captures: FxHashMap::default(),
        pairs: vec![],
        results: FxHashMap::default(),
        bounds: FxHashMap::default(),
        fuse: data.is_some() && std::env::var_os("TINY_MATERIALIZE").is_none(),
        recognize: std::env::var_os("TINY_NO_RECOGNITION").is_none(),
        facts: vec![],
        lengths: vec![],
        folds: reduce::Folds::default(),
        out: Module::default(),
        ssa: Ssa::default(),
        sink,
    };
    if p.run(entry).is_none() {
        return Err(p.error());
    }
    Ok((p.out, p.heads))
}

impl<'a, const DIRECT: bool> Front<'a, '_, DIRECT> {
    #[cold]
    fn error(&self) -> String {
        let f = self.frame;
        let offset = f.file.tokens[f.at].start;
        let reason = self
            .types
            .error
            .as_deref()
            .unwrap_or("invalid or unsupported expression");
        let name = self.instances.get(f.id).map_or("main!", |instance| {
            let (file, d) = self.definition(instance.def);
            file.tokens[d.start()].text(file.source)
        });
        format!("{reason} in {name} at byte {offset}")
    }

    fn run(&mut self, entry: DefId) -> Option<()> {
        self.instance(entry, &[])?;
        if DIRECT {
            let mut id = 0;
            while id < self.instances.len() {
                if self.instances[id].state & EMITTED == 0 {
                    self.function(id)?;
                }
                id += 1;
            }
        }
        while let Some(id) = self.pending.pop() {
            self.function(id)?;
        }
        self.types.finish()
    }

    #[inline]
    fn definition(&self, def: DefId) -> (&'a Index<'a>, Def) {
        let def = def.index();
        let file = if let Some(&(_, f)) = self.loaded.iter().rev().find(|(_, f)| def >= f.base) {
            f
        } else {
            match self.files {
                [only] => only,
                files => &files[files.partition_point(|f| f.base <= def) - 1],
            }
        };
        (file, file.defs[def - file.base])
    }

    fn recursive(&mut self, args: &[Arg]) -> Option<Value> {
        let id = self.frame.id;
        let current = &self.instances[id];
        let prior = &self.args[current.args()];
        if prior.len() != args.len() {
            return None;
        }
        for (&a, &b) in prior.iter().zip(args) {
            match (a, b) {
                (Arg::Data(x), Arg::Data(y)) => self.types.unify(x, y)?,
                _ if a == b => (),
                _ => return None,
            }
        }
        Some((id, current.result))
    }

    // The common case is one instance per definition. Only additional
    // specializations need a hash table keyed by types and callback targets.
    fn instance(&mut self, def: DefId, args: &[Arg]) -> Option<Value> {
        let id = self.instances.len();
        if let Some(first) = self.heads[def.index()].checked_sub(1) {
            let first = wide(first);
            if self.instances[self.frame.id].def == def {
                return self.recursive(args);
            }
            let initial = &mut self.instances[first];
            if &self.args[initial.args()] == args {
                return Some((first, initial.result));
            }
            if initial.args().len() != args.len() {
                return self.register(id, def, args);
            }
            // Each suffix has a number. The first argument completes the key.
            let (head, tail) = args.split_first()?;
            let mut suffix = 0;
            for &arg in tail.iter().rev() {
                let next = u32::try_from(self.extra.len() + 1).ok()?;
                suffix = *self.extra.entry((def, suffix, arg)).or_insert(next);
            }
            let slot = self.extra.entry((def, suffix, *head));
            let old = wide(*slot.or_insert(id.try_into().ok()?));
            if old != id {
                return Some((old, self.instances[old].result));
            }
            // Unresolved results in a mutual cycle can keep creating fresh keys.
            if initial.state & !EMITTED < 256 {
                initial.state += 1;
            } else if args.iter().any(|a| matches!(a, Arg::Data(t) if *t > DATA)) {
                return self.types.fail("too many unresolved specializations");
            }
        } else {
            self.heads[def.index()] = (id + 1).try_into().ok()?;
        }
        self.register(id, def, args)
    }

    fn register(&mut self, id: usize, def: DefId, args: &[Arg]) -> Option<Value> {
        let (file, d) = self.definition(def);
        if d.arity() != args.len() + usize::from(id == 0) {
            return self.types.fail(format!(
                "invalid call to {}",
                file.tokens[d.start()].text(file.source)
            ));
        }
        let result = if id == 0 { INT } else { self.types.fresh() };
        let start = self.args.len();
        self.args.extend_from_slice(args);
        self.instances.push(Instance {
            def,
            start: start.try_into().ok()?,
            count: args.len().try_into().ok()?,
            result,
            state: 0,
        });
        if !DIRECT {
            // A signature can demand its callback before the caller runs.
            self.facts.push(None);
            self.lengths.push(None);
            if self.sink.is_none() {
                self.out.funs.push(Fun::default());
            }
        }
        if d.signature != 0 {
            let Some(sig) = file.signature(d) else {
                return self.types.fail("unsupported or mismatched signature");
            };
            self.constrain(id, sig)?;
        }
        if !DIRECT {
            self.schedule(id, result)?;
        }
        Some((id, result))
    }

    fn schedule(&mut self, id: usize, result: Ty) -> Option<()> {
        if self.data.is_none() && self.depth >= 32 && self.types.root(result) <= BOOL {
            self.pending.push(id);
        } else {
            self.depth += 1;
            if self.depth > 256 {
                return None;
            }
            self.function(id)?;
            self.depth -= 1;
        }
        Some(())
    }

    fn constrain(&mut self, id: usize, sig: super::index::Signature<'_>) -> Option<()> {
        let mut bindings = Vec::new();
        let mut resolve = |ty: Type, actual: Option<Ty>| match ty {
            Type::Data(t) => Some(Ty::from(t)),
            Type::Variable(name, list) => {
                // Variables are numbered in order of first use.
                let i = usize::from(name);
                if i == bindings.len() {
                    let t = actual?;
                    bindings.push(if list { loops::item(t)? } else { t });
                }
                let value = *bindings.get(i)?;
                if list {
                    loops::list_of(value)
                } else {
                    Some(value)
                }
            }
            _ => None,
        };
        for (p, &ty) in sig.args.iter().enumerate() {
            let arg = &mut self.args[self.instances[id].args().start + p];
            match (*arg, ty) {
                (Arg::Data(t), Type::Data(u))
                    if matches!((t, Ty::from(u)), (INT, U64) | (EMPTY, WORDS..=LONGS)) =>
                {
                    *arg = Arg::Data(u.into())
                }
                (Arg::Pair(a, b), Type::Pair(x, y)) => {
                    self.types.unify(a, x.into())?;
                    self.types.unify(b, y.into())?;
                }
                (Arg::Data(t), _) => {
                    let expected = resolve(ty, Some(self.types.root(t)))?;
                    self.types.unify(t, expected)?;
                }
                (Arg::Callback(def), Type::Callback(start, n)) => {
                    let (params, result) = sig.callback(start, n);
                    let args = params
                        .iter()
                        .map(|&t| resolve(t, None).map(Arg::Data))
                        .collect::<Option<Vec<_>>>()?;
                    let fresh = self.instances.len();
                    let (id, actual) = self.instance(def, &args)?;
                    if DIRECT && id == fresh && matches!(result, Type::Variable(..)) {
                        self.force(id)?;
                    }
                    let expected = resolve(result, Some(self.types.root(actual)))?;
                    self.types.unify(actual, expected)?;
                }
                _ => return self.types.fail("expected a pure callback signature"),
            }
        }
        let result = if let Type::Pair(a, b) = sig.result {
            self.results.insert(id, (a.into(), b.into()));
            PAIR
        } else {
            resolve(sig.result, None)?
        };
        self.types.unify(self.instances[id].result, result)
    }

    // Specialization can give two distinct type variables the same machine
    // type. Keep their identities through parameters, list heads and calls.
    fn check_callbacks(&mut self, id: usize, sig: super::index::Signature<'_>) -> Option<()> {
        use crate::Inst;
        fn variable(ty: Type) -> Option<u16> {
            let Type::Variable(name, _) = ty else {
                return None;
            };
            Some(name)
        }
        let args = &self.args[self.instances[id].args()];
        if !sig.args.iter().any(|t| variable(*t).is_some()) {
            return Some(());
        }
        let mut origin = vec![None; self.ssa.values];
        let mut slot = 0;
        for (&arg, ty) in args.iter().zip(sig.args) {
            if matches!(arg, Arg::Data(_)) {
                origin[slot] = variable(*ty);
            }
            slot += self.slots(arg);
        }
        for (v, inst) in &self.ssa.code {
            if let Inst::Read(list, _) = inst {
                origin[*v] = origin[wide(*list)];
            }
            if let Inst::Call(callee, values) = inst
                && let Some(f) = self.instances.get(*callee)
                && let Some(p) = args.iter().position(|&a| a == Arg::Callback(f.def))
                && let Type::Callback(start, n) = sig.args[p]
            {
                let (params, output) = sig.callback(start, n);
                for (&x, ty) in values.get(&self.ssa.operands).iter().zip(params) {
                    if origin[x] != variable(*ty) {
                        return self.types.fail("wrong generic callback argument");
                    }
                }
                origin[*v] = variable(output);
            }
        }
        Some(())
    }

    fn slots(&self, arg: Arg) -> usize {
        match arg {
            Arg::Data(_) => 1,
            Arg::Pair(..) => 2,
            Arg::Callback(def) => self.captures.get(&def).map_or(0, Vec::len),
        }
    }

    fn function(&mut self, id: usize) -> Option<()> {
        let old = self.frame;
        let inst = &self.instances[id];
        let (file, d) = self.definition(inst.def);
        let arity = self.args[inst.args()]
            .iter()
            .map(|&a| self.slots(a))
            .sum::<usize>()
            + self.slots(Arg::Callback(inst.def));
        self.frame = Frame::new(file, d.start() + 2, id, self.locals.len(), arity);
        if DIRECT {
            self.pairs.clear();
            self.bounds.clear();
            self.ssa.begin(arity);
        }
        let start = self.out.exprs.len();
        let (body, ty) = self.clauses(d)?;
        let result = self.instances[id].result;
        self.types.unify(result, ty)?;
        let owned = self.owned(id)?;
        if DIRECT {
            let pattern = file
                .data
                .filter(|_| d.second() != 0)
                .map(|t| (t.mask, t.fields));
            let end = if let Some(((a, _), (b, _))) = self.split((body, ty)) {
                self.hint(id, (body, ty))?;
                crate::End::ReturnPair(a, b)
            } else {
                crate::End::Return(body)
            };
            if d.signature != 0
                && self.args[self.instances[id].args()]
                    .iter()
                    .any(|a| matches!(a, Arg::Callback(_)))
            {
                self.check_callbacks(id, file.signature(d)?)?;
            }
            self.ssa.finish(end, owned, pattern);
            if self.ssa.copies || self.flags != 0 {
                self.updates(id)?;
            }
            (self.sink.as_mut()?)(id, &self.ssa);
            self.instances[id].state |= EMITTED;
        } else {
            self.optimize(id, Fun { owned, arity, body });
            if self.sink.is_some() {
                self.out.exprs.truncate(start);
            }
        }
        self.locals.truncate(self.frame.base);
        self.frame = old;
        Some(())
    }

    fn optimize(&mut self, id: usize, mut fun: Fun) {
        let result = self.instances[id].result;

        if self.types.root(result) == ITEMS {
            self.lengths[id] = self.length(fun.body);
        }
        if self.fuse {
            if id == 0 {
                fun.body = self.reduce(fun.body).unwrap_or(fun.body);
            }
            self.summarize(id, fun.body, fun.owned, fun.arity);
            self.share(id, fun.body);
        }
        self.finish(id, fun);
    }

    fn finish(&mut self, id: usize, fun: Fun) {
        if let Some(send) = &mut self.sink {
            self.ssa.build(&self.out, &fun);
            send(id, &self.ssa);
        } else if id == self.out.funs.len() {
            self.out.funs.push(fun);
        } else {
            self.out.funs[id] = fun;
        }
    }

    fn owned(&mut self, id: usize) -> Option<u64> {
        if self.data.is_none() {
            return Some(0);
        }
        let mut owned = 0;
        let mut index = 0;
        for arg in &self.args[self.instances[id].args()] {
            if let Arg::Data(t) = *arg {
                let ty = self.types.root(t);
                if index >= 64 || ty > DATA {
                    return None;
                }
                if ty == DATA {
                    owned |= 1 << index;
                }
            }
            index += self.slots(*arg);
        }
        Some(owned)
    }

    fn length(&self, value: usize) -> Option<Length> {
        match &self.out.exprs[value] {
            Expr::Literal(values) => Some(Length::Exact(values.len())),
            Expr::Param(i) => Some(Length::Parameter(*i)),
            Expr::If(_, yes, no) => {
                let left = self.length(*yes)?;
                (self.length(*no) == Some(left)).then_some(left)
            }
            Expr::Resolved(fun, args) => match self.lengths[*fun]? {
                Length::Parameter(i) => self.length(args[i]),
                exact @ Length::Exact(_) => Some(exact),
            },
            _ => None,
        }
    }

    fn add(&mut self, e: Expr) -> usize {
        self.out.exprs.push(e);
        self.out.exprs.len() - 1
    }
}
