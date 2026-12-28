//! One token parser. Ordinary calls queue their bodies and emit SSA immediately.
//! A caller finishes a callee first when its result picks a representation.

#![expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "functions here predate the limits and are still to split"
)]
#![expect(
    clippy::many_single_char_names,
    reason = "names follow their roles in SSA, such as `v` for a value"
)]

mod data;
mod host;
mod lists;
pub(super) mod loops;
mod pairs;
mod parse;
mod patterns;
mod records;
mod update;

use super::check::{BOOL, DATA, INT, LAST, PAIR, TRY_PAIR, TUPLE, Types};
use super::index::{Def, DefId, Index, Type};
use crate::{
    builder::Builder,
    check::Ty,
    ssa::{Ssa, Val, narrow, wide},
};
pub(crate) use data::Data;
use rustc_hash::FxHashMap;

type Value = (Val, Ty); // the number of a pair or tuple indexes `pairs`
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
    Local(Val),
}

const EXPR_DEPTH: u16 = 512;
const STARTED: u16 = 1 << 15;
const READY: u16 = 1 << 14;
const FORWARD: u16 = 1 << 9;

struct Instance {
    def: DefId,
    start: u32,
    result: Ty,
    count: u16,
    state: u16, // STARTED, READY, five bits for a forwarded callback, nine for extra variants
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
    state: Val,
    outer: usize, // end of locals a lambda cannot rebind
    host: Option<&'a str>,
    narrow: Option<Val>, // an anonymous record whose literals still need a type context
}

impl<'a> Frame<'a> {
    const fn new(file: &'a Index<'a>, at: usize, id: usize, base: usize, arity: usize) -> Self {
        Self {
            file,
            at,
            id,
            base,
            arity,
            state: Val::NONE,
            outer: base,
            host: None,
            narrow: None,
        }
    }
}

struct Front<'a, 's> {
    files: &'a [Index<'a>],
    frame: Frame<'a>,
    inputs: Vec<Val>,
    spill: Vec<Arg>,
    locals: Vec<(&'a str, Arg, Val)>,
    types: Types,
    library: &'a patterns::Library,
    loaded: Vec<(&'static crate::standard::Entry, &'a Index<'a>)>,
    heads: Vec<u32>, // first instance + 1, zero if unreachable
    extra: FxHashMap<(DefId, u32, Arg), u32>,
    args: Vec<Arg>,
    instances: Vec<Instance>,
    depth: usize,
    data: Option<Data<'a>>,
    constants: u16,
    initializing: bool,
    pending: bool,
    records: bool,
    lambdas: Vec<DefId>,
    variants: Vec<(DefId, DefId)>, // extra lambda definition and its source
    captures: Vec<(std::ops::Range<u32>, u32)>, // environment range and runtime slot count
    environment: Vec<(&'a str, Arg)>,
    pairs: Vec<(Value, Value)>,
    results: FxHashMap<usize, (Ty, Ty)>, // pair types or a homogeneous tuple's list type and length
    borrowed: FxHashMap<usize, u128>,
    bounds: FxHashMap<Val, Length>, // numeric list SSA value to its length
    lengths: Vec<Option<Length>>,
    ssa: Builder,
    deferred: Vec<(usize, Builder)>,
    sink: Sink<'s>,
}

pub(super) fn check(files: &[Index<'_>], sink: Sink<'_>) -> Result<Vec<u32>, String> {
    let n = files.iter().map(|f| f.defs.len()).sum();
    let data = files.iter().find_map(|f| f.data);
    let file = &files[0];
    let entry = *file
        .names
        .get("main!")
        .filter(|&&id| id.index() < file.defs.len())
        .ok_or("missing main!")?;
    let mut p = Front {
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
        data,
        constants: 0,
        initializing: false,
        pending: false,
        records: files.iter().any(|f| !f.records.is_empty()),
        lambdas: vec![],
        variants: vec![],
        captures: vec![],
        environment: vec![],
        pairs: vec![],
        results: FxHashMap::default(),
        borrowed: FxHashMap::default(),
        bounds: FxHashMap::default(),
        lengths: vec![],
        ssa: Builder::default(),
        deferred: vec![],
        sink,
    };
    if p.run(entry).is_none() {
        return Err(p.error());
    }
    // Recheck the enclosing definition if a callee ignored its lambda argument.
    for &id in &p.lambdas {
        if p.heads[id.index()] == 0 {
            let (file, d) = p.definition(id);
            if let Some(outer) = file.enclosing(d) {
                p.heads[outer] = 0;
            }
        }
    }
    Ok(p.heads)
}

impl<'a> Front<'a, '_> {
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
        let mut spare = Builder::default();
        let mut id = 0;
        while id < self.instances.len() {
            if self.instances[id].state & STARTED == 0 {
                let first = self.instances.len();
                self.function(id)?;
                // Try the new callees before retaining another caller.
                if self.deferred.last().is_some_and(|p| p.0 == id) {
                    self.ssa = std::mem::take(&mut spare);
                    for callee in first..self.instances.len() {
                        if self.instances[callee].state & STARTED == 0 {
                            self.function(callee)?;
                        }
                    }
                    while let Some((_, body)) = self.deferred.pop_if(|(id, body)| {
                        let ssa = body.resolve(|t| self.types.root(t), false);
                        ssa.map(|ssa| (self.sink)(*id, ssa)).is_some()
                    }) {
                        spare = body;
                    }
                }
            }
            id += 1;
        }
        self.types.finish()?;
        for (id, mut body) in self.deferred.drain(..) {
            if let Some(ssa) = body.resolve(|t| self.types.root(t), true) {
                (self.sink)(id, ssa);
            }
        }
        Some(())
    }

    #[inline]
    fn definition(&self, def: DefId) -> (&'a Index<'a>, Def) {
        let file = self.frame.file;
        // An ID from an earlier file wraps past this file's end.
        if let Some(&d) = file.defs.get(def.index().wrapping_sub(file.base)) {
            return (file, d);
        }
        self.external(def.index())
    }

    fn external(&self, def: usize) -> (&'a Index<'a>, Def) {
        let file = if let Some(&(_, f)) = self.loaded.iter().rev().find(|(_, f)| def >= f.base) {
            f
        } else {
            &self.files[self.files.partition_point(|f| f.base <= def) - 1]
        };
        if let Some(&d) = file.defs.get(def - file.base) {
            return (file, d);
        }
        let i = self.variants.partition_point(|(id, _)| id.index() < def);
        self.definition(self.variants[i].1)
    }

    fn recursive(&mut self, args: &[Arg]) -> Option<(usize, Ty)> {
        let id = self.frame.id;
        let current = &self.instances[id];
        let prior = &self.args[current.args()];
        (prior.len() == args.len()).then_some(())?;
        for (&a, &b) in prior.iter().zip(args) {
            match (a, b) {
                (Arg::Data(crate::check::U16 | crate::check::U32), Arg::Data(INT)) => (),
                (Arg::Data(x), Arg::Data(y)) => self.types.unify(x, y)?,
                _ if a == b => (),
                _ => return None,
            }
        }
        Some((id, current.result))
    }

    // The common case is one instance per definition. Only additional
    // specializations need a hash table keyed by types and callback targets.
    fn instance(&mut self, def: DefId, args: &[Arg]) -> Option<(usize, Ty)> {
        let id = self.instances.len();
        if let Some(first) = self.heads[def.index()].checked_sub(1) {
            let first = wide(first);
            if self.instances[self.frame.id].def == def {
                return self.recursive(args);
            }
            let initial = &self.instances[first];
            let prior = &self.args[initial.args()];
            if prior.len() != args.len() {
                return self.register(id, def, args);
            }
            let Some(last) = args.iter().zip(prior).rposition(|(a, b)| a != b) else {
                return Some((first, initial.result));
            };
            // A signature may still coerce an argument while checking a callback.
            let last = if self.definition(def).1.signature == 0 {
                last
            } else {
                args.len() - 1
            };
            // Suffixes matching the first instance use the position of the last difference.
            let mut suffix = u32::try_from(last).ok()?;
            for &arg in args[1..=last].iter().rev() {
                let next = u32::try_from(self.extra.len() + args.len()).ok()?;
                suffix = *self.extra.entry((def, suffix, arg)).or_insert(next);
            }
            let slot = self.extra.entry((def, suffix, args[0]));
            let old = wide(*slot.or_insert(id.try_into().ok()?));
            if old != id {
                return Some((old, self.instances[old].result));
            }
            // Unresolved results in a mutual cycle can keep creating fresh keys.
            let initial = &mut self.instances[first];
            if initial.state % FORWARD < 256 {
                initial.state += 1;
            } else if args.iter().any(|&arg| match arg {
                Arg::Data(t) => t > LAST,
                Arg::Pair(x, y) => x.max(y) > LAST,
                Arg::Callback(_) => false,
            }) {
                return self.types.fail("too many unresolved specializations");
            }
        } else {
            self.heads[def.index()] = narrow(id + 1);
        }
        self.register(id, def, args)
    }

    fn register(&mut self, id: usize, def: DefId, args: &[Arg]) -> Option<(usize, Ty)> {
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
            start: narrow(start),
            count: args.len().try_into().ok()?,
            result,
            state: if args.len() > 1 && d.signature == 0 && self.data.is_none() {
                Self::forward(file, d, args).unwrap_or(0)
            } else {
                0
            },
        });
        if d.signature != 0 {
            let Some(sig) = file.signature(d) else {
                return self.types.fail("unsupported or mismatched signature");
            };
            self.constrain(id, &sig)?;
        }
        Some((id, result))
    }

    fn constrain(&mut self, id: usize, sig: &super::index::Signature<'_>) -> Option<()> {
        let mut bindings = Vec::new();
        let mut resolve = |ty: Type, actual: Option<Ty>| match ty {
            Type::Data(t) => Some(Ty::from(t)),
            Type::Variable(name, list) => {
                let i = usize::from(name);
                if i >= bindings.len() {
                    bindings.resize(i + 1, None);
                }
                if bindings[i].is_none() {
                    let t = actual?;
                    bindings[i] = Some(if list { loops::item(t)? } else { t });
                }
                let value = bindings[i]?;
                if list {
                    loops::list_of(value)
                } else {
                    Some(value)
                }
            }
            _ => None,
        };
        // In (a -> b, a) -> b the second argument supplies the callback input.
        for (&ty, &arg) in sig.args.iter().zip(&self.args[self.instances[id].args()]) {
            if let (Type::Variable(..), Arg::Data(t)) = (ty, arg) {
                resolve(ty, Some(self.types.root(t)))?;
            }
        }
        for (p, &ty) in sig.args.iter().enumerate() {
            let arg = &mut self.args[self.instances[id].args().start + p];
            match (*arg, ty) {
                (Arg::Pair(a, b), Type::Pair(x, y)) => {
                    self.types.argument(a, x.into())?;
                    self.types.argument(b, y.into())?;
                    *arg = Arg::Pair(x.into(), y.into());
                }
                (Arg::Data(t), _) => {
                    let expected = resolve(ty, Some(self.types.root(t)))?;
                    self.types.argument(t, expected)?;
                    *arg = Arg::Data(expected);
                }
                (Arg::Callback(def), Type::Callback(start, n)) => {
                    let (params, result) = sig.callback(start, n);
                    let args = params
                        .iter()
                        .map(|&t| resolve(t, None).map(Arg::Data))
                        .collect::<Option<Vec<_>>>()?;
                    let fresh = self.instances.len();
                    let (id, actual) = self.instance(def, &args)?;
                    if id == fresh && matches!(result, Type::Variable(..)) {
                        self.force(id)?;
                    }
                    let expected = resolve(result, Some(self.types.root(actual)))?;
                    self.types.unify(actual, expected)?;
                }
                _ => return self.types.fail("expected a pure callback signature"),
            }
        }
        let result = match sig.result {
            Type::Pair(a, b) | Type::TryPair(a, b) => {
                self.results.insert(id, (a.into(), b.into()));
                if matches!(sig.result, Type::Pair(..)) {
                    PAIR
                } else {
                    TRY_PAIR
                }
            }
            Type::Tuple(t, n) => {
                self.types.scalar(t.into())?;
                self.results
                    .insert(id, (loops::list_of(t.into())?, n.into()));
                TUPLE
            }
            ty => resolve(ty, None)?,
        };
        self.types.unify(self.instances[id].result, result)
    }

    // Specialization can give two distinct type variables the same machine
    // type. Keep their identities through parameters, list heads and calls.
    fn check_callbacks(
        &mut self,
        id: usize,
        body: Val,
        sig: &super::index::Signature<'_>,
    ) -> Option<()> {
        use crate::ssa::{End, Inst};
        const fn variable(ty: Type) -> Option<u16> {
            let Type::Variable(name, _) = ty else {
                return None;
            };
            Some(name)
        }
        let args = &self.args[self.instances[id].args()];
        if !sig.args.iter().any(|t| variable(*t).is_some()) {
            return Some(());
        }
        let ssa = self.ssa.ssa();
        let mut origin = vec![None; ssa.repr.len()];
        let mut slot = 0;
        for (&arg, ty) in args.iter().zip(sig.args) {
            if matches!(arg, Arg::Data(_)) {
                origin[slot] = variable(*ty);
            }
            slot += self.slots(arg);
        }
        for (i, block) in ssa.blocks.iter().enumerate() {
            for &(v, inst) in &ssa.code[block.range()] {
                if let Inst::Read(list, _) = inst {
                    origin[v.index()] = origin[list.index()];
                }
                if let Inst::Call(callee, values) = inst
                    && let Some(f) = self.instances.get(callee.index())
                    && let Some(p) = args.iter().position(|&a| a == Arg::Callback(f.def))
                    && let Type::Callback(start, n) = sig.args[p]
                {
                    let (params, output) = sig.callback(start, n);
                    for (x, ty) in ssa.args(values).iter().zip(params) {
                        if origin[x.index()] != variable(*ty) {
                            return self.types.fail("wrong generic callback argument");
                        }
                    }
                    origin[v.index()] = variable(output);
                }
            }
            if let End::Jump(join, args) = block.end
                && let &[value] = ssa.args(args)
            {
                let param = wide(ssa.blocks[join.index()].params.start);
                let value = value.index();
                // The second arm ends immediately before its join.
                origin[param] = if join.index() == i + 1 && origin[param] != origin[value] {
                    None
                } else {
                    origin[value]
                };
            }
        }
        if let Type::Variable(name, false) = sig.result
            && !self.definition(self.instances[id].def).1.matched
            && origin[body.index()] != Some(name)
        {
            return self.types.fail("wrong generic callback result");
        }
        Some(())
    }

    fn slots(&self, arg: Arg) -> usize {
        match arg {
            Arg::Data(_) => 1,
            Arg::Pair(..) => 2,
            Arg::Callback(def) => self.captures.get(def.index()).map_or(0, |c| wide(c.1)),
        }
    }

    fn parameter(&mut self, arg: Arg) {
        match arg {
            Arg::Data(t) => {
                self.ssa.value(t);
            }
            Arg::Pair(a, b) => {
                self.ssa.value(a);
                self.ssa.value(b);
            }
            Arg::Callback(def) => self.capture_parameters(def),
        }
    }

    fn capture_parameters(&mut self, def: DefId) {
        if let Some((env, _)) = self.captures.get(def.index()) {
            for i in env.clone() {
                self.parameter(self.environment[wide(i)].1);
            }
        }
    }

    fn function(&mut self, id: usize) -> Option<()> {
        self.instances[id].state |= STARTED;
        let old = self.frame;
        let inst = &self.instances[id];
        let (file, d) = self.definition(inst.def);
        let constant =
            d.arity() == 0 && file.tokens[d.start() + 1].kind == faun_syntax::lex::Kind::Eq;
        self.ssa.begin(constant);
        let def = inst.def;
        for i in inst.args() {
            self.parameter(self.args[i]);
        }
        self.capture_parameters(def);
        let arity = self.ssa.entry();
        self.frame = Frame::new(file, d.start() + 2, id, self.locals.len(), arity);
        // Give each owned field one name, including across repeated projections.
        if self.records
            && let Some((slot, t)) = self.state_arg(id)
        {
            self.frame.state = Val::new(slot);
            for (i, &(_, ty)) in self.fields(t)?.iter().enumerate() {
                self.ssa.field(self.frame.state, i, ty);
            }
        }
        self.pairs.clear();
        self.bounds.clear();
        let pending = std::mem::take(&mut self.pending);
        let (body, ty) = self.clauses(d)?;
        let result = self.instances[id].result;
        let (body, ty) = self.check_context((body, ty), result)?;
        self.types.unify(result, ty)?;
        let owned = self.owned(id)?;
        let pattern = file
            .data
            .filter(|_| d.second() != 0)
            .map(|t| (t.mask, t.fields));
        if self.types.root(ty) == TUPLE {
            let (list, n) = *self.results.get(&id)?;
            let (fields, groups) = self.tuple_values((body, ty))?;
            (groups.is_empty() && fields.len() == wide(n)).then_some(())?;
            let base = self.inputs.len();
            for (v, t) in fields {
                self.types.argument(t, loops::item(list)?)?;
                self.inputs.push(v);
            }
            let result = self.array(base, list)?;
            self.ssa.finish([result]);
        } else if let Some(((a, _), (b, _))) = self.parts((body, ty)) {
            self.hint(id, (body, ty))?;
            self.ssa.finish([a, b]);
        } else {
            self.ssa.finish([body]);
        }
        if d.signature != 0
            && self.args[self.instances[id].args()]
                .iter()
                .any(|a| matches!(a, Arg::Callback(_)))
        {
            self.check_callbacks(id, body, &file.signature(d)?)?;
        }
        self.summarize_length(id, (body, ty));
        if owned != 0 {
            self.ssa.count_references(owned, pattern);
        }
        if self.ssa.copies {
            self.updates(id);
        }
        if !self.pending && !constant {
            self.instances[id].state |= READY;
        }
        self.pending = pending;
        if let Some(ssa) = self.ssa.resolve(|t| self.types.root(t), false) {
            (self.sink)(id, ssa);
        } else {
            self.deferred.push((id, std::mem::take(&mut self.ssa)));
        }
        self.locals.truncate(self.frame.base);
        self.frame = old;
        Some(())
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
                (index < 64 && ty <= DATA).then_some(())?;
                if ty == DATA {
                    owned |= 1 << index;
                }
            }
            index += self.slots(*arg);
        }
        Some(owned)
    }
}

#[test]
fn limit_specializations_with_unresolved_arguments() {
    use std::fmt::Write;
    let build = |text: &str| {
        let package = crate::modules::load("test.fn", text)?;
        check(&package.index()?, &mut |id, _| assert!(id < 1024))
    };
    let mut defs = String::new();
    let mut calls = String::new();
    for i in 0..258 {
        writeln!(defs, "step{i}(x) -> x").unwrap();
        writeln!(calls, "_ = apply(step{i}, 1.5)").unwrap();
    }
    build(&format!(
        "apply(f, x) -> f(x) + x\n{defs}main!(h) -> (\n{calls}h.exit!(0))"
    ))
    .unwrap();

    for cycle in [
        "f(x) -> (_ = g(f(x)) 0)
         g(x) -> (_ = f(g(x)) 0)
         main!(h) -> h.exit!(U8.wrap(f(1)))",
        "f((a, b)) -> (_ = g((f((a, b)), b)) f((a, b)))
         g((a, b)) -> (_ = f((g((a, b)), b)) g((a, b)))
         main!(h) -> h.exit!(U8.wrap(f((1, 2))))",
    ] {
        let error = build(cycle).unwrap_err();
        assert!(error.starts_with("too many unresolved specializations"));
    }
}
