//! One token parser. Ordinary calls queue their bodies and emit SSA immediately.
//! A caller finishes a callee first when its result picks a representation.

mod cases;
mod data;
mod host;
mod lists;
pub(super) mod loops;
mod methods;
mod pairs;
mod parse;
mod patterns;
mod records;
mod signature;
mod update;

use super::check::{
    BOOL, DATA, EMPTY, END_LIST, INT, INTS, LAST, NAT, NUM, PAIR, RECORD, TRY_PAIR, TUPLE, Types,
    U8, holds_numerals, integer, numerals,
};
use super::index::{Def, DefId, Index, Type};
use crate::{
    builder::{Builder, Resolution},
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
    outer: usize,  // end of locals a lambda cannot rebind
    pending: bool, // a callee still has unresolved dependencies
    host: Option<&'a str>,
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
            pending: false,
        }
    }
}

#[derive(Default)]
struct Closures<'a> {
    uses: Vec<DefId>,
    variants: Vec<(DefId, DefId)>, // extra lambda definition and its source
    captures: Vec<(std::ops::Range<u32>, u32)>, // environment range and runtime slot count
    environment: Vec<(&'a str, Arg)>,
}

struct Front<'a, 's> {
    files: &'a [Index<'a>],
    frame: Frame<'a>,
    inputs: Vec<Val>,
    spill: Vec<Arg>,
    /// Fields that are already read on every path to this point.
    known: Vec<((Val, u32), Val)>,
    rests: Vec<cases::Rest<'a>>,
    /// Types with a constructor that contains a pointer, or that contain one.
    linked: Vec<bool>,
    consumers: Vec<(usize, u16, crate::standard::Op)>,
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
    resolution: Resolution,
    records: bool,
    closures: Closures<'a>,
    pairs: Vec<(Value, Value)>,
    results: FxHashMap<usize, (Ty, Ty)>, // pair types or a homogeneous tuple's list type and length
    borrowed: FxHashMap<usize, u128>,
    bounds: FxHashMap<Val, Length>, // numeric list SSA value to its length
    // The items of a NUMS value once something reads or computes them. The
    // others hold only numerals.
    items: FxHashMap<Val, Ty>,
    lengths: Vec<Option<Length>>,
    ssa: Builder,
    deferred: Vec<(usize, Builder)>,
    sink: Sink<'s>,
}

pub(super) fn check(files: &[Index<'_>], sink: Sink<'_>) -> Result<Vec<u32>, String> {
    let file = &files[0];
    let entry = *file
        .names
        .get("main!")
        .filter(|&&id| id.index() < file.defs.len())
        .ok_or("missing main!")?;
    let library = patterns::Library::default();
    let mut p = Front::new(files, sink, &library);
    if p.run(entry).is_none() {
        return Err(p.error());
    }
    // Recheck the enclosing definition if a callee ignored its lambda argument.
    for &id in &p.closures.uses {
        if p.heads[id.index()] == 0 {
            let (file, d) = p.definition(id);
            if let Some(outer) = file.enclosing(d) {
                p.heads[outer] = 0;
            }
        }
    }
    Ok(p.heads)
}

impl<'a, 's> Front<'a, 's> {
    fn new(files: &'a [Index<'a>], sink: Sink<'s>, library: &'a patterns::Library) -> Self {
        let n = files.iter().map(|f| f.defs.len()).sum();
        let data = files.iter().find_map(|f| f.data);
        Self {
            files,
            frame: Frame::new(&files[0], 0, 0, 0, 0),
            inputs: vec![],
            spill: vec![],
            known: vec![],
            rests: vec![],
            linked: records::linked(files),
            consumers: vec![],
            locals: vec![],
            types: Types::with_generics(
                files.iter().flat_map(|f| &f.generics).copied().collect(),
                RECORD + narrow(files.iter().map(|f| f.records.len()).sum()),
            ),
            library,
            loaded: vec![],
            heads: vec![0; n],
            extra: FxHashMap::default(),
            args: Vec::with_capacity(n),
            instances: Vec::with_capacity(n),
            depth: 0,
            data,
            constants: 0,
            resolution: Resolution::Defer,
            records: files.iter().any(|f| !f.records.is_empty()),
            closures: Closures::default(),
            pairs: vec![],
            results: FxHashMap::default(),
            borrowed: FxHashMap::default(),
            bounds: FxHashMap::default(),
            items: FxHashMap::default(),
            lengths: vec![],
            ssa: Builder::default(),
            deferred: vec![],
            sink,
        }
    }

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
        let mut next = 0;
        let mut id = 0;
        while next < self.instances.len() {
            next += usize::from(id == next);
            if self.instances[id].state & STARTED == 0 {
                let first = self.instances.len();
                self.function(id)?;
                // Follow one call chain to settle a suspended caller's type.
                // Other callees keep their registration order.
                if self.deferred.last().is_some_and(|p| p.0 == id) {
                    self.ssa = std::mem::take(&mut spare);
                    if first < self.instances.len() {
                        id = first;
                        continue;
                    }
                }
                while let Some((_, body)) = self.deferred.pop_if(|(id, body)| {
                    body.resolve(&mut self.types, Resolution::Defer)
                        .map(|ssa| (self.sink)(*id, ssa))
                        .is_some()
                }) {
                    spare = body;
                }
            }
            id = next;
        }
        self.types.finish()?;
        for (id, mut body) in self.deferred.drain(..) {
            if let Some(ssa) = body.resolve(&mut self.types, Resolution::Final) {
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
        let i = self
            .closures
            .variants
            .partition_point(|(id, _)| id.index() < def);
        self.definition(self.closures.variants[i].1)
    }

    // A numeral and an argument whose uses have yet to decide its type
    // share a specialization. Keep the actual types for checking the body.
    fn key(types: &Types, arg: Arg) -> Arg {
        let key = |t| if types.undecided(t) { NUM } else { t };
        match arg {
            Arg::Data(t) => Arg::Data(key(t)),
            Arg::Pair(a, b) => Arg::Pair(key(a), key(b)),
            Arg::Callback(_) => arg,
        }
    }

    fn reuse(&mut self, id: usize, args: &[Arg], recursive: bool) -> Option<(usize, Ty)> {
        let instance = &self.instances[id];
        let prior = &self.args[instance.args()];
        (args.len() == prior.len()).then_some(())?;
        for (&a, &b) in args.iter().zip(prior) {
            if a == b || !recursive && a == Self::key(&self.types, a) {
                continue;
            }
            match (a, b) {
                (Arg::Data(x), Arg::Data(y)) => self.types.unify(x, y)?,
                (Arg::Pair(x, y), Arg::Pair(z, w)) => {
                    self.types.unify(x, z)?;
                    self.types.unify(y, w)?;
                }
                _ => return None,
            }
        }
        Some((id, instance.result))
    }

    /// Whether an argument needs no other instance than one that has `prior`.
    fn fits(&self, def: DefId, i: usize, arg: Arg, prior: Arg) -> bool {
        if arg == prior {
            return true;
        }
        let numeral = |a, p| a == p || a == NUM && self.types.undecided(p);
        match (arg, prior) {
            (Arg::Data(a), Arg::Data(p)) => {
                numeral(a, p) || {
                    let coerces = match a {
                        NUM => integer(p),
                        a if numerals(a) => holds_numerals(a, p),
                        EMPTY => matches!(p, INTS..=END_LIST),
                        _ => false,
                    };
                    let (file, definition) = self.definition(def);
                    let declared = || file.signature(definition).map(|sig| sig.args[i]);
                    coerces && matches!(declared(), Some(Type::Data(_)))
                }
            }
            (Arg::Pair(a, b), Arg::Pair(left, right)) => numeral(a, left) && numeral(b, right),
            _ => false,
        }
    }

    fn instance(&mut self, def: DefId, args: &[Arg]) -> Option<(usize, Ty)> {
        if args
            .iter()
            .any(|a| matches!(*a, Arg::Data(t) if self.types.has_arguments(t)))
        {
            let args = self.declared_arguments(def, args)?;
            return self.keyed(def, &args);
        }
        self.keyed(def, args)
    }

    fn keyed(&mut self, def: DefId, args: &[Arg]) -> Option<(usize, Ty)> {
        // The first call can share its argument types directly.
        let Some(first) = self.heads[def.index()].checked_sub(1) else {
            let id = self.instances.len();
            self.heads[def.index()] = narrow(id + 1);
            return self.register(id, def, args);
        };
        let first = wide(first);
        let current = &self.instances[self.frame.id];
        // A list of numerals can become a list of one integer type.
        let widens = |(&a, &b): (&Arg, &Arg)| matches!(a, Arg::Data(t) if numerals(t)) && a != b;
        let recursive = current.def == def;
        if recursive && !self.args[current.args()].iter().zip(args).any(widens) {
            return self.reuse(self.frame.id, args, true);
        }
        let id = self.instances.len();
        if self.instances[first].args().len() != args.len() {
            return self.register(id, def, args);
        }
        let old = self.specialization_slot(def, args, first, recursive)?;
        if old != id {
            return self.reuse(old, args, false);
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
        self.register(id, def, args)
    }

    fn specialization_slot(
        &mut self,
        def: DefId,
        args: &[Arg],
        first: usize,
        recursive: bool,
    ) -> Option<usize> {
        let prior = &self.args[self.instances[first].args()];
        let types = &self.types;
        let key = |arg| {
            if recursive {
                arg
            } else {
                Self::key(types, arg)
            }
        };
        let same = |(i, (&arg, &param))| self.fits(def, i, key(arg), param);
        let Some(last) = args.iter().zip(prior).enumerate().rposition(|x| !same(x)) else {
            return Some(first);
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
            suffix = *self.extra.entry((def, suffix, key(arg))).or_insert(next);
        }
        let slot = self.extra.entry((def, suffix, key(args[0])));
        Some(wide(*slot.or_insert(self.instances.len().try_into().ok()?)))
    }

    fn register(&mut self, id: usize, def: DefId, args: &[Arg]) -> Option<(usize, Ty)> {
        let (file, d) = self.definition(def);
        if d.arity() != args.len() + usize::from(id == 0) {
            return self.types.fail(format!(
                "invalid call to {}",
                file.tokens[d.start()].text(file.source)
            ));
        }
        let result = if id == 0 { U8 } else { self.types.fresh() };
        let start = self.args.len();
        // The uses of a numeral decide its type in the whole instance.
        for &arg in args {
            self.args.push(match arg {
                Arg::Data(t) => Arg::Data(self.types.open(t)),
                Arg::Pair(a, b) => Arg::Pair(self.types.open(a), self.types.open(b)),
                arg @ Arg::Callback(_) => arg,
            });
        }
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

    fn slots(&self, arg: Arg) -> usize {
        match arg {
            Arg::Data(_) => 1,
            Arg::Pair(..) => 2,
            Arg::Callback(def) => self
                .closures
                .captures
                .get(def.index())
                .map_or(0, |c| wide(c.1)),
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
        if let Some((env, _)) = self.closures.captures.get(def.index()) {
            for i in env.clone() {
                self.parameter(self.closures.environment[wide(i)].1);
            }
        }
    }

    fn begin_function(&mut self, id: usize, file: &'a Index<'a>, d: Def) -> Option<()> {
        let inst = &self.instances[id];
        let constant =
            d.arity() == 0 && file.tokens[d.start() + 1].kind == faun_syntax::lex::Kind::Eq;
        self.ssa.begin(constant);
        self.ssa.trees = self.data.is_some();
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
        self.known.clear();
        self.pairs.clear();
        self.bounds.clear();
        self.items.clear();
        Some(())
    }

    fn finish_result(&mut self, id: usize, value: Value) -> Option<Value> {
        let (body, ty) = value;
        let result = self.instances[id].result;
        let expected = self.types.root(result);
        let ty = self.settle((body, ty), expected)?;
        self.types.result(result, ty)?;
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
        Some((body, ty))
    }

    fn function(&mut self, id: usize) -> Option<()> {
        self.instances[id].state |= STARTED;
        let old = self.frame;
        let (file, d) = self.definition(self.instances[id].def);
        self.begin_function(id, file, d)?;
        let value = self.clauses(d)?;
        let result = self.finish_result(id, value)?;
        if d.signature != 0
            && self.args[self.instances[id].args()]
                .iter()
                .any(|a| matches!(a, Arg::Callback(_)))
        {
            self.check_callbacks(id, value.0, &file.signature(d)?)?;
        }
        self.summarize_length(id, result);
        if self.ssa.copies {
            self.updates(id);
        }
        if !self.frame.pending && !self.ssa.ssa().constant {
            self.instances[id].state |= READY;
        }
        if let Some(ssa) = self.ssa.resolve(&mut self.types, self.resolution) {
            (self.sink)(id, ssa);
        } else {
            self.deferred.push((id, std::mem::take(&mut self.ssa)));
        }
        self.locals.truncate(self.frame.base);
        self.frame = old;
        Some(())
    }
}

#[test]
fn limit_specializations_with_unresolved_arguments() {
    use std::fmt::Write;
    let build = |text: &str| {
        let package = crate::modules::load("test.fn", text)?;
        check(&package.index(false)?, &mut |id, _| assert!(id < 1024))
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
