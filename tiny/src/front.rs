//! One token parser. Ordinary calls queue their bodies and emit SSA immediately.
//! A caller finishes a callee first when its result picks a representation.

mod boxed;
mod builders;
mod cases;
mod derive;
mod host;
mod inspect;
mod library;
mod lists;
pub(super) mod loops;
mod methods;
mod pairs;
mod parse;
mod records;
mod signature;

use super::Diagnostic;
use super::check::{
    BOOL, EMPTY, END_LIST, END_RECORD, INT, INTS, LAST, NAT, NUM, PAIR, RECORD, TRY_PAIR, TUPLE,
    TUPLES, Types, U8, holds_numerals, integer, numerals,
};
use super::index::{Constructor, Def, DefId, Index, Type};
use crate::{
    Emitter,
    builder::{Builder, Resolution},
    check::Ty,
    share::Program,
    ssa::{FunId, Val, narrow, wide},
};
pub(crate) use derive::Derived;
use faun_syntax::lex::Token;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;

type Value = (Val, Ty); // the number of a pair or tuple indexes `members`

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Arg {
    Data(Ty),
    Pair(Ty, Ty),
    Callback(DefId),
    /// What `a` is in `a.zero`, for a type variable of the current function.
    Type(Ty),
}

impl Arg {
    fn map(self, mut f: impl FnMut(Ty) -> Ty) -> Self {
        match self {
            Self::Data(t) => Self::Data(f(t)),
            Self::Pair(a, b) => Self::Pair(f(a), f(b)),
            Self::Type(t) => Self::Type(f(t)),
            Self::Callback(_) => self,
        }
    }

    // An undecided integer and a literal can share the same specialization.
    fn key(self, types: &Types) -> Self {
        self.map(|t| if types.undecided(t) { NUM } else { t })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Length {
    Exact(u32),
    Parameter(Val),
    Local(Val),
}

// A specialization can split its arguments, return several values or
// preserve a list length. Scalar functions need no entry.
#[derive(Default)]
struct Aggregate {
    fields: bool,
    output: Option<Output>,
}

#[derive(Clone, Copy)]
enum Output {
    Pair(Ty, Ty),
    Record(Ty),
    Array(Ty, u16),
    List(Length),
}

/// A bit for each error, from the lowest for -1, the highest number.
type Errors = u128;

/// An optional set of errors, in the space of a set. No set has every bit.
#[derive(Clone, Copy, Default)]
struct KnownErrors(Errors);

impl KnownErrors {
    const fn new(errors: Errors) -> Self {
        Self(!errors)
    }

    fn get(self) -> Option<Errors> {
        (self.0 != 0).then_some(!self.0)
    }
}

#[derive(Default)]
struct ListFacts {
    length: Option<Length>,
    // The leaf type shared by all nested lists once a use constrains it.
    item: Option<Ty>,
    /// The errors that a result can have, if they are known.
    errors: KnownErrors,
    /// The same for the results in a list or a tuple.
    inner: KnownErrors,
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
    tokens: &'a [Token],
    at: usize,
    id: usize,
    base: usize,
    known: usize, // first projection in this function
    arity: usize,
    fixed: u64,   // parameters with a type supplied by the body
    outer: usize, // end of locals a lambda cannot rebind
    /// Whether the current pattern has to match every value.
    certain: bool,
    fields: bool, // small record parameters arrive one field at a time
    inline: Option<faun_syntax::ast::Arrow>, // the innermost callback
    pending: bool, // a callee still has unresolved dependencies
    host: Option<&'a str>,
}

impl<'a> Frame<'a> {
    fn new(file: &'a Index<'a>, at: usize, id: usize, base: usize, arity: usize) -> Self {
        Self {
            file,
            tokens: &file.tokens,
            at,
            id,
            base,
            arity,
            fixed: 0,
            outer: base,
            known: 0,
            host: None,
            certain: false,
            inline: None,
            pending: false,
            fields: false,
        }
    }
}

// Only lambdas passed as arguments have an environment. Different
// specializations of the enclosing function can need different captures.
struct Closure {
    source: DefId,
    next: Option<DefId>,
    env: std::ops::Range<u32>,
    slots: u32,
}

struct Front<'a, 's> {
    files: Vec<&'a Index<'a>>,
    /// How many files come before the library definitions.
    sources: usize,
    frame: Frame<'a>,
    inputs: Vec<Val>,
    spill: Vec<Arg>,
    /// Fields that are already read on every path to this point.
    known: Vec<((Val, u32), Val)>,
    rests: Vec<cases::Rest<'a>>,
    joins: Vec<cases::Exits>,
    /// What leaves the current function or lambda at each `?`.
    attempts: boxed::Attempts,
    /// Whether some errors have values.
    valued: bool,
    /// Whether a pattern names an error of a result whose errors aren't known.
    unsure: bool,
    /// Whether the program needs the name of an error that reading the input can
    /// return, and whether it handles such an error. The error has no name.
    unnamed: (bool, bool),
    /// Functions whose results go through a type variable.
    boxes: FxHashSet<DefId>,
    /// Instances whose arguments leave some of the result's type open, and whether
    /// the body needs that type. Each call then has its own instance.
    varied: FxHashMap<usize, bool>,
    /// Whether a type variable had no value yet.
    loose: bool,
    consumers: Vec<(usize, u16, crate::standard::Op)>,
    locals: Vec<(&'a str, Arg, Val)>,
    types: Types,
    library: &'a library::Library,
    layouts: &'a Layouts<'a>,
    heads: Vec<u32>, // first instance + 1, zero if unreachable
    extra: FxHashMap<(DefId, u32, Arg), u32>,
    args: Vec<Arg>,
    instances: Vec<Instance>,
    depth: usize,
    constants: u16,
    resolution: Resolution,
    closures: FxHashMap<DefId, Closure>,
    environment: Vec<(&'a str, Arg)>,
    members: Vec<pairs::Member>,
    aggregates: FxHashMap<usize, Aggregate>,
    lists: FxHashMap<Val, ListFacts>,
    ssa: Builder,
    /// Builders to use again, so that they keep their buffers.
    spare: Vec<Builder>,
    deferred: Vec<(usize, Builder)>,
    program: Program,
    emitter: Option<&'s mut dyn Emitter>,
}

struct Layouts<'a> {
    /// The fields of every declared record, once they contain no schema types.
    declared: OnceCell<Vec<Vec<(&'a str, Ty)>>>,
    /// Constructors for records first seen in an expression.
    shapes: [OnceCell<Constructor<'a>>; crate::check::UNDECLARED],
}

pub(super) fn check(
    files: &[Index<'_>],
    emitter: &mut dyn Emitter,
) -> Result<Vec<u32>, Diagnostic> {
    let file = super::modules::entry(files);
    let entry = *file
        .names
        .get("main!")
        .filter(|&&id| id.index().wrapping_sub(file.base) < file.defs.len())
        .ok_or("missing main!")?;
    let library = library::Library::default();
    let layouts = Layouts {
        declared: OnceCell::new(),
        shapes: [const { OnceCell::new() }; crate::check::UNDECLARED],
    };
    let mut p = Front::new(files, emitter, &library, &layouts);
    if p.resolve_fields()
        .map(|()| p.pack_records())
        .and_then(|()| p.run(entry))
        .is_none()
    {
        return Err(p.error());
    }
    // Recheck the enclosing definition if a callee ignored its lambda argument.
    for &id in p.closures.keys() {
        if p.heads[id.index()] == 0 {
            let (file, d) = p.definition(id);
            if let Some(outer) = file.enclosing(d) {
                p.heads[outer] = 0;
            }
        }
    }
    Ok(p.heads)
}

fn types(files: &[Index<'_>]) -> Types {
    Types::with_generics(
        files.iter().flat_map(|f| &f.generics).copied().collect(),
        RECORD + narrow(files.iter().map(|f| f.records.len()).sum()),
    )
}

impl<'a, 's> Front<'a, 's> {
    fn new(
        files: &'a [Index<'a>],
        emitter: &'s mut dyn Emitter,
        library: &'a library::Library,
        layouts: &'a Layouts<'a>,
    ) -> Self {
        let n = files.iter().map(|f| f.defs.len()).sum();
        Self {
            files: files.iter().collect(),
            sources: files.len(),
            frame: Frame::new(super::modules::entry(files), 0, 0, 0, 0),
            inputs: vec![],
            spill: vec![],
            known: vec![],
            rests: vec![],
            joins: vec![],
            attempts: boxed::Attempts::default(),
            valued: files.iter().any(|f| f.error_values),
            unnamed: (false, false),
            unsure: false,
            boxes: FxHashSet::default(),
            varied: FxHashMap::default(),
            loose: false,
            consumers: vec![],
            locals: vec![],
            types: types(files),
            library,
            layouts,
            heads: vec![0; n],
            extra: FxHashMap::default(),
            args: Vec::with_capacity(n),
            instances: Vec::with_capacity(n),
            depth: 0,
            constants: 0,
            resolution: Resolution::Defer,
            closures: FxHashMap::default(),
            environment: vec![],
            members: vec![],
            aggregates: FxHashMap::default(),
            lists: FxHashMap::default(),
            ssa: Builder::default(),
            spare: vec![],
            deferred: vec![],
            program: Program::default(),
            emitter: Some(emitter),
        }
    }

    #[cold]
    fn error(&self) -> Diagnostic {
        let reason = self
            .types
            .error
            .as_deref()
            .unwrap_or("invalid or unsupported expression");
        let Frame { file, at, .. } = self.frame;
        if at == 0 {
            // This error comes after every function.
            return Diagnostic::new(reason);
        }
        // The next token is on another line if the last one was the problem.
        let between = wide(file.tokens[at - 1].end)..wide(file.tokens[at].start);
        let ended = at + 1 == file.tokens.len() || file.source[between].contains('\n');
        file.error(at - usize::from(ended), reason)
    }

    // When a function has no caller its signature can still supply the arguments.
    fn unused(&mut self) -> Option<()> {
        let start = self.instances.len();
        self.emitter = None;
        let mut args = std::mem::take(&mut self.spill);
        for n in 0..self.sources {
            let file = self.files[n];
            if file.in_library() {
                continue;
            }
            'body: for (i, d) in file.defs[..file.lambda_start].iter().enumerate() {
                if self.heads[file.base + i] != 0 || !d.concrete() {
                    continue;
                }
                let sig = file.signature(*d)?;
                args.clear();
                for &t in sig.args {
                    args.push(match t {
                        Type::Pair(a, b) => Arg::Pair(a.into(), b.into()),
                        Type::Callback(..) | Type::Record | Type::Tuple(..) | Type::TryPair(..) => {
                            continue 'body;
                        }
                        _ => Arg::Data(self.resolve(&sig, t, None, &mut vec![])?),
                    });
                }
                self.keyed(DefId::new(file.base + i)?, &args)?;
            }
        }
        self.spill = args;
        let mut next = start;
        while next < self.instances.len() {
            if self.instances[next].state & STARTED == 0 {
                self.function(next)?;
            }
            next += 1;
        }
        self.types.finish()
    }

    fn run(&mut self, entry: DefId) -> Option<()> {
        self.instance(entry, &mut [])?;
        let mut next = 0;
        let mut id = 0;
        while next < self.instances.len() {
            next += usize::from(id == next);
            if self.instances[id].state & STARTED == 0 {
                let first = self.instances.len();
                self.function(id)?;
                // Follow one call chain to settle a suspended caller's type.
                // Other callees keep their registration order.
                if self.deferred.last().is_some_and(|p| p.0 == id) && first < self.instances.len() {
                    id = first;
                    continue;
                }
                let emitter = self.emitter.as_deref_mut()?;
                while let Some((_, body)) = self.deferred.pop_if(|(id, body)| {
                    body.resolve(&mut self.types, Resolution::Defer)
                        .map(|ssa| self.program.add(*id, ssa, emitter))
                        .is_some()
                }) {
                    self.spare.push(body);
                }
            }
            id = next;
        }
        self.types.finish()?;
        for (id, mut body) in self.deferred.drain(..) {
            if let Some(ssa) = body.resolve(&mut self.types, Resolution::Final) {
                self.program.add(id, ssa, self.emitter.as_deref_mut()?);
            }
        }
        self.unused()
    }

    #[inline]
    fn definition(&self, def: DefId) -> (&'a Index<'a>, Def) {
        let file = self.frame.file;
        // An ID from an earlier file wraps past this file's end.
        if let Some(&d) = file.defs.get(def.index().wrapping_sub(file.base)) {
            return (file, d);
        }
        self.external(def)
    }

    /// The file that declares a type. The first file has the built-in ones.
    fn home(&self, t: Ty) -> Option<&'a Index<'a>> {
        match t {
            TUPLES..=END_RECORD => Some(self.files[0]),
            RECORD..TUPLES => {
                let files = &self.files[1..];
                let i = files.partition_point(|f| f.record_base <= t);
                Some(files[i.checked_sub(1)?])
            }
            _ => None,
        }
    }

    fn constructors(&self, t: Ty) -> impl Iterator<Item = &'a Constructor<'a>> + Clone + use<'a> {
        let local = self
            .layouts
            .shapes
            .get(wide(t.wrapping_sub(crate::check::NAMED)));
        let all = local.and_then(OnceCell::get).map_or_else(
            || self.home(t).map_or(&[][..], |f| &f.constructors[..]),
            std::slice::from_ref,
        );
        all.iter().filter(move |c| c.ty == t)
    }

    fn declared_type(&self, t: Ty) -> Option<&'a crate::index::Methods<'a>> {
        self.home(t)?.methods.iter().find(|m| m.ty == t)
    }

    /// The method of a type that the program or the library declares.
    fn method_named(&self, t: Ty, name: &str) -> Option<DefId> {
        self.declared_type(t)?.names.get(name).copied()
    }

    fn external(&self, id: DefId) -> (&'a Index<'a>, Def) {
        let def = id.index();
        let file = self.files[self.files.partition_point(|f| f.base <= def) - 1];
        if let Some(&d) = file.defs.get(def - file.base) {
            return (file, d);
        }
        self.definition(self.closures[&id].source)
    }

    fn reuse(&mut self, id: usize, args: &[Arg], recursive: bool) -> Option<(usize, Ty)> {
        let instance = &self.instances[id];
        let prior = &self.args[instance.args()];
        (args.len() == prior.len()).then_some(())?;
        for (&a, &b) in args.iter().zip(prior) {
            if a == b || !recursive && a == a.key(&self.types) {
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
        if arg == prior || arg == prior.key(&self.types) {
            return true;
        }
        let coerces = match (arg, prior) {
            (Arg::Data(NUM), Arg::Data(p)) => integer(p),
            (Arg::Data(EMPTY), Arg::Data(INTS..=END_LIST)) => true,
            (Arg::Data(a), Arg::Data(p)) => holds_numerals(a, p),
            _ => false,
        };
        if !coerces {
            return false;
        }
        let (file, d) = self.definition(def);
        file.signature(d)
            .is_some_and(|sig| matches!(sig.args[i], Type::Data(_)))
    }

    fn instance(&mut self, def: DefId, args: &mut [Arg]) -> Option<(usize, Ty)> {
        let callback = args.iter().any(|a| matches!(a, Arg::Callback(_)));
        if args.iter().any(|&a| {
            // What a callback returns can decide the items of an empty list.
            matches!(a, Arg::Data(t) if callback && t == EMPTY || self.types.has_arguments(t))
        }) {
            self.declared_arguments(def, args, callback)?;
            return self.keyed(def, args);
        }
        let (id, t) = self.keyed(def, args)?;
        Some((id, self.vary(id, t)))
    }

    /// The type of one call's result, if each call decides some of it.
    fn vary(&mut self, id: usize, t: Ty) -> Ty {
        if self.varied.get(&id) == Some(&false) {
            self.types.varied(t)
        } else {
            t
        }
    }

    /// Mark a finished function. Without a signature, its arguments can leave some
    /// of its result's type open, as in `lost(text) -> Failed(text)`.
    fn ready(&mut self, id: usize) {
        self.instances[id].state |= READY;
        let instance = &self.instances[id];
        let open = self.generic(id, instance.result)
            && self.types.unsettled(instance.result)
            && !self.args[instance.args()].iter().any(|&arg| match arg {
                Arg::Data(t) => crate::check::variable(t) || self.types.unsettled(t),
                _ => true,
            });
        if open {
            self.varied.insert(id, false);
        }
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
        // Comparing a tuple can compare a tuple inside it.
        let current_args = &self.args[current.args()];
        let recursive = current.def == def && (Derived::of(def).is_none() || current_args == args);
        if recursive && !current_args.iter().zip(args).any(widens) {
            return self.reuse(self.frame.id, args, true);
        }
        let id = self.instances.len();
        if self.varied.get(&first) == Some(&true) {
            return self.register(id, def, args);
        }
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
            Arg::Data(t) | Arg::Type(t) => t > LAST,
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
        let key = |arg: Arg| if recursive { arg } else { arg.key(&self.types) };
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
        if d.arity() != args.len() + usize::from(id == 0 && d.signature == 0) {
            return self.types.fail(format!(
                "invalid call to {}",
                file.tokens[d.start()].text(file.source)
            ));
        }
        let sig = file.signature(d);
        if d.signature != 0 && sig.is_none() {
            return self.types.fail("unsupported or mismatched signature");
        }
        let result = match sig.as_ref().map(|s| s.result) {
            _ if id == 0 => U8,
            Some(Type::Data(t)) => t.into(),
            Some(Type::Pair(..)) => PAIR,
            Some(Type::TryPair(..)) => TRY_PAIR,
            Some(Type::Tuple(..)) => TUPLE,
            _ => self.types.fresh(),
        };
        let start = self.args.len();
        self.args
            .extend(args.iter().map(|arg| arg.map(|t| self.types.open(t))));
        self.instances.push(Instance {
            def,
            start: narrow(start),
            count: args.len().try_into().ok()?,
            result,
            state: if args.len() > 1 && d.signature == 0 {
                Self::forward(file, d, args).unwrap_or(0)
            } else {
                0
            },
        });
        if let Some(sig) = sig {
            self.constrain(id, &sig)?;
        }
        Some((id, result))
    }

    fn slots(&self, arg: Arg) -> usize {
        match arg {
            Arg::Data(_) => 1,
            Arg::Type(_) => 0,
            Arg::Pair(..) => 2,
            Arg::Callback(def) => self.closures.get(&def).map_or(0, |c| wide(c.slots)),
        }
    }

    fn parameter(&mut self, arg: Arg) {
        match arg {
            Arg::Type(_) => {}
            Arg::Data(t) => {
                self.ssa.value(t);
            }
            Arg::Pair(a, b) => {
                self.ssa.value(a);
                self.ssa.value(b);
            }
            Arg::Callback(def) => {
                if let Some(c) = self.closures.get(&def) {
                    for i in c.env.clone() {
                        self.parameter(self.environment[wide(i)].1);
                    }
                }
            }
        }
    }

    fn scalar(&self, t: Ty) -> bool {
        crate::check::scalar(t) || self.types.undecided(t)
    }

    fn declare_argument(&mut self, errors: Option<Errors>, v: Val, arg: Arg) -> Option<()> {
        match arg {
            Arg::Data(t) => self.declare_errors(errors, &[(v, t)]),
            Arg::Pair(a, b) => self.declare_errors(errors, &[(v, a), (v + 1, b)]),
            Arg::Callback(_) | Arg::Type(_) => Some(()),
        }
    }

    fn begin_function(&mut self, id: usize, file: &'a Index<'a>, d: Def) -> Option<()> {
        let inst = &self.instances[id];
        let constant =
            d.arity() == 0 && file.tokens[d.start() + 1].kind == faun_syntax::lex::Kind::Eq;
        self.ssa.begin(constant);
        let def = inst.def;
        let split = self.aggregates.get(&id).is_some_and(|a| a.fields);
        self.lists.clear();
        for (n, i) in inst.args().enumerate() {
            let arg = self.args[i];
            let v = Val::new(self.ssa.ssa().repr.len());
            if d.fails() {
                self.declare_argument(self.declared_errors(file, d, n), v, arg)?;
            }
            if split && let Arg::Data(t @ RECORD..=END_RECORD) = arg {
                for &(_, ty) in self.fields(t)? {
                    self.ssa.value(ty);
                }
            } else {
                self.parameter(arg);
            }
        }
        let base = self.locals.len();
        self.name_types(id, file, d)?;
        if self.closures.contains_key(&def) {
            for i in self.closures[&def].env.clone() {
                let (name, arg) = self.environment[wide(i)];
                self.locals
                    .push((name, arg, Val::new(self.ssa.ssa().repr.len())));
                self.parameter(arg);
            }
        }
        self.frame = Frame::new(file, d.start() + 2, id, base, self.ssa.entry());
        self.frame.outer = self.locals.len();
        self.frame.fields = split;
        self.frame.known = self.known.len();
        Some(())
    }

    fn finish_result(&mut self, id: usize, value: Value) -> Option<Value> {
        let (body, ty) = self.returned(id, value)?;
        let result = self.instances[id].result;
        let expected = self.types.root(result);
        let ty = self.settle((body, ty), expected)?;
        self.types.result(result, ty)?;
        if self.types.root(ty) == TUPLE {
            let Output::Array(list, n) = self.aggregates.get(&id)?.output? else {
                return None;
            };
            let fields = self.components(body);
            (fields.len() == usize::from(n)).then_some(())?;
            let base = self.inputs.len();
            for i in fields {
                let field = self.members[i];
                (i == body.index() || field.width == 0).then_some(())?;
                self.types.argument(field.value.1, loops::item(list)?)?;
                self.inputs.push(field.value.0);
            }
            let result = self.array(base, list)?;
            self.ssa.finish([result]);
        } else if matches!(ty, PAIR | TRY_PAIR) {
            let ((a, _), (b, _)) = self.parts(body);
            self.hint(id, (body, ty))?;
            self.ssa.finish([a, b]);
        } else if matches!(expected, RECORD..=END_RECORD)
            && let Some(Output::Record(_)) = self.aggregates.get(&id).and_then(|a| a.output)
        {
            let fields = self.fields(expected)?;
            let mut values = [Val::NONE; 3];
            for (i, &(_, t)) in fields.iter().enumerate() {
                values[i] = self.ssa.field(body, i, t);
            }
            self.ssa.finish(values.into_iter().take(fields.len()));
        } else {
            self.ssa.finish([body]);
        }
        Some((body, ty))
    }

    fn emit(&mut self, id: usize) {
        let Some(emitter) = self.emitter.as_deref_mut() else {
            return;
        };
        if let Some(ssa) = self.ssa.resolve(&mut self.types, self.resolution) {
            self.program.add(id, ssa, emitter);
        } else {
            let next = self.spare.pop().unwrap_or_default();
            self.deferred
                .push((id, std::mem::replace(&mut self.ssa, next)));
        }
    }

    /// Pass the end of a list back to the function as a position in it.
    fn walk(&mut self, id: usize) {
        let walker = self.instances.len();
        let caller = self
            .ssa
            .walk(FunId::new(id), FunId::new(walker), &self.types);
        if let Some(caller) = caller {
            self.instances.push(Instance {
                state: STARTED | READY,
                ..self.instances[id]
            });
            self.emit(walker);
            self.ssa = caller;
        }
    }

    fn function(&mut self, id: usize) -> Option<()> {
        self.instances[id].state |= STARTED;
        let old = self.frame;
        let members = self.members.len();
        let (file, d) = self.definition(self.instances[id].def);
        self.begin_function(id, file, d)?;
        if id == 0 || d.signature != 0 || file.in_library() {
            self.frame.fixed = u64::MAX;
        }
        let value = match Derived::of(self.instances[id].def) {
            Some(derived) => self.derive(id, derived)?,
            None => self.clauses(d)?,
        };
        if self.ssa.bounds.len() > 1 {
            self.check_bounds()?;
        }
        self.returns_declared((file, d), value)?;
        let value = self.attempted(value, boxed::Attempts::default())?;
        if self.valued {
            self.within(self.declared_errors(file, d, d.arity()), value)?;
        }
        let result = self.finish_result(id, value)?;
        self.summarize_length(id, result);
        if !self.frame.pending && !self.ssa.ssa().constant {
            self.ready(id);
        }
        for (&v, facts) in &self.lists {
            if let Some(item) = facts.item {
                self.ssa.list(v, item);
            }
        }
        if self.ssa.suffixes && self.emitter.is_some() {
            self.walk(id);
        }
        self.emit(id);
        self.locals.truncate(self.frame.base);
        self.known.truncate(self.frame.known);
        self.members.truncate(members);
        self.frame = old;
        Some(())
    }
}

#[test]
fn limit_specializations_with_unresolved_arguments() {
    use std::fmt::Write;
    let build = |text: &str| crate::verify::build("test.fn", text);
    let mut defs = String::new();
    let mut calls = String::new();
    for i in 0..258 {
        writeln!(defs, "step{i}(x) -> x").unwrap();
        writeln!(calls, "_ = apply(step{i}, 1.5)").unwrap();
    }
    let program = build(&format!(
        "apply(f, x) -> f(x) + x\n{defs}main!(h) -> (\n{calls}h.exit!(0))"
    ))
    .unwrap();
    assert!(program.functions.len() < 1024);

    let program = build(
        "Box(a) : [Box(a)]
         f : (Box(a), a, a -> a) -> Box(a)
         f(state, x, change) -> g(state, change(x), change)
         g : (Box(a), a, a -> a) -> Box(a)
         g(state, x, change) -> f(state, change(x), change)
         main!(h) -> (_ = f(Box(0), 0, .add(1)) h.exit!(0))",
    )
    .unwrap();
    assert!(program.functions.len() < 16);

    for cycle in [
        "f(x) -> (_ = g(f(x)) 0)
         g(x) -> (_ = f(g(x)) 0)
         main!(h) -> h.exit!(U8.wrap(f(1)))",
        "f((a, b)) -> (_ = g((f((a, b)), b)) f((a, b)))
         g((a, b)) -> (_ = f((g((a, b)), b)) g((a, b)))
         main!(h) -> h.exit!(U8.wrap(f((1, 2))))",
    ] {
        let error = build(cycle).unwrap_err();
        assert!(
            error
                .message
                .starts_with("too many unresolved specializations")
        );
    }
}
