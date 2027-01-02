//! One token parser. Ordinary calls queue their bodies and emit SSA immediately.
//! A caller finishes a callee first when its result picks a representation.

mod boxed;
mod builders;
mod cases;
mod chains;
mod derive;
mod expectations;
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
    BOOL, END_RECORD, ERRORS, HOST, INT, LAST, NAT, NUM, RECORD, Types, integer, numerals, variable,
};
use super::index::{Constructor, Def, DefId, Index, Type};
use crate::{
    Emitter,
    builder::{Builder, Resolution},
    check::Ty,
    inline::Functions,
    ssa::{FunId, Repr, Tagged, Val, narrow, wide},
};
use boxed::untyped;
pub(crate) use derive::Derived;
use faun_syntax::lex::{Kind, Token};
use rustc_hash::{FxHashMap, FxHashSet};
use std::{cell::OnceCell, mem::ManuallyDrop, rc::Rc};

type Value = (Val, Ty);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Arg {
    Data(Ty),
    Callback(DefId),
    /// What `a` is in `a.zero`, for a type variable of the current function.
    Type(Ty),
}

impl Arg {
    fn map(self, mut f: impl FnMut(Ty) -> Ty) -> Self {
        match self {
            Self::Data(t) => Self::Data(f(t)),
            Self::Type(t) => Self::Type(f(t)),
            Self::Callback(_) => self,
        }
    }

    // An undecided integer and a literal can share the same specialization.
    fn key(self, types: &Types) -> Self {
        self.map(|t| if types.undecided(t) { NUM } else { t })
    }

    /// The value that arrives in `slot`, unless the argument is a function or a type.
    const fn value(self, slot: Val) -> Option<Value> {
        match self {
            Self::Data(t) => Some((slot, t)),
            Self::Callback(_) | Self::Type(_) => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Length {
    Exact(u32),
    Local(Val),
}

// A signature can split tuple arguments and results into separate registers.
#[derive(Default)]
struct TupleCall {
    inputs: bool,
    /// The type of the first field, if each field of the result has a register.
    output: Option<Ty>,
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
    /// The errors that a result can have, if they are known.
    errors: KnownErrors,
    /// The errors of a result that has another result with the same number inside.
    outer: KnownErrors,
    /// What the value in a result can be, if its type is a set that errors use too.
    cases: KnownErrors,
    /// The same for the results in a list or a tuple.
    inner: KnownErrors,
    /// The members of a tuple that this function made. Each can have a more
    /// exact type than the tuple gives it.
    members: std::ops::Range<u32>,
}

const EXPR_DEPTH: u16 = 512;
const STARTED: u16 = 1 << 15;
const READY: u16 = 1 << 14;

struct Instance {
    def: DefId,
    start: u32,
    result: Ty,
    count: u16,
    state: u16, // STARTED, READY, and the number of extra variants
}

impl Instance {
    fn args(&self) -> std::ops::Range<usize> {
        let start = wide(self.start);
        start..start + usize::from(self.count)
    }
}

const ENDS: &str = "this function has to end the program";

#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "facts that don't exclude each other"
)]
struct Frame<'a> {
    file: &'a Index<'a>,
    tokens: &'a [Token],
    at: usize,
    id: usize,
    base: usize,
    known: usize, // first projection in this function
    arity: usize,
    outer: usize, // end of locals a lambda cannot rebind
    /// Whether the current pattern has to match every value.
    certain: bool,
    conditional: bool,
    split_tuples: bool,
    inline: Option<faun_syntax::ast::Arrow>, // the innermost callback
    pending: bool,                           // a callee still has unresolved dependencies
    /// Whether the function can have effects.
    effect: bool,
    /// Whether this reads what `host.run!` calls, where `args` has a value.
    running: bool,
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
            outer: base,
            known: 0,
            effect: false,
            running: false,
            certain: false,
            conditional: false,
            inline: None,
            pending: false,
            split_tuples: false,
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
    /// The expectations to run in place of `main!`.
    tests: Option<&'a [DefId]>,
    /// The sides of the last comparison, if the program writes them.
    sides: Option<(Value, Value)>,
    /// The types of the numbers that calls of one instance share.
    shared: Vec<Ty>,
    /// The records that got a declared type from the names of their fields: the first
    /// definition of the file, the place in it, and the type.
    guesses: Vec<((usize, u32), Ty)>,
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
    /// The type of a callback's result, if another callback's has errors with fields.
    kept: FxHashMap<DefId, Ty>,
    /// What each function that another one takes can take, unless that differs.
    takes: FxHashMap<DefId, Option<Vec<Ty>>>,
    /// What the results of functions without a signature can fail with.
    failures: FxHashMap<usize, u128>,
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
    locals: Vec<(&'a str, Arg, Val)>,
    types: Types,
    /// The words of list items whose types are known.
    items: Vec<(Ty, Rc<[records::ItemWord]>)>,
    library: &'a library::Library,
    layouts: &'a Layouts<'a>,
    heads: Vec<u32>, // first instance + 1, zero if unreachable
    extra: FxHashMap<(DefId, u32, Arg), u32>,
    args: Vec<Arg>,
    instances: Vec<Instance>,
    depth: usize,
    constants: u16,
    /// A reader, its slot argument and the initializer that will decide the slot.
    demands: Vec<(usize, usize)>,
    /// The type of the value that the parser reads, if it is a part of another one.
    held: Option<Ty>,
    /// The functions being read, outermost first, and how many of them were before the
    /// innermost constant.
    active: Vec<usize>,
    outside: usize,
    /// Each call of a function that wasn't ready.
    waits: Vec<(usize, usize)>,
    resolution: Resolution,
    closures: FxHashMap<DefId, Closure>,
    environment: Vec<(&'a str, Arg)>,
    /// The members of the tuples that the functions being checked make.
    members: Vec<Value>,
    tuple_calls: FxHashMap<usize, TupleCall>,
    lists: FxHashMap<Val, ListFacts>,
    ssa: Builder,
    /// Builders to use again, so that they keep their buffers.
    spare: Vec<Builder>,
    deferred: Vec<(usize, Builder)>,
    named_errors: OnceCell<Vec<(&'a str, usize)>>,
    loose_errors: OnceCell<Vec<(&'a str, usize)>>,
    /// The result of each function that has to end the program.
    ending: Vec<Ty>,
    /// Where the last expression written for a type starts, and the type.
    place: (u32, Ty),
    /// The errors that a value at a place can be, where the types don't say.
    place_errors: Option<(u32, Errors)>,
    /// The start of the right side of `==`, and the type of the left one.
    compared: Option<(u32, Ty)>,
    functions: Functions,
    emitter: Option<&'s mut dyn Emitter>,
}

struct Layouts<'a> {
    /// The fields of every declared record, once they contain no schema types.
    declared: OnceCell<Vec<Vec<(&'a str, Ty)>>>,
    /// Constructors for records first seen in an expression.
    shapes: [OnceCell<Constructor<'a>>; crate::check::UNDECLARED],
}

/// Why to check a program again, with the types of all its functions.
#[derive(Default)]
pub(super) struct Retry {
    /// Records whose types inference has to confirm.
    pub(super) guesses: Vec<(usize, u32)>,
    /// Whether calls with numbers of different types share a function, or the program
    /// has an error.
    pub(super) mixed: bool,
    /// Whether an error has a value although no signature says so. What came before it
    /// has no place for the value.
    pub(super) errors: bool,
}

pub(super) fn check(
    files: &[Index<'_>],
    emitter: &mut dyn Emitter,
) -> (Result<Vec<u32>, Diagnostic>, Retry) {
    let file = super::modules::entry(files);
    let entry = file.names.get("main!");
    let entry = entry.filter(|id| id.index().wrapping_sub(file.base) < file.defs.len());
    let start = match (&file.tests, entry) {
        (None, Some(&entry)) => Some(entry),
        (None, None) => None,
        // The last built-in definition stands for the function that runs them.
        (Some(_), _) => DefId::new(files[0].defs.len() - 1),
    };
    let Some(start) = start else {
        return (Err("missing main!".into()), Retry::default());
    };
    // The process ends soon and frees all of this at once.
    let layouts = Layouts {
        declared: OnceCell::new(),
        shapes: [const { OnceCell::new() }; crate::check::UNDECLARED],
    };
    let shared = ManuallyDrop::new((library::Library::new(), layouts));
    let mut p = ManuallyDrop::new(Front::new(files, emitter, &shared.0, &shared.1));
    let valued = p.valued;
    if p.resolve_fields().and_then(|()| p.run(start)).is_none() {
        let retry = Retry {
            guesses: vec![],
            mixed: true,
            errors: p.valued != valued,
        };
        return (Err(p.error()), retry);
    }
    // Recheck the enclosing definition if a callee ignored its lambda argument.
    let mut heads = std::mem::take(&mut p.heads);
    for &id in p.closures.keys() {
        if heads[id.index()] == 0 {
            let (file, d) = p.definition(id);
            if let Some(outer) = file.enclosing(d) {
                heads[outer] = 0;
            }
        }
    }
    // A number that nothing decides is a natural.
    let shared = std::mem::take(&mut p.shared);
    let mut guesses = std::mem::take(&mut p.guesses);
    guesses.retain(|g| p.types.unsure || Types::is_open(p.types.root(g.1)));
    let mut types = shared.into_iter().map(|t| p.types.root(t));
    let retry = Retry {
        guesses: guesses.into_iter().map(|g| g.0).collect(),
        mixed: types.any(|t| t <= LAST && t != NAT),
        errors: p.valued != valued,
    };
    (Ok(heads), retry)
}

fn types(files: &[Index<'_>]) -> Types {
    Types::with_generics(
        files.iter().flat_map(|f| &f.generics).copied().collect(),
        super::modules::entry(files).end().1,
    )
}

impl<'a, 's> Front<'a, 's> {
    #[expect(clippy::too_many_lines, reason = "one line for each field")]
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
            tests: super::modules::entry(files).tests.as_deref(),
            sides: None,
            shared: vec![],
            guesses: vec![],
            inputs: vec![],
            spill: vec![],
            known: vec![],
            rests: vec![],
            joins: vec![],
            attempts: boxed::Attempts::default(),
            valued: files.iter().any(|f| f.error_values),
            kept: FxHashMap::default(),
            takes: FxHashMap::default(),
            failures: FxHashMap::default(),
            unnamed: (false, false),
            unsure: false,
            boxes: FxHashSet::default(),
            varied: FxHashMap::default(),
            loose: false,
            locals: vec![],
            types: types(files),
            items: vec![],
            library,
            layouts,
            heads: vec![0; n],
            extra: FxHashMap::default(),
            args: Vec::with_capacity(n),
            instances: Vec::with_capacity(n),
            depth: 0,
            constants: 0,
            demands: vec![],
            held: None,
            active: vec![],
            outside: 0,
            waits: vec![],
            resolution: Resolution::Defer,
            closures: FxHashMap::default(),
            environment: vec![],
            members: vec![],
            tuple_calls: FxHashMap::default(),
            lists: FxHashMap::default(),
            ssa: Builder::default(),
            spare: vec![],
            deferred: vec![],
            named_errors: OnceCell::new(),
            loose_errors: OnceCell::new(),
            ending: vec![],
            place: (u32::MAX, NUM),
            place_errors: None,
            compared: None,
            functions: Functions::default(),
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
        // The last token was the problem if it's a name, or if it ends the line.
        let between = wide(file.tokens[at - 1].end)..wide(file.tokens[at].start);
        let ended = at + 1 == file.tokens.len()
            || reason.starts_with("unknown name")
            || file.source[between].contains('\n');
        file.error(at - usize::from(ended), reason)
    }

    /// A function with `n` parameters whose result can have any type.
    fn placeholder(&mut self, n: usize) -> Option<DefId> {
        let entry = crate::standard::lookup("placeholder", &format!("given{n}"))?;
        let source = self.library_def(entry)?;
        // Each parameter has its own, since a function has one result type.
        let id = DefId::new(self.heads.len())?;
        self.heads.push(0);
        let closure = Closure {
            source,
            next: None,
            env: 0..0,
            slots: 0,
        };
        self.closures.insert(id, closure);
        Some(id)
    }

    // When a function has no caller its signature can still supply the arguments.
    fn unused(&mut self) -> Option<()> {
        let start = self.instances.len();
        let (mut args, mut bindings) = (std::mem::take(&mut self.spill), Vec::new());
        for n in 0..self.sources {
            let file = self.files[n];
            if file.in_library() {
                continue;
            }
            for (i, d) in file.defs[..file.lambda_start].iter().enumerate() {
                if self.heads[file.base + i] != 0 || !d.closed() {
                    continue;
                }
                let sig = file.signature(*d)?;
                args.clear();
                // Inference checks that a body works for any type, so one is enough here.
                bindings.clear();
                bindings.resize(64, Some(NAT));
                for &t in sig.args {
                    args.extend(if let Type::Callback(start, n) = t {
                        self.placeholder(sig.callback(start, n).0.len())
                            .map(Arg::Callback)
                    } else {
                        Some(Arg::Data(self.resolve(&sig, t, None, &mut bindings)?))
                    });
                }
                if args.len() == sig.args.len() {
                    self.keyed(DefId::new(file.base + i)?, &args)?;
                }
            }
        }
        self.spill = args;
        let mut next = start;
        while next < self.instances.len() {
            if self.instances[next].state & STARTED == 0 {
                self.function(next)?;
                if self.instances[next].args().is_empty() {
                    // Another unused constant can read this one. Nothing emits either.
                    self.instances[next].state |= 1;
                }
            }
            next += 1;
        }
        self.finish_types()
    }

    fn finish_types(&mut self) -> Option<()> {
        self.types.finish()?;
        if self.ending.drain(..).all(|t| self.types.is_never(t)) {
            Some(())
        } else {
            self.types.fail(ENDS)
        }
    }

    fn run(&mut self, entry: DefId) -> Option<()> {
        self.pack_records();
        if self.tests.is_some() {
            self.register(0, entry, &[])?;
        } else {
            self.instance(entry, &mut [Arg::Data(HOST)])?;
        }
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
                while let Some((_, body)) = self.deferred.pop_if(|(id, body)| {
                    body.resolve(&mut self.types, Resolution::Defer)
                        .map(|ssa| self.functions.add(*id, ssa))
                        .is_some()
                }) {
                    self.spare.push(body);
                }
            }
            id = next;
        }
        self.finish_types()?;
        for (id, mut body) in self.deferred.drain(..) {
            if let Some(ssa) = body.resolve(&mut self.types, Resolution::Final) {
                self.functions.add(id, ssa);
            }
        }
        for (i, &(reader, id)) in self.demands.iter().enumerate() {
            let slot = self.instances[id].state & !STARTED;
            self.functions.set_slot(reader, i, slot)?;
        }
        let tagged = self.tagged_types();
        self.functions
            .finish(self.emitter.take()?, &self.types, &tagged);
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
            ERRORS..=END_RECORD => Some(self.files[0]),
            RECORD..ERRORS => {
                let files = &self.files[1..];
                let i = files.partition_point(|f| f.record_base <= t);
                Some(files[i.checked_sub(1)?])
            }
            _ => None,
        }
    }

    /// The types whose values say which constructor they have, if that fits a byte.
    fn tagged_types(&self) -> Tagged {
        let mut tagged = Tagged::default();
        for index in [0, 256] {
            for c in self.files.iter().flat_map(|f| &f.constructors) {
                if c.index == index && c.variants != 1 && self.types.stored(c.ty) == c.ty {
                    tagged.set(c.ty, index == 0);
                    if index != 0 {
                        tagged.leave_out();
                    }
                }
            }
        }
        for (t, template) in (0..ERRORS).rev().zip(self.types.templates()) {
            tagged.set(t, tagged.has(Repr::of(template)));
        }
        tagged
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
                _ => return None,
            }
        }
        Some((id, instance.result))
    }

    /// Whether a call has to have its own instance, because it can decide a number that
    /// it would share with the calls before it. Otherwise note those numbers.
    fn needs_instance(&mut self, id: usize, args: &[Arg], first: usize) -> bool {
        if self.frame.file.in_library() {
            return false;
        }
        let Instance { def, .. } = self.instances[id];
        let prior = self.instances[id].args();
        let count = self.shared.len();
        for (i, at) in prior.enumerate() {
            if let (Arg::Data(x), Arg::Data(y)) = (args[i], self.args[at])
                && self.types.undecided(y)
                && self.types.root(x) != self.types.root(y)
                && !self.implied(def, i, args)
            {
                self.shared.push(y);
            }
        }
        if self.shared.len() == count {
            return false;
        }
        // Few programs need this for their own functions, so that is for a second try.
        let library = self.definition(def).0.in_library();
        let own = library || !self.frame.file.numbers.is_empty() && self.may_repeat(first);
        if own {
            self.shared.truncate(count);
        }
        own
    }

    /// Whether another argument decides the type of a number, as in `set.add(3)`.
    fn implied(&self, def: DefId, i: usize, args: &[Arg]) -> bool {
        let (file, d) = self.definition(def);
        let Some(sig) = file.signature(d) else {
            return false;
        };
        let Type::Variable(name, _) = sig.args[i] else {
            return false;
        };
        let known =
            |arg: &Arg| matches!(*arg, Arg::Data(t) if t <= LAST && t != NUM && !numerals(t));
        let mut all = sig.args.iter().zip(args);
        all.any(|(&t, arg)| known(arg) && sig.uses(t, name))
    }

    /// Whether an argument needs no other instance than one that has `prior`.
    fn fits(&self, def: DefId, i: usize, arg: Arg, prior: Arg) -> bool {
        if arg == prior || arg == prior.key(&self.types) {
            return true;
        }
        let coerces = match (arg, prior) {
            (Arg::Data(NUM), Arg::Data(p)) => integer(p),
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
            matches!(a, Arg::Data(t) if self.types.has_arguments(t))
        }) {
            self.declared_arguments(def, args, callback)?;
            return self.keyed(def, args);
        }
        let (id, t) = self.keyed(def, args)?;
        Some((id, self.vary(id, t)))
    }

    /// The type of one call's result, if each call decides some of it.
    fn vary(&mut self, id: usize, t: Ty) -> Ty {
        if self.types.is_never(t) {
            return self.types.never();
        }
        if self.varied.get(&id) == Some(&false) {
            self.types.varied(t)
        } else {
            t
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
        // A function can call itself with another type, as in `[[1]].inspect()`.
        let known =
            |&arg: &Arg| matches!(arg, Arg::Data(t) if t <= LAST && t != NUM && !numerals(t));
        let other = |(a, b): (&Arg, &Arg)| a != b && known(a) && known(b);
        let recursive = current.def == def
            && (current_args == args
                || Derived::of(def).is_none() && !current_args.iter().zip(args).any(other));
        if recursive && !current_args.iter().zip(args).any(widens) {
            return self.reuse(self.frame.id, args, true);
        }
        let id = self.instances.len();
        if self.varies(def, first) || self.instances[first].args().len() != args.len() {
            return self.register(id, def, args);
        }
        let old = self.specialization_slot(def, args, first, recursive)?;
        if old != id {
            if self.needs_instance(old, args, first) {
                return self.register(id, def, args);
            }
            return self.reuse(old, args, false);
        }
        // Unresolved results in a mutual cycle can keep creating fresh keys.
        let open = |&arg: &Arg| matches!(arg, Arg::Data(t) | Arg::Type(t) if t > LAST);
        if !self.may_repeat(first) && args.iter().any(open) {
            return self.types.fail("too many unresolved specializations");
        }
        self.register(id, def, args)
    }

    /// Whether uses of the result can decide its numbers independently.
    fn varied_result(&self, def: DefId) -> bool {
        let (file, _) = self.definition(def);
        file.varied.contains(&(def.index() - file.base))
    }

    /// Whether each call of a function has its own instance, because the arguments
    /// don't decide the type of the result.
    fn varies(&mut self, def: DefId, first: usize) -> bool {
        if self.varied.get(&first) == Some(&true) {
            return true;
        }
        let number = self.varied_result(def);
        if number && !self.may_repeat(first) {
            self.shared.push(self.instances[first].result);
            return false;
        }
        number
    }

    /// Count another instance of a function. A chain of functions that each call the
    /// last one twice can need too many.
    fn may_repeat(&mut self, first: usize) -> bool {
        let state = &mut self.instances[first].state;
        let few = *state & !(STARTED | READY) < 256;
        *state += u16::from(few);
        few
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
        if d.arity() != args.len() {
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
            _ if id == 0 => self.types.never(),
            Some(Type::Never) => self.types.never(),
            Some(Type::Data(t)) => t.into(),
            _ => self.types.fresh(),
        };
        let start = self.args.len();
        self.args
            .extend(args.iter().map(|arg| arg.map(|t| self.types.parameter(t))));
        self.instances.push(Instance {
            def,
            start: narrow(start),
            count: args.len().try_into().ok()?,
            result,
            state: 0,
        });
        if let Some(sig) = sig {
            self.constrain(id, &sig)?;
        }
        Some((id, result))
    }

    fn slots(&self, arg: Arg) -> usize {
        match arg {
            Arg::Data(t) => usize::from(t != HOST),
            Arg::Type(_) => 0,
            Arg::Callback(def) => self.closures.get(&def).map_or(0, |c| wide(c.slots)),
        }
    }

    fn parameter(&mut self, arg: Arg) {
        match arg {
            Arg::Type(_) | Arg::Data(HOST) => {}
            Arg::Data(t) => {
                self.ssa.value(t);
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

    fn begin_function(&mut self, id: usize, file: &'a Index<'a>, d: Def) -> Option<()> {
        let inst = &self.instances[id];
        let constant = d.arity() == 0 && file.tokens[d.start() + 1].kind == Kind::Eq;
        self.ssa.begin(constant);
        let def = inst.def;
        let split = self.tuple_calls.get(&id).is_some_and(|a| a.inputs);
        self.lists.clear();
        for i in inst.args() {
            let arg = self.args[i];
            if split && let Some(types) = self.tuple_argument(arg) {
                for &ty in &*types {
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
        self.frame.effect = matches!(
            file.tokens[d.start()].kind,
            Kind::EffectIdent | Kind::Bar | Kind::Dot
        );
        self.frame.outer = self.locals.len();
        self.frame.split_tuples = split;
        self.frame.known = self.known.len();
        Some(())
    }

    fn finish_result(&mut self, id: usize, value: Value) -> Option<()> {
        if self.valued
            && self.instances[id].result > LAST
            && let Some(errors) = self.result_errors(value)
        {
            self.failures.insert(id, errors);
        }
        let (body, ty) = self.returned(id, value)?;
        if untyped(ty) {
            let members = self.made_from((body, ty))?;
            self.ssa.finish(members.iter().map(|m| m.0));
            return Some(());
        }
        let result = self.instances[id].result;
        let expected = self.types.root(result);
        let ty = self.settle(ty, expected)?;
        self.types.result(result, ty)?;
        self.ssa.finish([body]);
        Some(())
    }

    fn emit(&mut self, id: usize) {
        if self.emitter.is_none() {
            return;
        }
        if let Some(ssa) = self.ssa.resolve(&mut self.types, self.resolution) {
            self.functions.add(id, ssa);
        } else {
            let next = self.spare.pop().unwrap_or_default();
            self.deferred
                .push((id, std::mem::replace(&mut self.ssa, next)));
        }
    }

    /// Pass the end of a list back to the function as a position in it, and the
    /// start of its result as another list.
    fn split(&mut self, id: usize) {
        let next = |this: &Self| FunId::new(this.instances.len());
        let mut callers = vec![];
        let mut body = id;
        let mut starts = 0;
        let to = next(self);
        if let Some((caller, count)) = self.ssa.walk(FunId::new(id), to, &mut self.types) {
            callers.push((body, caller));
            body = self.copied(id);
            starts = count;
        }
        let to = next(self);
        let this = FunId::new(body);
        if let Some(caller) = self.ssa.collect(this, to, starts, &mut self.types) {
            callers.push((body, caller));
            body = self.copied(id);
        }
        while let Some((id, caller)) = callers.pop() {
            self.emit(body);
            self.ssa = caller;
            body = id;
        }
    }

    /// Another function with the types of `id`.
    fn copied(&mut self, id: usize) -> usize {
        self.instances.push(Instance {
            state: STARTED | READY,
            ..self.instances[id]
        });
        self.instances.len() - 1
    }

    fn function(&mut self, id: usize) -> Option<()> {
        self.instances[id].state |= STARTED;
        let old = self.frame;
        let members = self.members.len();
        let (file, d) = self.definition(self.instances[id].def);
        self.active.push(id);
        self.begin_function(id, file, d)?;
        let value = match Derived::of(self.instances[id].def) {
            _ if id == 0 && self.tests.is_some() => self.expectations()?,
            Some(derived) => self.derive(id, derived)?,
            None => self.clauses(d)?,
        };
        let ends = id == 0 || d.ends();
        if ends && self.attempts.propagates() {
            return self.types.fail(ENDS);
        }
        let value = self.attempted(value, boxed::Attempts::default())?;
        self.returns_declared((file, d), value)?;
        if ends {
            if !variable(self.types.root(value.1)) {
                return self.types.fail(ENDS);
            }
            self.ending.push(value.1);
        }
        if self.valued {
            self.within(self.declared_errors(file, d, d.arity()), value)?;
        }
        self.finish_result(id, value)?;
        self.active.pop();
        if !self.frame.pending && !self.ssa.ssa().constant {
            self.instances[id].state |= READY;
        }
        if self.ssa.splits && self.emitter.is_some() {
            self.split(id);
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
        assert!(build(cycle).unwrap().functions.len() < 16);
    }
}
