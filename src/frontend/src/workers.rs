//! Gives a body to what a target declares and only the compiler can write:
//! starting a function on another thread, and writing any value as bytes.
//!
//! A program has no functions to store, so a thread is not passed one. It
//! starts the program's entry again, and the entry first asks which worker it
//! runs as: zero is the program itself, and each call of `start_worker!` in
//! the specialized program has a number of its own.
//!
//! A function may capture values, as a call of it is specialized to them. They
//! are packed as the worker starts and unpacked in its entry.
//!
//! `pack` writes a value's tags and numbers in order, and `unpack` reads them
//! back, so what crosses between two heaps is bytes, and no count is shared.
//! A list of numbers crosses as the bytes it lies in.
//!
//! This runs after resources are checked, since a value that contains one is
//! given up by `pack` and is whole again after `unpack`.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use num_bigint::BigUint;

use crate::Symbol;
use crate::callbacks::Passed;
use crate::context::Context;
use crate::diagnostic::{ModuleSite, PassError, defect};
use crate::first_order::{self as d, ExprKind};
use crate::hir::LocalId;
use crate::literal::Sign;
use crate::specialize::{FunctionKey, Instance, Pattern, Signature, Type, TypeKind};

/// Replace each declaration this module writes by its body, and where one
/// starts a worker, the entry by one that asks which worker it is.
pub(crate) fn lower(
    mut program: d::Program,
    passed: &Passed,
    cx: &mut Context,
) -> Result<d::Program, PassError> {
    if passed.is_empty() {
        return Ok(program);
    }
    let functions = std::mem::take(&mut program.functions);
    let mut writer = Writer::new(program, cx);
    let mut workers = Vec::new();
    for mut function in functions {
        if let d::Definition::External(provider) = function.definition
            && let Some(passed) = passed.get(&function.key)
        {
            function.definition = writer.written(provider, &function, passed, &mut workers)?;
        }
        writer.program.functions.push(function);
    }
    if writer.can_start(&workers) {
        writer.entry(&workers)?;
    }
    while let Some(part) = writer.waiting.pop() {
        let function = writer.part(part)?;
        writer.program.functions.push(function);
    }
    Ok(writer.program)
}

struct Worker {
    /// The `start_worker!` that starts it.
    start: FunctionKey,
    run: FunctionKey,
    /// Reads the bytes of what `run` captured from what the worker was sent.
    captured: FunctionKey,
    leaves: Leaves,
    site: ModuleSite,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Direction {
    Pack,
    Unpack,
}

/// How numbers and bytes are written or read, as the declaration was passed.
#[derive(Clone)]
struct Leaves {
    number: FunctionKey,
    bytes: FunctionKey,
    /// `%`, by which a number read for a word is known to fit it.
    remainder: Option<FunctionKey>,
}

/// The routines that count the numbers of one size in bytes, and read them.
#[derive(Clone, Copy)]
struct Block {
    count: &'static str,
    read: &'static str,
}

const WORDS: Block = Block {
    count: "count_words",
    read: "words_of_bytes",
};
const HALF_WORDS: Block = Block {
    count: "count_half_words",
    read: "half_words_of_bytes",
};

struct Part {
    key: FunctionKey,
    direction: Direction,
    ty: Type,
    leaves: Leaves,
    site: ModuleSite,
}

struct Writer<'a> {
    program: d::Program,
    cx: &'a mut Context,
    nat: Type,
    bytes: Type,
    parts: HashMap<(Direction, Type), FunctionKey>,
    waiting: Vec<Part>,
}

/// One case of a type: its constructor, if it has one, and its fields.
struct Case {
    constructor: Shape,
    fields: Vec<Type>,
}

enum Shape {
    Constructor(Symbol),
    Record(Vec<Symbol>),
    Tuple,
}

impl Case {
    fn pattern(&self, locals: Vec<Pattern>) -> Pattern {
        match &self.constructor {
            Shape::Constructor(name) => Pattern::Constructor(*name, locals),
            Shape::Record(names) => Pattern::Record(names.iter().copied().zip(locals).collect()),
            Shape::Tuple => Pattern::Product(locals),
        }
    }

    fn build(&self, fields: Vec<d::Expr>) -> ExprKind {
        match &self.constructor {
            Shape::Constructor(name) => ExprKind::Construct(*name, fields),
            Shape::Record(names) => ExprKind::Record(names.iter().copied().zip(fields).collect()),
            Shape::Tuple => ExprKind::Tuple(fields),
        }
    }
}

impl<'a> Writer<'a> {
    fn new(program: d::Program, cx: &'a mut Context) -> Self {
        let byte = Type::named(cx.prelude.u8_, Vec::new());
        Self {
            nat: Type::named(cx.prelude.nat, Vec::new()),
            bytes: Type::named(cx.prelude.list, vec![byte]),
            program,
            cx,
            parts: HashMap::default(),
            waiting: Vec::new(),
        }
    }

    /// The body of `function`, which a target declares as `provider` and which
    /// is passed the definitions `passed`.
    fn written(
        &mut self,
        provider: Symbol,
        function: &d::Function,
        passed: &[FunctionKey],
        workers: &mut Vec<Worker>,
    ) -> Result<d::Definition, PassError> {
        let site = function.site;
        match self.cx.symbols.text(provider) {
            "start_worker!" => {
                let [run, start, captured, pack @ .., number, bytes, remainder] = passed else {
                    return Err(defect("a worker is started with nine functions").at(site));
                };
                workers.push(Worker {
                    start: function.key.clone(),
                    run: run.clone(),
                    captured: captured.clone(),
                    leaves: Leaves {
                        number: number.clone(),
                        bytes: bytes.clone(),
                        remainder: Some(remainder.clone()),
                    },
                    site,
                });
                self.start(workers.len(), &function.key, start, pack, site)
            }
            "pack" => self.whole(Direction::Pack, &function.key, passed, site),
            "unpack" => self.whole(Direction::Unpack, &function.key, passed, site),
            _ => Err(defect("a routine is passed a function").at(site)),
        }
    }

    fn external(
        &mut self,
        name: &str,
        parameters: Vec<Type>,
        result: Type,
        site: ModuleSite,
    ) -> FunctionKey {
        let provider = self.cx.symbols.intern(name);
        let key = FunctionKey {
            name: provider,
            signature: Signature { parameters, result },
            instance: Instance::Written,
        };
        let functions = &mut self.program.functions;
        if !functions.iter().any(|function| function.key == key) {
            functions.push(d::Function {
                key: key.clone(),
                site,
                captured: 0,
                definition: d::Definition::External(provider),
            });
        }
        key
    }

    /// `start_worker!(captures…, parcel)` starts a thread with the worker's
    /// number, the parcel and the packed captures.
    fn start(
        &mut self,
        number: usize,
        key: &FunctionKey,
        start: &FunctionKey,
        pack: &[FunctionKey],
        site: ModuleSite,
    ) -> Result<d::Definition, PassError> {
        let [pack_number, pack_bytes] = pack else {
            return Err(defect("a worker is started with how to pack two leaves").at(site));
        };
        let leaves = Leaves {
            number: pack_number.clone(),
            bytes: pack_bytes.clone(),
            remainder: None,
        };
        let parameters = &key.signature.parameters;
        let nil = ExprKind::Construct(self.cx.prelude.list_nil, Vec::new());
        let mut packed = expr(site, self.bytes, nil);
        for (at, &ty) in (0..).zip(&parameters[..parameters.len() - 1]) {
            if self.nothing(ty, site, &mut Vec::new())?.is_none() {
                let field = self.key(Direction::Pack, ty, &leaves, site);
                packed = call(site, &field, vec![local(site, ty, at), packed]);
            }
        }
        let number = expr(site, self.nat, ExprKind::Natural(number.into()));
        let last = parameters.len() - 1;
        let parcel = local(
            site,
            parameters[last],
            u32::try_from(last).expect("few captures"),
        );
        let result = call(site, start, vec![number, parcel, packed]);
        Ok(body(site, binds(parameters.len()), Vec::new(), result))
    }

    /// Whether the program's entry can reach a call that starts a worker. The
    /// entry of a package's tests cannot, since expectations have no effects,
    /// although `main!` is in the program too. The target then sets up no
    /// thread that could ask which worker it is.
    fn can_start(&self, workers: &[Worker]) -> bool {
        let Some(entry) = &self.program.entry else {
            return false;
        };
        let functions: HashMap<_, _> = (self.program.functions.iter())
            .map(|function| (&function.key, &function.definition))
            .collect();
        let mut seen = HashSet::from_iter([entry]);
        let mut waiting = vec![entry];
        while let Some(key) = waiting.pop() {
            if workers.iter().any(|worker| worker.start == *key) {
                return true;
            }
            let Some(d::Definition::Body(clauses)) = functions.get(key) else {
                continue;
            };
            for expression in clauses.iter().flat_map(d::Clause::exprs) {
                expression.for_each_within(&mut |inner| {
                    if let ExprKind::DirectCall(called, _) = &inner.kind
                        && seen.insert(called)
                    {
                        waiting.push(called);
                    }
                });
            }
        }
        false
    }

    /// The program's entry, which runs what its thread was started for.
    fn entry(&mut self, workers: &[Worker]) -> Result<(), PassError> {
        let Some(entry) = self.program.entry.clone() else {
            return Ok(());
        };
        let site = workers[0].site;
        let worker = self.external("worker!", Vec::new(), self.nat, site);
        let sent = *workers[0]
            .run
            .signature
            .parameters
            .last()
            .expect("what is sent");
        let parcel = self.external("parcel!", Vec::new(), sent, site);
        let mut arms = Vec::new();
        let mut next = 0;
        for (at, worker) in workers.iter().enumerate() {
            arms.push(d::Arm {
                rows: vec![row(number(at + 1))],
                body: self.work(worker, &parcel, &mut next)?,
            });
        }
        arms.push(d::Arm {
            rows: vec![row(Pattern::Wild)],
            body: call(site, &entry, Vec::new()),
        });
        let which = call(site, &worker, Vec::new());
        let result = entry.signature.result;
        let result = expr(site, result, ExprKind::Match(Box::new(which), arms));
        let key = FunctionKey {
            name: self.cx.symbols.intern("start worker or main!"),
            signature: entry.signature,
            instance: Instance::Written,
        };
        self.program.functions.push(d::Function {
            key: key.clone(),
            site,
            captured: 0,
            definition: body(site, Vec::new(), Vec::new(), result),
        });
        self.program.entry = Some(key);
        Ok(())
    }

    /// What the thread of `worker` does with what it was started with, with
    /// locals from `next` on.
    fn work(
        &mut self,
        worker: &Worker,
        parcel: &FunctionKey,
        next: &mut u32,
    ) -> Result<d::Expr, PassError> {
        let Worker {
            run,
            captured,
            leaves,
            site,
            ..
        } = worker;
        let site = *site;
        let mut fresh = || {
            *next += 1;
            *next - 1
        };
        let (sent, mut rest) = (fresh(), fresh());
        let given = local(site, parcel.signature.result, sent);
        let mut bindings = vec![
            bound(bind(sent), call(site, parcel, Vec::new())),
            bound(bind(rest), call(site, captured, vec![given.clone()])),
        ];
        let mut arguments = Vec::new();
        let parameters = &run.signature.parameters;
        for &ty in &parameters[..parameters.len() - 1] {
            if let Some(nothing) = self.nothing(ty, site, &mut Vec::new())? {
                arguments.push(nothing);
                continue;
            }
            let key = self.key(Direction::Unpack, ty, leaves, site);
            let (value, after) = (fresh(), fresh());
            let read = call(site, &key, vec![local(site, self.bytes, rest)]);
            bindings.push(bound(pair_of(value, after), read));
            arguments.push(local(site, ty, value));
            rest = after;
        }
        arguments.push(given);
        let result = call(site, run, arguments);
        let ty = result.ty;
        let block = d::Body { bindings, result };
        Ok(expr(site, ty, ExprKind::Block(Box::new(block))))
    }

    /// The one value of `ty`, if it has only one, as a capability does.
    /// `within` is the types being asked about, since a type that contains
    /// itself has no such value.
    fn nothing(
        &self,
        ty: Type,
        site: ModuleSite,
        within: &mut Vec<Type>,
    ) -> Result<Option<d::Expr>, PassError> {
        if ty == self.nat || ty == self.bytes || within.contains(&ty) {
            return Ok(None);
        }
        let cases = self.cases(ty, site)?;
        let [case] = cases.as_slice() else {
            return Ok(None);
        };
        within.push(ty);
        let mut fields = Vec::new();
        for &field in &case.fields {
            match self.nothing(field, site, within)? {
                Some(field) => fields.push(field),
                None => return Ok(None),
            }
        }
        within.pop();
        Ok(Some(expr(site, ty, case.build(fields))))
    }

    fn cases(&self, ty: Type, site: ModuleSite) -> Result<Vec<Case>, PassError> {
        Ok(match ty.kind() {
            TypeKind::Record(fields) => vec![Case {
                constructor: Shape::Record(fields.iter().map(|(name, _)| *name).collect()),
                fields: fields.iter().map(|(_, ty)| *ty).collect(),
            }],
            TypeKind::Tuple(members) => vec![Case {
                constructor: Shape::Tuple,
                fields: members.clone(),
            }],
            _ => ty
                .constructors(&self.program.data, &self.cx.symbols)
                .map_err(|cause| cause.at(site))?
                .into_iter()
                .map(|(name, fields)| Case {
                    constructor: Shape::Constructor(name),
                    fields,
                })
                .collect(),
        })
    }

    fn whole(
        &mut self,
        direction: Direction,
        key: &FunctionKey,
        passed: &[FunctionKey],
        site: ModuleSite,
    ) -> Result<d::Definition, PassError> {
        let ty = match direction {
            Direction::Pack => Some(key.signature.parameters[0]),
            Direction::Unpack => key
                .signature
                .result
                .members()
                .and_then(|members| members.first().copied()),
        };
        let ty = ty.ok_or_else(|| defect("`unpack` returns a pair").at(site))?;
        let leaves = Leaves {
            number: passed[0].clone(),
            bytes: passed[1].clone(),
            remainder: passed.get(2).cloned(),
        };
        let part = self.key(direction, ty, &leaves, site);
        let parameters = &key.signature.parameters;
        let arguments = (0..).zip(parameters).map(|(at, &ty)| local(site, ty, at));
        let result = call(site, &part, arguments.collect());
        Ok(body(site, binds(parameters.len()), Vec::new(), result))
    }

    /// How many bits `ty` has, if it is a word of the standard library's,
    /// which are types around a natural.
    fn word_bits(&self, ty: Type) -> Option<u32> {
        let TypeKind::Named(name, _) = ty.kind() else {
            return None;
        };
        let word = self.cx.prelude.words.iter().find(|word| word.ty == *name)?;
        word.name.strip_prefix('U')?.parse().ok()
    }

    /// How a list of type `ty` is copied as one block, where its elements are
    /// words of a size that is copied so, or types around one, as a float is.
    fn block(&self, ty: Type, site: ModuleSite) -> Result<Option<Block>, PassError> {
        let TypeKind::Named(name, elements) = ty.kind() else {
            return Ok(None);
        };
        let &[mut element] = elements.as_slice() else {
            return Ok(None);
        };
        if *name != self.cx.prelude.list {
            return Ok(None);
        }
        loop {
            match self.word_bits(element) {
                Some(64) => return Ok(Some(WORDS)),
                Some(32) => return Ok(Some(HALF_WORDS)),
                Some(_) => return Ok(None),
                None => {}
            }
            if !matches!(element.kind(), TypeKind::Named(..)) || element == self.nat {
                return Ok(None);
            }
            match self.cases(element, site)?.as_slice() {
                [Case { fields, .. }] if fields.len() == 1 => element = fields[0],
                _ => return Ok(None),
            }
        }
    }

    /// What packs or unpacks a value of `ty`.
    fn key(
        &mut self,
        direction: Direction,
        ty: Type,
        leaves: &Leaves,
        site: ModuleSite,
    ) -> FunctionKey {
        if ty == self.nat {
            return leaves.number.clone();
        }
        if ty == self.bytes {
            return leaves.bytes.clone();
        }
        if let Some(key) = self.parts.get(&(direction, ty)) {
            return key.clone();
        }
        let signature = match direction {
            Direction::Pack => Signature {
                parameters: vec![ty, self.bytes],
                result: self.bytes,
            },
            Direction::Unpack => Signature {
                parameters: vec![self.bytes],
                result: Type::new(TypeKind::Tuple(vec![ty, self.bytes])),
            },
        };
        let name = match direction {
            Direction::Pack => "pack value",
            Direction::Unpack => "unpack value",
        };
        let key = FunctionKey {
            name: self.cx.symbols.intern(name),
            signature,
            instance: Instance::Written,
        };
        self.parts.insert((direction, ty), key.clone());
        self.waiting.push(Part {
            key: key.clone(),
            direction,
            ty,
            leaves: leaves.clone(),
            site,
        });
        key
    }

    fn part(&mut self, part: Part) -> Result<d::Function, PassError> {
        let definition = if let Some(block) = self.block(part.ty, part.site)? {
            match part.direction {
                Direction::Pack => self.pack_block(&part),
                Direction::Unpack => self.unpack_block(&part, block),
            }
        } else {
            let cases = self.cases(part.ty, part.site)?;
            match part.direction {
                Direction::Pack => self.pack(&part, &cases),
                Direction::Unpack => self.unpack(&part, &cases),
            }
        };
        Ok(d::Function {
            key: part.key,
            site: part.site,
            captured: 0,
            definition,
        })
    }

    /// Append how many bytes a list lies in, and those.
    fn pack_block(&mut self, part: &Part) -> d::Definition {
        let [list, out, length, with_length, packed] = [0, 1, 2, 3, 4];
        let (site, bytes, nat) = (part.site, self.bytes, self.nat);
        let filled = Type::new(TypeKind::Tuple(vec![bytes, nat]));
        let measure = self.external("size_in_bytes", vec![part.ty], nat, site);
        let append = self.external("append_numbers", vec![part.ty, bytes, nat], filled, site);
        let list = || local(site, part.ty, list);
        let length_of_list = || local(site, nat, length);
        let sized = vec![length_of_list(), local(site, bytes, out)];
        let appended = vec![list(), local(site, bytes, with_length), length_of_list()];
        let bindings = vec![
            bound(bind(length), call(site, &measure, vec![list()])),
            bound(bind(with_length), call(site, &part.leaves.number, sized)),
            bound(
                Pattern::Product(vec![bind(packed), Pattern::Wild]),
                call(site, &append, appended),
            ),
        ];
        body(site, binds(2), bindings, local(site, bytes, packed))
    }

    /// Read back what [`Self::pack_block`] wrote.
    fn unpack_block(&mut self, part: &Part, block: Block) -> d::Definition {
        let [from, packed, rest, count, list] = [0, 1, 2, 3, 4];
        let (site, bytes, nat) = (part.site, self.bytes, self.nat);
        let pair = part.key.signature.result;
        let filled = Type::new(TypeKind::Tuple(vec![part.ty, nat]));
        let counts = self.external(block.count, vec![bytes], nat, site);
        let read = self.external(block.read, vec![bytes, nat], filled, site);
        let packed_bytes = || local(site, bytes, packed);
        let taken = call(site, &part.leaves.bytes, vec![local(site, bytes, from)]);
        let bindings = vec![
            bound(pair_of(packed, rest), taken),
            bound(bind(count), call(site, &counts, vec![packed_bytes()])),
        ];
        let with_rest = |list| {
            let both = vec![list, local(site, bytes, rest)];
            expr(site, pair, ExprKind::Tuple(both))
        };
        let copied = d::Body {
            bindings: vec![bound(
                Pattern::Product(vec![bind(list), Pattern::Wild]),
                call(site, &read, vec![packed_bytes(), local(site, nat, count)]),
            )],
            result: with_rest(local(site, part.ty, list)),
        };
        // A routine fills room that it is given, and there is none for no
        // numbers.
        let nil = ExprKind::Construct(self.cx.prelude.list_nil, Vec::new());
        let arms = vec![
            d::Arm {
                rows: vec![row(number(0))],
                body: with_rest(expr(site, part.ty, nil)),
            },
            d::Arm {
                rows: vec![row(Pattern::Wild)],
                body: expr(site, pair, ExprKind::Block(Box::new(copied))),
            },
        ];
        let count = Box::new(local(site, nat, count));
        let result = expr(site, pair, ExprKind::Match(count, arms));
        body(site, binds(1), bindings, result)
    }

    /// Append which case it is, where there are several, then each field.
    fn pack(&mut self, part: &Part, cases: &[Case]) -> d::Definition {
        let site = part.site;
        let out = 0;
        let clauses = cases.iter().enumerate().map(|(tag, case)| {
            let mut packed = local(site, self.bytes, out);
            if cases.len() > 1 {
                let tag = expr(site, self.nat, ExprKind::Natural(tag.into()));
                packed = call(site, &part.leaves.number, vec![tag, packed]);
            }
            for (at, &ty) in (1..).zip(&case.fields) {
                let field = self.key(Direction::Pack, ty, &part.leaves, site);
                packed = call(site, &field, vec![local(site, ty, at), packed]);
            }
            let fields = (1..=case.fields.len()).map(bind).collect();
            clause(
                site,
                vec![case.pattern(fields), Pattern::Bind(LocalId(out))],
                Vec::new(),
                packed,
            )
        });
        d::Definition::Body(clauses.collect())
    }

    /// Read back what [`Self::pack`] wrote, and return it with what follows.
    fn unpack(&mut self, part: &Part, cases: &[Case]) -> d::Definition {
        const BYTES: u32 = 0;
        const TAG: u32 = 1;
        const REST: u32 = 2;
        const FIRST_FIELD: u32 = 3;
        let site = part.site;
        let pair = part.key.signature.result;
        let mut next = FIRST_FIELD;
        let (last, others) = match cases {
            [] => return self.unpack_nothing(part),
            [only] => {
                let only = self.unpack_case(part, only, BYTES, &mut next);
                return body(site, binds(1), Vec::new(), only);
            }
            [others @ .., last] => (last, others),
        };
        let mut arms: Vec<_> = others
            .iter()
            .enumerate()
            .map(|(at, case)| d::Arm {
                rows: vec![row(number(at))],
                body: self.unpack_case(part, case, REST, &mut next),
            })
            .collect();
        arms.push(d::Arm {
            rows: vec![row(Pattern::Wild)],
            body: self.unpack_case(part, last, REST, &mut next),
        });
        let read = local(site, self.bytes, BYTES);
        let tag = d::Binding {
            pattern: Pattern::Product(vec![bind(TAG), bind(REST)]),
            value: call(site, &part.leaves.number, vec![read]),
        };
        let which = Box::new(local(site, self.nat, TAG));
        let result = expr(site, pair, ExprKind::Match(which, arms));
        body(site, binds(1), vec![tag], result)
    }

    /// No value of a type without cases was ever packed, so this is not
    /// reached, and what stands here is a routine that does not return.
    fn unpack_nothing(&mut self, part: &Part) -> d::Definition {
        let site = part.site;
        let nothing = Type::new(TypeKind::Record(Vec::new()));
        let never = Type::new(TypeKind::Variants(Vec::new()));
        let end = self.external("end_thread!", vec![nothing], never, site);
        let nothing = expr(site, nothing, ExprKind::Record(Vec::new()));
        let ended = Box::new(call(site, &end, vec![nothing]));
        let pair = part.key.signature.result;
        let result = expr(site, pair, ExprKind::Match(ended, Vec::new()));
        body(site, binds(1), Vec::new(), result)
    }

    /// The fields of `case` read from the bytes in the local `rest`, with
    /// locals from `next` on.
    fn unpack_case(&mut self, part: &Part, case: &Case, mut rest: u32, next: &mut u32) -> d::Expr {
        let site = part.site;
        let mut bindings = Vec::new();
        let mut fields = Vec::new();
        for &ty in &case.fields {
            let key = self.key(Direction::Unpack, ty, &part.leaves, site);
            let (at, after) = (*next, *next + 1);
            *next += 2;
            bindings.push(d::Binding {
                pattern: Pattern::Product(vec![bind(at), bind(after)]),
                value: call(site, &key, vec![local(site, self.bytes, rest)]),
            });
            fields.push(self.fitted(part, local(site, ty, at)));
            rest = after;
        }
        let value = expr(site, part.ty, case.build(fields));
        let both = ExprKind::Tuple(vec![value, local(site, self.bytes, rest)]);
        let pair = part.key.signature.result;
        let result = expr(site, pair, both);
        let block = d::Body { bindings, result };
        expr(site, pair, ExprKind::Block(Box::new(block)))
    }

    /// `field`, as a number that fits the type of `part` where that is a word.
    fn fitted(&self, part: &Part, field: d::Expr) -> d::Expr {
        if field.ty == self.nat
            && let Some(bits) = self.word_bits(part.ty)
            && let Some(remainder) = &part.leaves.remainder
        {
            let values = BigUint::from(1u8) << bits;
            let values = expr(part.site, self.nat, ExprKind::Natural(values));
            return call(part.site, remainder, vec![field, values]);
        }
        field
    }
}

const fn bound(pattern: Pattern, value: d::Expr) -> d::Binding {
    d::Binding { pattern, value }
}

const fn expr(site: ModuleSite, ty: Type, kind: ExprKind) -> d::Expr {
    d::Expr {
        module: site.module,
        span: site.span,
        ty,
        kind,
    }
}

const fn local(site: ModuleSite, ty: Type, at: u32) -> d::Expr {
    expr(site, ty, ExprKind::Local(LocalId(at)))
}

fn call(site: ModuleSite, key: &FunctionKey, arguments: Vec<d::Expr>) -> d::Expr {
    let kind = ExprKind::DirectCall(key.clone(), arguments);
    expr(site, key.signature.result, kind)
}

fn bind(at: impl TryInto<u32>) -> Pattern {
    let at = at.try_into().ok().expect("a sane field count");
    Pattern::Bind(LocalId(at))
}

fn pair_of(first: u32, second: u32) -> Pattern {
    Pattern::Product(vec![bind(first), bind(second)])
}

fn binds(count: usize) -> Vec<Pattern> {
    (0..count).map(bind).collect()
}

fn number(at: usize) -> Pattern {
    Pattern::Number {
        magnitude: BigUint::from(at),
        sign: Sign::Nonnegative,
    }
}

const fn row(pattern: Pattern) -> d::GuardedPattern {
    d::GuardedPattern {
        pattern,
        guard: None,
    }
}

const fn clause(
    site: ModuleSite,
    patterns: Vec<Pattern>,
    bindings: Vec<d::Binding>,
    result: d::Expr,
) -> d::Clause {
    d::Clause {
        patterns,
        parameters_span: site.span,
        effects: Vec::new(),
        guard: None,
        body: d::Body { bindings, result },
    }
}

fn body(
    site: ModuleSite,
    patterns: Vec<Pattern>,
    bindings: Vec<d::Binding>,
    result: d::Expr,
) -> d::Definition {
    d::Definition::Body(vec![clause(site, patterns, bindings, result)])
}
