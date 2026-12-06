//! Specialize a list producer when its sole reader needs only the first result.
//!
//! The copy can skip the second half of a concatenation once the first produces
//! a result. Restrict the rewrite to definitions that reach no bodyless calls,
//! since skipped work must be unobservable.

use super::program::FunctionBody;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::RefCell;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::walk;
use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, SequenceOperation, TypeId,
};

pub(crate) fn heads(program: &mut Program) {
    let recognised = program.recognised().clone();
    let pure = super::calls::pure(program, &recognised);
    let count = program.functions().len();
    let found = found(program, &recognised, &pure);
    if found.sites.is_empty() {
        return;
    }
    let mut requested: Vec<(FnId, Reader)> = found
        .sites
        .values()
        .map(|site| (site.producer, site.reader))
        .collect();
    requested.sort_by_key(|(id, reader)| (id.index(), reader.order()));
    requested.dedup();
    let copies = declared(program, &requested);
    let rewrite = Rewrite {
        recognised: &recognised,
        sites: &found.sites,
        feeding: &found.feeding,
        copies: &copies,
        fed: RefCell::new(HashMap::default()),
    };
    let mut bodies: Vec<_> = requested
        .iter()
        .map(|&(producer, reader)| {
            let copy = copies[&(producer, reader)];
            let head = Head::of(
                program,
                producer,
                copy,
                found.producers[&producer]
                    .expect("a requested copy must refer to a recognized producer"),
                reader,
            );
            FunctionBody::new(copy, rewrite.copy_of(program, &head))
        })
        .collect();
    bodies.extend(redirected(program, &rewrite, count));
    program.replace_bodies(bodies);
}

fn redirected(program: &mut Program, rewrite: &Rewrite<'_>, count: usize) -> Vec<FunctionBody> {
    let mut bodies = Vec::new();
    for id in (0..count).map(FnId::at) {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        if walk::within(program, body).any(|expr| rewrite.sites.contains_key(&expr)) {
            let arity = program.params(id).len();
            let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
            let mut redirect = rewrite.redirect();
            let copied = copy::body(program, body, locals, arity, Some(&mut redirect));
            bodies.push(FunctionBody::new(id, copied));
        }
    }
    bodies
}

fn declared(program: &mut Program, requested: &[(FnId, Reader)]) -> HashMap<(FnId, Reader), FnId> {
    requested
        .iter()
        .map(|&(producer, reader)| {
            let own = program.name(program.function(producer).name).to_owned();
            let mut params = program.params(producer).to_vec();
            let (name, result) = reader.walker().map_or_else(
                || (format!("{own}.head"), program.function(producer).result),
                |walker| {
                    let walk = program.function(walker.walk);
                    let walk_params = program.params(walker.walk);
                    params.extend(reader.kept(walk_params.len()).map(|at| walk_params[at]));
                    (format!("{own}+{}", program.name(walk.name)), walk.result)
                },
            );
            ((producer, reader), program.declare(&name, &params, result))
        })
        .collect()
}

struct Found {
    sites: HashMap<ExprId, Site>,
    feeding: HashSet<ExprId>,
    producers: HashMap<FnId, Option<Shape>>,
}

fn found(program: &Program, recognised: &Recognised, pure: &[bool]) -> Found {
    let mut finder = Finder {
        program,
        recognised,
        pure,
        producers: HashMap::default(),
        walkers: HashMap::default(),
        sites: HashMap::default(),
        feeding: HashSet::default(),
    };
    for at in 0..program.functions().len() {
        let id = FnId::at(at);
        if recognised.is_recognised(id) {
            continue;
        }
        if let Some(body) = program.function(id).body() {
            finder.find(body, program.params(id).len());
        }
    }
    Found {
        sites: finder.sites,
        feeding: finder.feeding,
        producers: finder.producers,
    }
}

#[derive(Clone, Copy)]
struct Shape {
    empty: CtorId,
    push: CtorId,
    recursive: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Reader {
    Head,
    Fold(Walker),
    Search(Walker),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Walker {
    walk: FnId,
    list: usize,
    acc: Option<usize>,
}

impl Reader {
    const fn walker(self) -> Option<Walker> {
        match self {
            Self::Head => None,
            Self::Fold(walker) | Self::Search(walker) => Some(walker),
        }
    }

    fn kept(self, arity: usize) -> impl Iterator<Item = usize> {
        let walker = self.walker();
        (0..arity).filter(move |&at| {
            walker.is_some_and(|walker| at != walker.list && Some(at) != walker.acc)
        })
    }

    fn order(self) -> (u8, usize, usize) {
        match self {
            Self::Head => (0, 0, 0),
            Self::Fold(walker) => (1, walker.walk.index(), walker.list),
            Self::Search(walker) => (2, walker.walk.index(), walker.list),
        }
    }
}

#[derive(Clone, Copy)]
struct Site {
    producer: FnId,
    reader: Reader,
    feed: Option<ExprId>,
}

struct Head {
    producer: FnId,
    copy: FnId,
    shape: Shape,
    reader: Reader,
    result_type: TypeId,
    nothing: CtorId,
    kept: Vec<Atom>,
}

impl Head {
    fn of(program: &Program, producer: FnId, copy: FnId, shape: Shape, reader: Reader) -> Self {
        let arity = program.params(producer).len();
        let total = program.params(copy).len();
        let result_type = program.function(copy).result;
        let nothing = match reader {
            Reader::Head | Reader::Fold(_) => {
                super::sequence::sequence(program, result_type)
                    .expect("a fold must return a list")
                    .empty
            }
            Reader::Search(walker) => searched_nothing(program, walker.walk, walker.list)
                .expect("a search must return one constructor for an empty list"),
        };
        Self {
            producer,
            copy,
            shape,
            reader,
            result_type,
            nothing,
            kept: (arity..total).map(|at| Atom(Local::at(at))).collect(),
        }
    }
}

struct Finder<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    pure: &'a [bool],
    producers: HashMap<FnId, Option<Shape>>,
    walkers: HashMap<(FnId, usize), Option<Reader>>,
    sites: HashMap<ExprId, Site>,
    feeding: HashSet<ExprId>,
}

impl Finder<'_> {
    fn find(&mut self, body: Body, base: usize) {
        let mut exprs = self.program.bindings(body.bindings).to_vec();
        exprs.push(body.tail);
        for (at, &id) in exprs.iter().enumerate() {
            let level = base + at;
            match self.program.expr(id) {
                Expr::Call(callee, _) if at + 1 < exprs.len() => {
                    let Some(shape) = self.producer(callee) else {
                        continue;
                    };
                    if self.read_for_head(&exprs[at + 1..], level, shape) {
                        let site = Site {
                            producer: callee,
                            reader: Reader::Head,
                            feed: None,
                        };
                        self.sites.insert(id, site);
                    } else if let Some((walked, reader)) = self.walked(&exprs, base, at) {
                        let site = Site {
                            producer: callee,
                            reader,
                            feed: Some(id),
                        };
                        self.sites.insert(walked, site);
                        self.feeding.insert(id);
                    }
                }
                Expr::Match(_, arms) => {
                    for arm in self.program.arms(arms) {
                        let fields = self.program.fields(arm.ctor).len();
                        self.find(arm.body, level + fields);
                    }
                }
                _ => {}
            }
        }
    }

    fn producer(&mut self, id: FnId) -> Option<Shape> {
        if let Some(&known) = self.producers.get(&id) {
            return known;
        }
        let found = self.find_producer(id);
        self.producers.insert(id, found);
        found
    }

    fn find_producer(&self, id: FnId) -> Option<Shape> {
        if !self.takes_part(id) {
            return None;
        }
        let body = self.program.function(id).body()?;
        let crate::sequence::SequenceConstructors {
            empty,
            push,
            recursive,
        } = super::sequence::sequence(self.program, self.program.function(id).result)?;
        self.joins_in_tail(body).then_some(Shape {
            empty,
            push,
            recursive,
        })
    }

    fn takes_part(&self, id: FnId) -> bool {
        self.pure.get(id.index()).copied().unwrap_or(false) && !self.recognised.is_recognised(id)
    }

    fn joins_in_tail(&self, body: Body) -> bool {
        match self.program.expr(body.tail) {
            Expr::Call(callee, _) => joins(self.recognised, callee),
            Expr::Match(_, arms) => self
                .program
                .arms(arms)
                .iter()
                .any(|arm| self.joins_in_tail(arm.body)),
            Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => false,
        }
    }

    fn read_for_head(&self, later: &[ExprId], level: usize, shape: Shape) -> bool {
        let reads = walk::reads(
            self.program,
            walk::nested(self.program, later.iter().copied()),
            level,
        );
        let mut matched = 0;
        for (at, &id) in later.iter().enumerate() {
            let Expr::Match(Atom(on), arms) = self.program.expr(id) else {
                continue;
            };
            if on.index() != level {
                continue;
            }
            let Some([_, step]) = walk::split_arms(self.program, arms, shape.empty, shape.push)
            else {
                return false;
            };
            let rest = level + 1 + at + shape.recursive;
            if walk::reads(self.program, walk::within(self.program, step.body), rest) != 0 {
                return false;
            }
            matched += 1;
        }
        matched > 0 && reads == matched
    }

    fn walked(&mut self, exprs: &[ExprId], base: usize, at: usize) -> Option<(ExprId, Reader)> {
        let level = base + at;
        let later = &exprs[at + 1..];
        let reads = walk::reads(
            self.program,
            walk::nested(self.program, later.iter().copied()),
            level,
        );
        if reads != 1 {
            return None;
        }
        let (by, &call) = later.iter().enumerate().find(|&(_, &id)| {
            matches!(self.program.expr(id), Expr::Call(_, args)
                if self.program.atoms(args).iter().any(|atom| atom.0.index() == level))
        })?;
        let Expr::Call(walk, args) = self.program.expr(call) else {
            return None;
        };
        let args = self.program.atoms(args);
        let list = args.iter().position(|atom| atom.0.index() == level)?;
        let reader = self.walker(walk, list)?;
        let fits = match reader {
            Reader::Fold(walker) => {
                let acc = walker.acc.expect("a fold has an accumulator");
                let shape = Shape::of(self.program, self.program.function(walk).result)?;
                let call_level = level + 1 + by;
                self.empty_at(exprs, base, args[acc], shape.empty)
                    && self.read_for_head(&exprs[at + 1 + by + 1..], call_level, shape)
            }
            Reader::Search(_) => true,
            Reader::Head => false,
        };
        fits.then_some((call, reader))
    }

    fn empty_at(&self, exprs: &[ExprId], base: usize, atom: Atom, empty: CtorId) -> bool {
        let Some(&bound) = atom
            .0
            .index()
            .checked_sub(base)
            .and_then(|at| exprs.get(at))
        else {
            return false;
        };
        constructor(self.program, bound) == Some(empty)
    }

    fn walker(&mut self, walk: FnId, list: usize) -> Option<Reader> {
        if let Some(&known) = self.walkers.get(&(walk, list)) {
            return known;
        }
        let found = if self.takes_part(walk) {
            folded(self.program, self.recognised, walk, list)
                .map(|acc| {
                    Reader::Fold(Walker {
                        walk,
                        list,
                        acc: Some(acc),
                    })
                })
                .or_else(|| {
                    searched_nothing(self.program, walk, list).map(|_| {
                        Reader::Search(Walker {
                            walk,
                            list,
                            acc: None,
                        })
                    })
                })
        } else {
            None
        };
        self.walkers.insert((walk, list), found);
        found
    }
}

impl Shape {
    fn of(program: &Program, ty: TypeId) -> Option<Self> {
        let crate::sequence::SequenceConstructors {
            empty,
            push,
            recursive,
        } = super::sequence::sequence(program, ty)?;
        Some(Self {
            empty,
            push,
            recursive,
        })
    }
}

struct WalkArms {
    empty: Arm,
    step: Arm,
    rest: usize,
}

fn walk_arms(program: &Program, walk: FnId, list: usize) -> Option<WalkArms> {
    let body = program.function(walk).body()?;
    if !program.bindings(body.bindings).is_empty() {
        return None;
    }
    let Expr::Match(Atom(on), arms) = program.expr(body.tail) else {
        return None;
    };
    let shape = Shape::of(program, *program.params(walk).get(list)?)?;
    let [empty, step] = walk::split_arms(program, arms, shape.empty, shape.push)?;
    let arity = program.params(walk).len();
    (on.index() == list).then_some(WalkArms {
        empty,
        step,
        rest: arity + shape.recursive,
    })
}

fn folded(program: &Program, recognised: &Recognised, walk: FnId, list: usize) -> Option<usize> {
    let WalkArms { empty, step, rest } = walk_arms(program, walk, list)?;
    // Only the result of the empty arm matters because its bindings are pure.
    let Expr::Atom(Atom(acc)) = program.expr(empty.body.tail) else {
        return None;
    };
    let acc = acc.index();
    let arity = program.params(walk).len();
    if acc >= arity || acc == list || program.params(walk)[acc] != program.function(walk).result {
        return None;
    }
    let fold = Steps {
        program,
        recognised,
        walk,
        list,
        rest,
        arity,
    };
    let fields = program.fields(step.ctor).len();
    fold.folds(step.body, arity + fields, acc, &mut HashMap::default())
        .then_some(acc)
}

fn searched_nothing(program: &Program, walk: FnId, list: usize) -> Option<CtorId> {
    let WalkArms { empty, step, rest } = walk_arms(program, walk, list)?;
    let nothing = constructor(program, empty.body.tail)?;
    let search = Steps {
        program,
        recognised: &Recognised::default(),
        walk,
        list,
        rest,
        arity: program.params(walk).len(),
    };
    let fields = program.fields(step.ctor).len();
    let level = search.arity + fields;
    search
        .searches(step.body, level, nothing, &mut HashMap::default())
        .then_some(nothing)
}

struct Steps<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    walk: FnId,
    list: usize,
    rest: usize,
    arity: usize,
}

impl Steps<'_> {
    fn goes_on(&self, args: &[Atom], except: Option<usize>) -> bool {
        args.len() == self.arity
            && args.iter().enumerate().all(|(at, atom)| {
                let level = atom.0.index();
                if at == self.list {
                    level == self.rest
                } else {
                    Some(at) == except || level == at
                }
            })
    }

    fn folds(
        &self,
        body: Body,
        level: usize,
        acc: usize,
        written: &mut HashMap<usize, ExprId>,
    ) -> bool {
        for (at, &binding) in self.program.bindings(body.bindings).iter().enumerate() {
            written.insert(level + at, binding);
        }
        let level = level + self.program.bindings(body.bindings).len();
        match self.program.expr(body.tail) {
            Expr::Call(callee, args) if callee == self.walk => {
                let args = self.program.atoms(args);
                self.goes_on(args, Some(acc)) && self.appended(written, args[acc], acc)
            }
            Expr::Match(_, arms) => self.program.arms(arms).iter().all(|arm| {
                let fields = self.program.fields(arm.ctor).len();
                self.folds(arm.body, level + fields, acc, written)
            }),
            Expr::Call(..) | Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => false,
        }
    }

    fn appended(&self, written: &HashMap<usize, ExprId>, atom: Atom, acc: usize) -> bool {
        let level = atom.0.index();
        if level == acc {
            return true;
        }
        let Some(&bound) = written.get(&level) else {
            return false;
        };
        let Expr::Call(callee, args) = self.program.expr(bound) else {
            return false;
        };
        self.recognised.sequences.get(callee.index()) == Some(&Some(SequenceOperation::Append))
            && self
                .program
                .atoms(args)
                .first()
                .map(|first| first.0.index())
                == Some(acc)
    }

    fn searches(
        &self,
        body: Body,
        level: usize,
        nothing: CtorId,
        written: &mut HashMap<usize, ExprId>,
    ) -> bool {
        for (at, &binding) in self.program.bindings(body.bindings).iter().enumerate() {
            written.insert(level + at, binding);
        }
        let level = level + self.program.bindings(body.bindings).len();
        let tail = body.tail;
        match self.program.expr(tail) {
            Expr::Call(callee, args) if callee == self.walk => {
                self.goes_on(self.program.atoms(args), None)
            }
            Expr::Match(_, arms) => self.program.arms(arms).iter().all(|arm| {
                let fields = self.program.fields(arm.ctor).len();
                self.searches(arm.body, level + fields, nothing, written)
            }),
            Expr::Atom(Atom(local)) => written
                .get(&local.index())
                .and_then(|&bound| constructor(self.program, bound))
                .is_some_and(|ctor| ctor != nothing),
            Expr::Con(..) | Expr::Static(_) => {
                constructor(self.program, tail).is_some_and(|ctor| ctor != nothing)
            }
            Expr::Call(..) => false,
        }
    }
}

fn constructor(program: &Program, expr: ExprId) -> Option<CtorId> {
    match program.expr(expr) {
        Expr::Con(ctor, _) => Some(ctor),
        Expr::Static(value) => Some(program.constant(value).constructor()),
        Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => None,
    }
}

#[derive(Clone, Copy)]
struct JoinBody<'a> {
    bindings: &'a [ExprId],
    tail: ExprId,
    base: usize,
}

#[derive(Clone, Copy)]
struct Fallback<'a> {
    bindings: &'a [ExprId],
    base: usize,
    first_bindings: &'a HashSet<usize>,
    result: Atom,
    use_count: UseCount,
}

#[derive(Clone, Copy)]
enum UseCount {
    Once,
    Other,
}

struct Rewrite<'a> {
    recognised: &'a Recognised,
    sites: &'a HashMap<ExprId, Site>,
    feeding: &'a HashSet<ExprId>,
    copies: &'a HashMap<(FnId, Reader), FnId>,
    /// A specialized call must forward the rewritten arguments of the producer
    /// call it replaces.
    fed: RefCell<HashMap<ExprId, Vec<Atom>>>,
}

/// An invalid local makes any accidental read fail validation.
const UNREAD: Atom = Atom(Local(u32::MAX));

impl Rewrite<'_> {
    fn redirect(&self) -> impl FnMut(&mut Program, &mut Scope, ExprId, Expr) -> Expr + '_ {
        |program, _, id, expr| {
            if self.feeding.contains(&id) {
                if let Expr::Call(_, args) = expr {
                    let args = program.atoms(args).to_vec();
                    self.fed.borrow_mut().insert(id, args);
                }
                return expr;
            }
            let (Some(site), Expr::Call(_, args)) = (self.sites.get(&id), expr) else {
                return expr;
            };
            let copy = self.copies[&(site.producer, site.reader)];
            let Some(feed) = site.feed else {
                return Expr::Call(copy, args);
            };
            let Some(mut forwarded) = self.fed.borrow().get(&feed).cloned() else {
                return expr;
            };
            let walked = program.atoms(args).to_vec();
            forwarded.extend(site.reader.kept(walked.len()).map(|at| walked[at]));
            Expr::Call(copy, program.terms.store_atoms(forwarded.into_iter()))
        }
    }

    fn copy_of(&self, program: &mut Program, head: &Head) -> Body {
        let body = program
            .function(head.producer)
            .body()
            .expect("a producer has a body");
        let arity = program.params(head.producer).len();
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let mut scope = Scope::at(arity + head.kept.len());
        let result = self.headed(program, head, body, locals, &mut scope);
        copy::close(program, scope, result)
    }

    fn headed(
        &self,
        program: &mut Program,
        head: &Head,
        body: Body,
        mut locals: Vec<Atom>,
        scope: &mut Scope,
    ) -> Atom {
        let base = locals.len();
        let bindings = program.bindings(body.bindings).to_vec();
        if let Expr::Call(callee, args) = program.expr(body.tail)
            && joins(self.recognised, callee)
            && let &[first, then] = program.atoms(args)
        {
            return self.joined(
                program,
                head,
                JoinBody {
                    bindings: &bindings,
                    tail: body.tail,
                    base,
                },
                locals,
                scope,
                [first, then],
            );
        }
        for &binding in &bindings {
            let value = self.copied(program, binding, &locals, scope);
            locals.push(value);
        }
        match program.expr(body.tail) {
            Expr::Match(on, arms) => {
                let arms = self.headed_arms(program, head, arms, &locals, scope);
                copy::push(program, scope, Expr::Match(locals[on.0.index()], arms))
            }
            _ => self.headed_expr(program, head, body.tail, &locals, scope),
        }
    }

    fn headed_arms(
        &self,
        program: &mut Program,
        head: &Head,
        arms: super::Range,
        locals: &[Atom],
        scope: &Scope,
    ) -> super::Range {
        let mut rebuilt = Vec::new();
        for arm in program.arms(arms).to_vec() {
            let fields = program.fields(arm.ctor).len();
            let mut inner = locals.to_vec();
            inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            let mut arm_scope = Scope::at(scope.level + fields);
            let result = self.headed(program, head, arm.body, inner, &mut arm_scope);
            rebuilt.push(Arm {
                ctor: arm.ctor,
                body: copy::close(program, arm_scope, result),
            });
        }
        program.terms.store_arms(&rebuilt)
    }

    fn joined(
        &self,
        program: &mut Program,
        head: &Head,
        body: JoinBody<'_>,
        mut locals: Vec<Atom>,
        scope: &mut Scope,
        [first, then]: [Atom; 2],
    ) -> Atom {
        let JoinBody { bindings, base, .. } = body;
        // A binding needed by the first list need not be copied again for the
        // fallback.
        let firsts = needs(program, bindings, base, first.0.index());
        let first_once = read_count(program, &body, first.0.index());
        let then_once = read_count(program, &body, then.0.index());
        for (at, &binding) in bindings.iter().enumerate() {
            let level = base + at;
            let value = if !firsts.contains(&level) {
                UNREAD
            } else if level == first.0.index() {
                self.rewrite_result(program, head, binding, &locals, first_once, scope)
            } else {
                self.copied(program, binding, &locals, scope)
            };
            locals.push(value);
        }
        let tried = if first.0.index() < base {
            leaf(program, head, locals[first.0.index()], scope)
        } else {
            locals[first.0.index()]
        };
        let after = scope.level + program.fields(head.nothing).len();
        let otherwise = self.otherwise(
            program,
            head,
            Fallback {
                bindings,
                base,
                first_bindings: &firsts,
                result: then,
                use_count: then_once,
            },
            locals,
            after,
        );
        let arms = tried_arms(program, head, tried, otherwise, scope.level);
        copy::push(program, scope, Expr::Match(tried, arms))
    }

    fn otherwise(
        &self,
        program: &mut Program,
        head: &Head,
        fallback: Fallback<'_>,
        mut locals: Vec<Atom>,
        level: usize,
    ) -> Body {
        let Fallback {
            bindings,
            base,
            first_bindings,
            result: then,
            use_count,
        } = fallback;
        let mut scope = Scope::at(level);
        for (at, &binding) in bindings.iter().enumerate() {
            let level = base + at;
            if first_bindings.contains(&level) {
                continue;
            }
            // An arm can bind levels that belong to later locals in the
            // enclosing body.
            let before = &locals[..level];
            locals[level] = if level == then.0.index() {
                self.rewrite_result(program, head, binding, before, use_count, &mut scope)
            } else {
                self.copied(program, binding, before, &mut scope)
            };
        }
        let result = if then.0.index() < base {
            leaf(program, head, locals[then.0.index()], &mut scope)
        } else {
            locals[then.0.index()]
        };
        copy::close(program, scope, result)
    }

    fn rewrite_result(
        &self,
        program: &mut Program,
        head: &Head,
        id: ExprId,
        locals: &[Atom],
        use_count: UseCount,
        scope: &mut Scope,
    ) -> Atom {
        if matches!(use_count, UseCount::Once) {
            self.headed_expr(program, head, id, locals, scope)
        } else {
            let value = self.copied(program, id, locals, scope);
            leaf(program, head, value, scope)
        }
    }

    fn headed_expr(
        &self,
        program: &mut Program,
        head: &Head,
        id: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        match program.expr(id) {
            Expr::Call(callee, args) if callee == head.producer => {
                #[expect(
                    clippy::needless_collect,
                    reason = "the atoms are read from the program the new ones are held in"
                )]
                let args: Vec<Atom> = program
                    .atoms(args)
                    .iter()
                    .map(|atom| locals[atom.0.index()])
                    .chain(head.kept.iter().copied())
                    .collect();
                let args = program.terms.store_atoms(args.into_iter());
                copy::push(program, scope, Expr::Call(head.copy, args))
            }
            Expr::Con(ctor, fields) if ctor == head.shape.push && head.reader == Reader::Head => {
                pushed_onto_nothing(program, head, fields, locals, scope)
            }
            _ => {
                let value = self.copied(program, id, locals, scope);
                leaf(program, head, value, scope)
            }
        }
    }

    fn copied(
        &self,
        program: &mut Program,
        id: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let mut redirect = self.redirect();
        copy::expr(program, id, locals, scope, Some(&mut redirect))
    }
}

fn leaf(program: &mut Program, head: &Head, list: Atom, scope: &mut Scope) -> Atom {
    let Some(walker) = head.reader.walker() else {
        return list;
    };
    let arity = program.params(walker.walk).len();
    let mut kept = head.kept.iter().copied();
    let mut args = Vec::with_capacity(arity);
    for at in 0..arity {
        if at == walker.list {
            args.push(list);
        } else if Some(at) == walker.acc {
            let none = program.terms.store_atoms(std::iter::empty());
            args.push(copy::push(program, scope, Expr::Con(head.nothing, none)));
        } else {
            args.push(
                kept.next()
                    .expect("the copy must receive the loop's other arguments"),
            );
        }
    }
    let args = program.terms.store_atoms(args.into_iter());
    copy::push(program, scope, Expr::Call(walker.walk, args))
}

fn pushed_onto_nothing(
    program: &mut Program,
    head: &Head,
    fields: super::Range,
    locals: &[Atom],
    scope: &mut Scope,
) -> Atom {
    let none = program.terms.store_atoms(std::iter::empty());
    let nothing = copy::push(program, scope, Expr::Con(head.shape.empty, none));
    #[expect(
        clippy::needless_collect,
        reason = "the atoms are read from the program the new ones are held in"
    )]
    let fields: Vec<Atom> = program
        .atoms(fields)
        .iter()
        .enumerate()
        .map(|(at, atom)| {
            if at == head.shape.recursive {
                nothing
            } else {
                locals[atom.0.index()]
            }
        })
        .collect();
    let fields = program.terms.store_atoms(fields.into_iter());
    copy::push(program, scope, Expr::Con(head.shape.push, fields))
}

fn tried_arms(
    program: &mut Program,
    head: &Head,
    tried: Atom,
    otherwise: Body,
    level: usize,
) -> super::Range {
    let arms: Vec<Arm> = (0..program.ctors(head.result_type).len())
        .map(|tag| {
            let ctor = program.ctor_at(head.result_type, u32::try_from(tag).expect("few tags"));
            let body = if ctor == head.nothing {
                otherwise
            } else {
                let fields = program.fields(ctor).len();
                copy::close(program, Scope::at(level + fields), tried)
            };
            Arm { ctor, body }
        })
        .collect();
    program.terms.store_arms(&arms)
}

fn read_count(program: &Program, body: &JoinBody<'_>, level: usize) -> UseCount {
    let JoinBody {
        bindings,
        tail,
        base,
    } = *body;
    let Some(at) = level.checked_sub(base).filter(|&at| at < bindings.len()) else {
        return UseCount::Other;
    };
    let mut after = bindings[at + 1..].to_vec();
    after.push(tail);
    if walk::reads(program, walk::nested(program, after), level) == 1 {
        UseCount::Once
    } else {
        UseCount::Other
    }
}

fn joins(recognised: &Recognised, id: FnId) -> bool {
    recognised.sequences.get(id.index()) == Some(&Some(SequenceOperation::Prepend))
}

fn needs(program: &Program, bindings: &[ExprId], base: usize, level: usize) -> HashSet<usize> {
    let mut needed = HashSet::default();
    let mut waiting = vec![level];
    while let Some(level) = waiting.pop() {
        let Some(&binding) = level.checked_sub(base).and_then(|at| bindings.get(at)) else {
            continue;
        };
        if !needed.insert(level) {
            continue;
        }
        for id in walk::nested(program, [binding]) {
            waiting.extend(
                walk::operands(program, id)
                    .map(|atom| atom.0.index())
                    .filter(|&read| read >= base && read < level),
            );
        }
    }
    needed
}
