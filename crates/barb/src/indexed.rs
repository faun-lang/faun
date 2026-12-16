//! Avoid building a list whose sole reader uses only its length and indexed
//! elements.
//!
//! The producer must be pure because some elements may be evaluated later or
//! skipped. The reader must advance its position so no element is evaluated
//! twice. For existing lists, carry reads shared by successive iterations.

mod columns;
mod overwrite;
mod window;

use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::split::{RecursiveArgument, scoped, self_calls};
use super::{
    Arm, Atom, Body, ConstantView, CtorId, Expr, ExprId, FnId, Local, Operation, Program,
    SequenceOperation, TypeShape, type_shape, walk,
};

/// Any accidental read of this invalid local fails validation.
const UNREAD: Atom = Atom(Local(u32::MAX));

pub(crate) fn positions(program: &mut Program) {
    let recognised = program.recognised().clone();
    let pure = super::calls::pure(program, &recognised);
    let mut indexed = Indexed {
        recognised,
        pure,
        producers: HashMap::default(),
        readers: HashMap::default(),
        elements: HashMap::default(),
        copies: HashMap::default(),
        loops: Vec::new(),
        program,
    };
    let count = indexed.program.functions().len();
    let mut affected: Vec<FnId> = (0..count)
        .map(FnId::at)
        .filter(|&id| indexed.rewrite(id))
        .collect();
    let mut copies: Vec<FnId> = indexed.copies.values().copied().collect();
    copies.append(&mut indexed.loops);
    super::normalize::reinline(indexed.program, &copies);
    affected.extend(copies);
    affected.sort_unstable();
    affected.dedup();
    super::normalize::resimplify(indexed.program, &affected);
    indexed.columns(count);
    indexed.overwrite(count);
}

#[derive(Clone)]
struct Producer {
    count: usize,
    acc: usize,
    up: Vec<bool>,
}

#[derive(Clone, Copy)]
struct Reader {
    length: Option<FnId>,
    drop: Option<FnId>,
}

#[derive(Clone, Copy)]
struct Element {
    id: FnId,
}

struct ListReads {
    reader: Reader,
    drops: Vec<DropRead>,
    recursion: Recursion,
}

struct DropRead {
    expr: ExprId,
    level: usize,
    position: Atom,
}

#[derive(Clone, Copy)]
enum Recursion {
    None,
    SelfCall,
}

struct SpineConstructors {
    empty: CtorId,
    push: CtorId,
    recursive: usize,
}

struct Comparison {
    callee: FnId,
    yes: CtorId,
    no: CtorId,
}

struct Read {
    copy: FnId,
    producer_inputs: Vec<Atom>,
    count: Atom,
    kept: Vec<Atom>,
    element: Element,
    less: Comparison,
    item: super::TypeId,
}

struct ReaderCall {
    id: FnId,
    reads: Reader,
}

impl Read {
    fn rewritten(
        &self,
        program: &mut Program,
        ReaderCall { id: reader, reads }: ReaderCall,
        dropped: &mut HashMap<usize, Atom>,
        scope: &Scope,
        expr: Expr,
    ) -> Expr {
        match expr {
            Expr::Call(callee, args) if callee == reader => {
                let args = program.atoms(args).to_vec();
                let at = args
                    .iter()
                    .position(|&atom| atom == UNREAD)
                    .expect("the list");
                let updated_args = replace_argument(&args, at, &self.producer_inputs);
                Expr::Call(
                    self.copy,
                    program.terms.store_atoms(updated_args.into_iter()),
                )
            }
            Expr::Call(callee, args)
                if Some(callee) == reads.length && program.atoms(args) == [UNREAD] =>
            {
                Expr::Atom(self.count)
            }
            Expr::Call(callee, args)
                if Some(callee) == reads.drop && program.atoms(args).first() == Some(&UNREAD) =>
            {
                let position = program.atoms(args)[1];
                dropped.insert(scope.level, position);
                let compared = program
                    .terms
                    .store_atoms([position, self.count].into_iter());
                Expr::Call(self.less.callee, compared)
            }
            Expr::Match(on, arms) if dropped.contains_key(&on.0.index()) => {
                self.found(program, on, arms, dropped[&on.0.index()])
            }
            Expr::Call(..) | Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) | Expr::Match(..) => {
                expr
            }
        }
    }

    /// Dropping past the last element selects the empty arm.
    #[expect(
        clippy::too_many_lines,
        reason = "the arms rebuilt in one place, each constructor's in turn"
    )]
    fn found(&self, program: &mut Program, on: Atom, arms: super::Range, position: Atom) -> Expr {
        let TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } = type_shape(program, self.item)
        else {
            unreachable!("a reader reads a sequence");
        };
        let Comparison { yes, no, .. } = self.less;
        let arms = program.arms(arms).to_vec();
        let body = |ctor| {
            arms.iter()
                .find(|arm| arm.ctor == ctor)
                .expect("an arm for each")
                .body
        };
        let (nil, cons) = (body(empty), body(push));
        let mut at_position = self.kept.clone();
        at_position.push(position);
        let worked = program.terms.store_atoms(at_position.into_iter());
        let head = program.terms.push(Expr::Call(self.element.id, worked));
        let none = program.terms.store_atoms(std::iter::empty());
        let rest = program.terms.push(Expr::Con(empty, none));
        let mut bindings = if recursive == 1 {
            vec![head, rest]
        } else {
            vec![rest, head]
        };
        bindings.extend_from_slice(program.bindings(cons.bindings));
        let found = program.terms.store_body(&bindings, cons.tail);
        let mut arms = [
            Arm {
                ctor: yes,
                body: found,
            },
            Arm {
                ctor: no,
                body: nil,
            },
        ];
        arms.sort_by_key(|arm| program.tag(arm.ctor));
        Expr::Match(on, program.terms.store_arms(&arms))
    }
}

fn replace_argument<T: Copy>(args: &[T], at: usize, replacement: &[T]) -> Vec<T> {
    let mut updated_args = Vec::with_capacity(args.len() + replacement.len());
    updated_args.extend_from_slice(&args[..at]);
    updated_args.extend_from_slice(replacement);
    updated_args.extend_from_slice(&args[at + 1..]);
    updated_args
}

fn step_of(program: &Program, producer: FnId, nat: super::TypeId) -> Body {
    let body = program.function(producer).body().expect("a producer");
    let walk::TopMatch { arms, .. } = walk::top_match(program, body).expect("a producer's match");
    let TypeShape::Natural { empty, push, .. } = type_shape(program, nat) else {
        unreachable!("a producer counts a number");
    };
    let [_, step] = walk::split_arms(program, arms, empty, push).expect("a producer's arms");
    step.body
}

struct Site {
    window: Option<window::Window>,
    call: ExprId,
    reader: FnId,
    list: usize,
    args: super::Range,
    producer: FnId,
    producer_inputs: Vec<Atom>,
}

struct Indexed<'a> {
    program: &'a mut Program,
    recognised: Recognised,
    pure: Vec<bool>,
    producers: HashMap<FnId, Option<Producer>>,
    readers: HashMap<(FnId, usize), Option<Reader>>,
    elements: HashMap<FnId, Element>,
    loops: Vec<FnId>,
    copies: HashMap<(FnId, usize, FnId), FnId>,
}

impl Indexed<'_> {
    fn rewrite(&mut self, id: FnId) -> bool {
        if self.recognised.is_recognised(id) {
            return false;
        }
        let Some(body) = self.program.function(id).body() else {
            return false;
        };
        let mut sites = Vec::new();
        self.sites(body, self.program.params(id).len(), &mut sites);
        let mut rewrote = false;
        for site in sites {
            let Some(copy) = self.copy(&site) else {
                continue;
            };
            let args = self.program.atoms(site.args).to_vec();
            let updated_args = replace_argument(&args, site.list, &site.producer_inputs);
            let updated_args = self.program.terms.store_atoms(updated_args.into_iter());
            self.program
                .write(site.call, Expr::Call(copy, updated_args));
            rewrote = true;
        }
        rewrote
    }

    fn sites(&mut self, body: Body, base: usize, sites: &mut Vec<Site>) {
        let bindings = self.program.bindings(body.bindings).to_vec();
        for (at, &expr) in bindings.iter().enumerate() {
            let level = base + at;
            if let Some(site) = self.site(body, base, level, expr) {
                sites.push(site);
            }
        }
        // An arm starts binding its fields at the level of the match it belongs
        // to.
        for (at, &expr) in bindings.iter().chain([&body.tail]).enumerate() {
            if let Expr::Match(_, arms) = self.program.expr(expr) {
                for arm in self.program.arms(arms).to_vec() {
                    let fields = self.program.fields(arm.ctor).len();
                    self.sites(arm.body, base + at + fields, sites);
                }
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each condition of the site is one early return, read in order"
    )]
    fn site(&mut self, body: Body, base: usize, level: usize, expr: ExprId) -> Option<Site> {
        let Expr::Call(producer, producer_inputs) = self.program.expr(expr) else {
            return None;
        };
        let shape = self.producer(producer)?;
        let producer_inputs = self.program.atoms(producer_inputs).to_vec();
        if !self.empty(producer, shape.acc, body, base, producer_inputs[shape.acc]) {
            return None;
        }
        // The produced list must have a single use so it can be removed.
        let later = &self.program.bindings(body.bindings)[level + 1 - base..];
        let exprs: Vec<ExprId> =
            walk::nested(self.program, later.iter().copied().chain([body.tail])).collect();
        if walk::reads(self.program, exprs.iter().copied(), level) != 1 {
            return None;
        }
        let (call, reader, args) =
            exprs
                .iter()
                .find_map(|&expr| match self.program.expr(expr) {
                    Expr::Call(callee, args)
                        if self.program.atoms(args).contains(&Atom(Local::at(level))) =>
                    {
                        Some((expr, callee, args))
                    }
                    _ => None,
                })?;
        let list = self
            .program
            .atoms(args)
            .iter()
            .position(|atom| atom.0.index() == level)?;
        let direct = call == body.tail || later.contains(&call);
        let window = if self.reader(reader, list).is_some() {
            None
        } else {
            // Both lengths and the starting index must be in this scope.
            if !direct {
                return None;
            }
            Some(self.window(body, base, expr, call, list)?)
        };
        let producer_inputs = producer_inputs
            .iter()
            .enumerate()
            .filter(|&(at, _)| at != shape.acc)
            .map(|(_, &atom)| atom)
            .collect();
        Some(Site {
            window,
            call,
            reader,
            list,
            args,
            producer,
            producer_inputs,
        })
    }

    fn empty(&self, producer: FnId, acc: usize, body: Body, base: usize, atom: Atom) -> bool {
        let Some(start) = walk::bound(self.program, body, base, atom.0.index()) else {
            return false;
        };
        let acc_type = self.program.params(producer)[acc];
        let TypeShape::Sequence { empty, .. } = type_shape(self.program, acc_type) else {
            return false;
        };
        match self.program.expr(start) {
            Expr::Static(value) => self.program.constant(value).constructor() == empty,
            Expr::Con(ctor, _) => ctor == empty,
            Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => false,
        }
    }

    fn producer(&mut self, id: FnId) -> Option<Producer> {
        if let Some(known) = self.producers.get(&id) {
            return known.clone();
        }
        let found = self.find_producer(id);
        self.producers.insert(id, found.clone());
        found
    }

    fn find_producer(&self, id: FnId) -> Option<Producer> {
        if self.recognised.is_recognised(id) || !self.pure.get(id.index()).copied().unwrap_or(false)
        {
            return None;
        }
        let program = &*self.program;
        let body = program.function(id).body()?;
        let params = program.params(id);
        let arity = params.len();
        let walk::TopMatch {
            subject: count,
            arms,
        } = walk::top_match(program, body)?;
        let TypeShape::Natural { empty, push, .. } = type_shape(program, params[count]) else {
            return None;
        };
        let [zero, step] = walk::split_arms(program, arms, empty, push)?;
        let Expr::Atom(Atom(acc)) = program.expr(zero.body.tail) else {
            return None;
        };
        let acc = acc.index();
        if acc >= arity || acc == count {
            return None;
        }
        let up = self.stepped(id, step.body, count, acc)?;
        // No other use of the accumulator, rest, or count is permitted.
        let reads = |level| walk::reads(program, walk::within(program, step.body), level);
        (reads(acc) == 1 && reads(arity) == 1 && reads(count) == 0).then_some(Producer {
            count,
            acc,
            up,
        })
    }

    fn stepped(&self, id: FnId, body: Body, count: usize, acc: usize) -> Option<Vec<bool>> {
        let program = &*self.program;
        let arity = program.params(id).len();
        let base = arity + 1;
        let Expr::Call(again, args) = program.expr(body.tail) else {
            return None;
        };
        let args = program.atoms(args);
        if again != id || args[count] != Atom(Local::at(arity)) {
            return None;
        }
        let appended = walk::bound(program, body, base, args[acc].0.index())?;
        let Expr::Call(append, onto) = program.expr(appended) else {
            return None;
        };
        if self.recognised.sequences.get(append.index()) != Some(&Some(SequenceOperation::Append))
            || program.atoms(onto)[0] != Atom(Local::at(acc))
        {
            return None;
        }
        let mut up = vec![false; arity];
        for (at, &arg) in args.iter().enumerate() {
            if at == count || at == acc || arg == Atom(Local::at(at)) {
                continue;
            }
            if !self.one_more(body, base, arg, at) {
                return None;
            }
            up[at] = true;
        }
        Some(up)
    }

    fn one_more(&self, body: Body, base: usize, arg: Atom, at: usize) -> bool {
        self.offset(body, base, arg, Atom(Local::at(at))) == Some(1)
    }

    fn offset(&self, body: Body, base: usize, arg: Atom, start: Atom) -> Option<u64> {
        if arg == start {
            return Some(0);
        }
        self.distance(start, arg, |a| {
            walk::bound(self.program, body, base, a.0.index())
        })
        .map(|(n, _)| n)
    }

    fn distance(
        &self,
        start: Atom,
        value: Atom,
        bound: impl Fn(Atom) -> Option<ExprId>,
    ) -> Option<(u64, FnId)> {
        let p = &*self.program;
        let Expr::Call(add, operands) = p.expr(bound(value)?) else {
            return None;
        };
        if self.recognised.operations.get(add.index()) != Some(&Some(Operation::Add)) {
            return None;
        }
        let delta = match *p.atoms(operands) {
            [a, b] if a == start => b,
            [a, b] if b == start => a,
            _ => return None,
        };
        let Expr::Static(value) = p.expr(bound(delta)?) else {
            return None;
        };
        let ConstantView::Natural(n) = p.constant(value).view() else {
            return None;
        };
        Some((n.try_u64().ok()?, add))
    }

    fn reader(&mut self, id: FnId, list: usize) -> Option<Reader> {
        if let Some(&known) = self.readers.get(&(id, list)) {
            return known;
        }
        let found = self.find_reader(id, list);
        self.readers.insert((id, list), found);
        found
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each condition of the reader is one early return, read in order"
    )]
    fn find_reader(&self, id: FnId, list: usize) -> Option<Reader> {
        if self.recognised.is_recognised(id) {
            return None;
        }
        let program = &*self.program;
        let body = program.function(id).body()?;
        let arity = program.params(id).len();
        let TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } = type_shape(program, program.params(id)[list])
        else {
            return None;
        };
        let ListReads {
            reader,
            drops,
            recursion,
        } = self.list_reads(id, body, list)?;
        let forwards_list = walk::within(program, body).all(|expr| match program.expr(expr) {
            Expr::Call(callee, args) if callee == id => {
                program.atoms(args)[list] == Atom(Local::at(list))
            }
            _ => true,
        });
        if !forwards_list || drops.len() > 1 {
            return None;
        }
        // The dropped suffix must be destructured immediately, and its rest
        // must be unread.
        if let Some(&DropRead { level, .. }) = drops.first()
            && !self.destructures(
                body,
                arity,
                level,
                SpineConstructors {
                    empty,
                    push,
                    recursive,
                },
            )
        {
            return None;
        }
        if matches!(recursion, Recursion::SelfCall)
            && let Some(&DropRead { position, .. }) = drops.first()
        {
            let at = position.0.index();
            if at >= arity {
                return None;
            }
            let calls = self_calls(program, &self.recognised, id, body);
            if !calls
                .iter()
                .all(|call| call[at] == RecursiveArgument::Step(at))
            {
                return None;
            }
        }
        Some(reader)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one walk over the body, a case for each way of reading the list"
    )]
    fn list_reads(&self, id: FnId, body: Body, list: usize) -> Option<ListReads> {
        let program = &*self.program;
        let operation = |callee: FnId| {
            self.recognised
                .sequences
                .get(callee.index())
                .copied()
                .flatten()
        };
        let (mut length, mut drop) = (None, None);
        let mut drops = Vec::new();
        let mut recursion = Recursion::None;
        let mut ok = true;
        let arity = program.params(id).len();
        scoped(program, body, &mut vec![None; arity], &mut |expr, bound| {
            if !walk::operands(program, expr).any(|atom| atom.0.index() == list) {
                return;
            }
            match program.expr(expr) {
                Expr::Call(callee, args) if callee == id => {
                    let args = program.atoms(args);
                    ok &= args.iter().filter(|atom| atom.0.index() == list).count() == 1;
                    recursion = Recursion::SelfCall;
                }
                Expr::Call(callee, args)
                    if operation(callee) == Some(SequenceOperation::Length) =>
                {
                    ok &= length.is_none_or(|known| known == callee)
                        && program.atoms(args).len() == 1;
                    length = Some(callee);
                }
                Expr::Call(callee, args) if operation(callee) == Some(SequenceOperation::Drop) => {
                    let args = program.atoms(args);
                    ok &= drop.is_none_or(|known| known == callee)
                        && args[0].0.index() == list
                        && args[1].0.index() != list;
                    drop = Some(callee);
                    drops.push(DropRead {
                        expr,
                        level: bound.len(),
                        position: args[1],
                    });
                }
                _ => ok = false,
            }
        });
        ok.then_some(ListReads {
            reader: Reader { length, drop },
            drops,
            recursion,
        })
    }

    fn destructures(
        &self,
        body: Body,
        arity: usize,
        level: usize,
        SpineConstructors {
            empty,
            push,
            recursive,
        }: SpineConstructors,
    ) -> bool {
        let program = &*self.program;
        let (mut matches, mut others, mut rest_read) = (0, 0, false);
        scoped(program, body, &mut vec![None; arity], &mut |expr, bound| {
            let reads = walk::operands(program, expr)
                .filter(|atom| atom.0.index() == level)
                .count();
            if reads == 0 {
                return;
            }
            match program.expr(expr) {
                Expr::Match(on, arms) if on.0.index() == level => {
                    let Some([_, cons]) = walk::split_arms(program, arms, empty, push) else {
                        others += 1;
                        return;
                    };
                    let rest = bound.len() + recursive;
                    rest_read |= walk::reads(program, walk::within(program, cons.body), rest) > 0;
                    matches += 1;
                }
                _ => others += reads,
            }
        });
        matches == 1 && others == 0 && !rest_read
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the definition declared and its body written in one place"
    )]
    fn element(&mut self, producer: FnId) -> Element {
        if let Some(&known) = self.elements.get(&producer) {
            return known;
        }
        let shape = self.producer(producer).expect("a producer");
        let add = self.add();
        let program = &mut *self.program;
        let params = program.params(producer).to_vec();
        let nat = params[shape.count];
        let kept: Vec<usize> = (0..params.len())
            .filter(|&at| at != shape.count && at != shape.acc)
            .collect();
        let mut types: Vec<_> = kept.iter().map(|&at| params[at]).collect();
        types.push(nat);
        let TypeShape::Sequence { element, .. } =
            type_shape(program, program.function(producer).result)
        else {
            unreachable!("a producer builds a sequence");
        };
        let name = format!("{}.at", program.name(program.function(producer).name));
        let id = program.declare(&name, &types, element);
        let step = step_of(program, producer, nat);
        let position = Atom(Local::at(kept.len()));
        let mut scope = Scope::at(kept.len() + 1);
        let mut locals = vec![UNREAD; params.len() + 1];
        for (place, &at) in kept.iter().enumerate() {
            let element = Atom(Local::at(place));
            locals[at] = if shape.up[at] {
                let add = add
                    .filter(|&add| program.params(add) == [params[at], nat])
                    .expect("a step is a recognized sum");
                let operands = program.terms.store_atoms([element, position].into_iter());
                copy::push(program, &mut scope, Expr::Call(add, operands))
            } else {
                element
            };
        }
        let mut pushed = None;
        let mut edit = |program: &mut Program, scope: &mut Scope, _: ExprId, expr: Expr| match expr
        {
            Expr::Call(callee, _) if callee == producer => Expr::Atom(
                pushed.expect("the recursive step must append an element before calling itself"),
            ),
            Expr::Call(_, args) if program.atoms(args).first() == Some(&UNREAD) => {
                pushed = Some(Atom(Local::at(scope.level)));
                Expr::Atom(program.atoms(args)[1])
            }
            Expr::Call(..) | Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) | Expr::Match(..) => {
                expr
            }
        };
        let result = copy::into(program, step, locals, &mut scope, Some(&mut edit));
        let body = copy::close(program, scope, result);
        program.replace_body(id, body);
        let element = Element { id };
        self.elements.insert(producer, element);
        element
    }

    fn add(&self) -> Option<FnId> {
        self.recognised
            .operations
            .iter()
            .position(|operation| *operation == Some(Operation::Add))
            .map(FnId::at)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the copy declared and its body written in one place"
    )]
    fn copy(&mut self, site: &Site) -> Option<FnId> {
        let key = (site.reader, site.list, site.producer);
        if let Some(&known) = self.copies.get(&key) {
            return Some(known);
        }
        let reader = self.reader(site.reader, site.list);
        let shape = self.producer(site.producer)?;
        let less = self.less_than(self.program.params(site.producer)[shape.count]);
        if site.window.is_none() && less.is_none() {
            return None;
        }
        let element = self.element(site.producer);
        let program = &mut *self.program;
        let made_types: Vec<_> = program
            .params(site.producer)
            .iter()
            .enumerate()
            .filter(|&(at, _)| at != shape.acc)
            .map(|(_, &ty)| ty)
            .collect();
        let originals = program.params(site.reader).to_vec();
        let item = originals[site.list];
        let types = replace_argument(&originals, site.list, &made_types);
        let name = format!(
            "{}.{}",
            program.name(program.function(site.reader).name),
            program.functions().len()
        );
        let id = program.declare(&name, &types, program.function(site.reader).result);
        self.copies.insert(key, id);
        let all: Vec<Atom> = (0..types.len()).map(|at| Atom(Local::at(at))).collect();
        let producer_inputs = all[site.list..site.list + made_types.len()].to_vec();
        let mut locals = all[..site.list].to_vec();
        locals.push(UNREAD);
        locals.extend_from_slice(&all[site.list + made_types.len()..]);
        let count_at = shape.count - usize::from(shape.acc < shape.count);
        let kept = producer_inputs
            .iter()
            .enumerate()
            .filter(|&(at, _)| at != count_at)
            .map(|(_, &atom)| atom)
            .collect();
        if let Some(window) = &site.window {
            let inputs = window::Inputs {
                id,
                element,
                locals,
                kept,
                count: producer_inputs[count_at],
            };
            let loop_id = window.build(program, site, &inputs);
            self.loops.push(loop_id);
            return Some(id);
        }
        let reader = reader?;
        let read = Read {
            copy: id,
            count: producer_inputs[count_at],
            kept,
            producer_inputs,
            element,
            less: less?,
            item,
        };
        let mut dropped: HashMap<usize, Atom> = HashMap::default();
        let mut edit = |program: &mut Program, scope: &mut Scope, _: ExprId, expr: Expr| {
            read.rewritten(
                program,
                ReaderCall {
                    id: site.reader,
                    reads: reader,
                },
                &mut dropped,
                scope,
                expr,
            )
        };
        let body = program.function(site.reader).body().expect("a reader");
        let copied = copy::body(program, body, locals, types.len(), Some(&mut edit));
        program.replace_body(id, copied);
        Some(id)
    }

    fn less_than(&self, ty: super::TypeId) -> Option<Comparison> {
        (0..self.program.functions().len())
            .map(FnId::at)
            .find_map(|id| {
                let Some(Some(Operation::LessThan { yes, no })) =
                    self.recognised.operations.get(id.index())
                else {
                    return None;
                };
                (self.program.params(id) == [ty, ty]).then_some(Comparison {
                    callee: id,
                    yes: *yes,
                    no: *no,
                })
            })
    }
}
