//! Check finished SSA in tests, where every caller and callee is available.

use super::{
    Diagnostic, Emitter,
    check::item,
    check::{
        BOOL, BYTES, EMPTY, END_PACKED, END_RECORD, END_RECORDS, F64, FAILED, INT, INTS, LONGS,
        NAT, NATS, NUM, NUMS, PACKED, PAIR, RANGE, RECORD, RECORDS, RESULT, ROWS, SMALL, STATUS,
        STRIDE, TEXT, TEXTS, TRY, TUPLES, Ty, U8, U16, U32, U64, inner, numerals, payload,
    },
    modules,
    ssa::{Args, Bin, BlockId, End, FunId, Host, Inst, Repr, Ssa, Tagged, Val, wide},
};
use std::{
    collections::{BTreeMap, HashSet},
    path::PathBuf,
};

type Check<T = ()> = Result<T, String>;

#[derive(Debug, Default)]
pub(super) struct Program {
    pub(super) functions: BTreeMap<usize, Ssa>,
    /// The functions that compute constants, in the order of their slots.
    constants: Vec<usize>,
    tagged: Tagged,
}

pub(super) fn build(name: &str, text: &str) -> Result<Program, Diagnostic> {
    modules::load("x86_64-linux", name, text)?.check(Program::default)
}

impl Emitter for Program {
    fn function(&mut self, id: FunId, f: &Ssa) {
        if f.constant {
            self.constants.push(id.index());
        }
        self.functions.insert(id.index(), f.clone());
    }

    fn tagged(&mut self, types: &Tagged) {
        self.tagged = *types;
    }

    fn vectors(&self) -> bool {
        true
    }

    fn finish(&mut self) -> &[u8] {
        unreachable!("the tests read the functions")
    }
}

/// Return whether the program compiles. Panic if its SSA is wrong.
fn verify(name: &str, text: &str) -> bool {
    let Ok(program) = build(name, text) else {
        return false;
    };
    for (id, f) in &program.functions {
        if let Err(error) = program.function(f) {
            panic!("{name} function {id}: {error}\n{f:#?}");
        }
    }
    true
}

macro_rules! require {
    ($ok:expr, $($msg:tt)*) => {
        if !$ok { return Err(format!($($msg)*)); }
    };
}

/// Whether a value of one type can be used as another. A number of any size
/// has its own layout. A word fits it, because lengths and indices are words
/// that can't be large. An empty list has no item type. `ROWS` is a list of
/// such lists.
fn fits(actual: Ty, expected: Ty) -> bool {
    if let (Some((a, m)), Some((b, n))) = (layers(actual), layers(expected)) {
        return m == n
            && (a == b
                || a == NUMS && matches!(b, NATS | LONGS)
                || b == NUMS && matches!(a, NATS | LONGS)
                || tuples(a - STRIDE, b - STRIDE));
    }
    let layout = |t| match payload(t).unwrap_or(t) {
        INT | NAT | RANGE => NAT,
        BOOL | U64 | U32 | U16 | U8 | STATUS => U64,
        t => t,
    };
    let (a, b) = (layout(actual), layout(expected));
    a == b
        || tuples(a, b)
        // A list in another one still has the type of its records.
        || packed(a) && (RECORDS..=END_RECORDS).contains(&b)
        || packed(b) && (RECORDS..=END_RECORDS).contains(&a)
        || actual == Repr::NEVER.ty()
        // An error carries no payload, even when both arms of a join fail.
        || actual == FAILED && (payload(expected).is_some() || packed(expected))
        // Nor does one in a result whose value has no type yet, or is a result.
        || actual == FAILED && matches!(expected, RESULT | PAIR)
        || expected == ANY
        || a == U64 && b == NAT
        || a == NUM && matches!(b, NAT | U64 | INDEX)
        || matches!(a, NAT | U64) && matches!(b, NUM | INDEX)
        || a == EMPTY && list(b)
        || b == EMPTY && list(a)
        || a == ROWS && item(b).is_some_and(list)
        || b == ROWS && item(a).is_some_and(list)
}

/// A list can be made before the types of the tuples in it are known.
fn tuples(a: Ty, b: Ty) -> bool {
    record(a) && record(b) && a.max(b) >= TUPLES
}

/// The layout of the innermost lists, and how many lists hold them. A string
/// is a list of its bytes.
fn layers(t: Ty) -> Option<(Ty, Ty)> {
    let t = payload(t).unwrap_or(t);
    if t == TEXT {
        return Some((BYTES, 0));
    }
    let (t, n) = inner(t)?;
    let t = match t {
        TEXTS => return Some((BYTES, n + 1)),
        INTS | NATS => NATS,
        t => t,
    };
    Some((t, n))
}

fn list(t: Ty) -> bool {
    matches!(payload(t).unwrap_or(t), TEXTS..=ROWS | EMPTY | TEXT | PACKED..=END_PACKED)
}

fn packed(t: Ty) -> bool {
    (PACKED..=END_PACKED).contains(&t)
}

/// A successful result has the representation of its payload.
fn record(t: Ty) -> bool {
    matches!(payload(t).unwrap_or(t), RECORD..=END_RECORD)
}

pub(super) const ANY: Ty = 1000;
/// The list type that a routine returns, and the type of its items.
pub(super) const LIST: Ty = 1001;
pub(super) const ITEM: Ty = 1002;
/// A length, a position or a flag, for which any large number is too large.
pub(super) const INDEX: Ty = 1003;

impl Ssa {
    fn ty(&self, v: Val) -> Ty {
        self.repr[v.index()].ty()
    }

    fn result(&self, i: usize) -> Option<Ty> {
        let End::Return(args) = self.blocks.last()?.end else {
            return None;
        };
        self.args(args).get(i).map(|&v| self.ty(v))
    }

    fn number(&self, v: Val, n: i64) -> bool {
        let num = |&(x, inst): &_| x == v && matches!(inst, Inst::Num(k) if k == n);
        self.code.iter().any(num)
    }

    /// Whether only new records take a value.
    fn holds(&self, v: Val) -> bool {
        self.code.iter().all(|&(_, inst)| {
            let mut read = false;
            inst.inputs(&self.operands, |x| read |= x == v);
            !read || matches!(inst, Inst::Record(_) | Inst::Refill(..))
        })
    }

    /// Whether a value is zero or the number of an error.
    fn stops(&self, v: Val) -> bool {
        let num = |&(x, inst): &_| x == v && matches!(inst, Inst::Num(..=0));
        self.code.iter().any(num)
    }
}

/// Whether an instruction with a vector has the right types, or `None` without one.
fn vector(f: &Ssa, v: Val, inst: Inst) -> Option<bool> {
    let repr = |x: Val| f.repr[x.index()];
    let mut vector = v != Val::NONE && repr(v).lane().is_some();
    inst.inputs(&f.operands, |x| vector |= repr(x).lane().is_some());
    if !vector {
        return None;
    }
    let index = |x| fits(f.ty(x), INDEX);
    let items = |list, x: Val| {
        let t = f.ty(list);
        let t = payload(t).unwrap_or(t);
        match repr(x) {
            Repr::SHORTS => matches!(t, BYTES | TEXT),
            x => item(t) == x.lane().map(Repr::ty),
        }
    };
    Some(match inst {
        Inst::Read(list, at, field) => field == 0 && index(at) && items(list, v),
        Inst::Store(list, at, x, field) => field == 0 && index(at) && items(list, x),
        Inst::Binary(Bin::To, a, _) if repr(v) == Repr::SHORTS => index(a),
        Inst::Binary(Bin::To, a, _) => repr(v).lane() == Some(repr(a)),
        // The sum of a number and every lane, in order.
        Inst::Binary(Bin::Add, a, b) if repr(v) == Repr::DOUBLE => {
            repr(a) == Repr::DOUBLE && repr(b) == Repr::DOUBLES
        }
        Inst::Binary(Bin::Shl | Bin::Shr, a, b) => {
            repr(v) == Repr::SHORTS && repr(a) == repr(v) && index(b)
        }
        Inst::Binary(op, a, b) => {
            let allowed = match op {
                Bin::Add | Bin::Sub | Bin::Mul => true,
                Bin::Div => repr(v) == Repr::DOUBLES,
                Bin::Min | Bin::Max | Bin::And | Bin::Or | Bin::Xor => repr(v) == Repr::SHORTS,
                _ => false,
            };
            allowed && repr(a) == repr(v) && repr(b) == repr(v)
        }
        _ => false,
    })
}

impl Program {
    // The builder emits forward edges and structured loops. Intersect
    // incoming definitions at joins. Every back edge must preserve all
    // definitions that the loop header inherited on entry.
    #[expect(
        clippy::too_many_lines,
        reason = "Check edges alongside their definitions."
    )]
    fn function(&self, f: &Ssa) -> Check {
        require!(!f.repr.contains(&Repr::PENDING), "an open type");
        require!(f.result(0).is_some(), "the last block must return a value");
        require!(f.result(8).is_none(), "at most eight results");
        let mut all = HashSet::new();
        for b in &f.blocks {
            let values = f.code[b.range()].iter().map(|c| c.0);
            for v in b.params().chain(values).filter(|&v| v != Val::NONE) {
                require!(all.insert(v), "{v:?} is defined twice");
            }
        }
        self.renewals(f)?;
        let open = |v: &Val| *v != Val::NONE && numerals(f.ty(*v));
        require!(!all.iter().any(open), "a list of numerals of any size");
        let mut starts = vec![None; f.blocks.len()];
        let mut arms = vec![false; f.blocks.len()];
        starts[0] = Some(HashSet::new());
        for (i, b) in f.blocks.iter().enumerate() {
            if starts[i].is_none() && f.unreached(i) {
                continue;
            }
            let mut known = starts[i]
                .clone()
                .ok_or_else(|| format!("no path reaches block {i}"))?;
            let code = &f.code[b.range()];
            let vector = |v: &Val| f.repr[v.index()].lane().is_some();
            known.extend(b.params());
            require!(!b.params().any(|v| vector(&v)), "a vector passed to {i}");
            self.instructions(f, code, &mut known)?;
            let defined = |v| -> Check {
                require!(known.contains(&v), "{v:?} is used before its definition");
                Ok(())
            };
            let mut edge = |to: BlockId| -> Check {
                let j = to.index();
                require!(j != 0, "edge to entry block");
                let branch = matches!(b.end, End::Branch(..));
                require!(
                    !arms[j] && (!branch || starts[j].is_none()),
                    "two paths into a branch arm"
                );
                arms[j] = branch;
                match &mut starts[j] {
                    None => starts[j] = Some(known.clone()),
                    Some(s) if j > i => s.retain(|v| known.contains(v)),
                    Some(s) => require!(s.is_subset(&known), "invalid back edge to {to:?}"),
                }
                Ok(())
            };
            match b.end {
                End::Return(args) => {
                    require!(i + 1 == f.blocks.len(), "returns before the last block");
                    for &v in f.args(args) {
                        defined(v)?;
                    }
                }
                End::Branch(test, a, b) => {
                    defined(test)?;
                    let tag =
                        matches!(f.ty(test), BOOL | STATUS) || f.repr[test.index()] == Repr::NEVER;
                    require!(tag, "{test:?} is not a condition");
                    for to in [a, b] {
                        require!(
                            f.blocks[to.index()].params.is_empty(),
                            "branch passes no values"
                        );
                        edge(to)?;
                    }
                }
                End::Jump(to, args) => {
                    let params = &f.blocks[to.index()];
                    let n = args.len();
                    require!(n == params.params.len(), "passes {n} values to {to:?}");
                    for (p, &v) in params.params().zip(f.args(args)) {
                        defined(v)?;
                        // Sums may start at integer zero.
                        let zero = f.ty(p) == F64 && f.number(v, 0)
                            // Only the arms for other constructors read a missing field.
                            || f.repr[v.index()] == Repr::MISSING && crate::check::integer(f.ty(p));
                        let (a, b) = (f.ty(v), f.ty(p));
                        let error = b == FAILED && f.stops(v);
                        // A short circuit passes the loop bound as the next index.
                        let stop = a == NAT
                            && b == U64
                            && matches!(params.end, End::Jump(header, args)
                                if header < to && f.args(args).first() == Some(&p));
                        require!(
                            fits(a, b) || record(a) && record(b) || zero || error || stop,
                            "passes {v:?} of type {a} as {p:?} of type {b}"
                        );
                    }
                    edge(to)?;
                }
            }
        }
        // The target tells from the number of a value whether a loop defines it.
        for (last, b) in f.blocks.iter().enumerate() {
            if let End::Jump(to, _) = b.end
                && to.index() <= last
            {
                let blocks = &f.blocks[to.index()..=last];
                // Counted loops repeat the test at the back edge.
                // A search exits through a branch in the body.
                require!(
                    matches!(blocks[0].end, End::Branch(_, body, exit)
                        if body.index() == to.index() + 1 && exit.index() == last + 1)
                        || matches!(blocks[0].end, End::Jump(body, args)
                            if args.is_empty() && blocks[0].code.is_empty()
                            && body.index() == to.index() + 1 && last + 1 < f.blocks.len()),
                    "the loop at {to:?} must fall through to its exit"
                );
                let Some(first) = blocks[0].params().next() else {
                    return Err("a counted loop needs an index".into());
                };
                let inside: HashSet<_> = blocks
                    .iter()
                    .flat_map(|b| b.params().chain(f.code[b.range()].iter().map(|c| c.0)))
                    .collect();
                let is_number = |v| {
                    let mut code = f.code.iter();
                    code.any(|c| c.0 == v && matches!(c.1, Inst::Num(_)))
                };
                let mut ordered = true;
                f.inputs(to.index(), last, |v| {
                    ordered &= is_number(v) || inside.contains(&v) == (v >= first);
                });
                require!(ordered, "a loop reads a value with a wrong number");
            }
        }
        Ok(())
    }

    /// A new record fills this memory once on every path. A helper may
    /// receive it as the last argument and fill it there.
    fn renewals(&self, f: &Ssa) -> Check {
        for (i, block) in f.blocks.iter().enumerate() {
            for at in block.range() {
                let (v, inst) = f.code[at];
                let (x, kept, words) = match inst {
                    Inst::Renew(x, taken, _, kept, words) => (x, taken & kept, words),
                    Inst::Space(words) => (v, 0, words),
                    _ => continue,
                };
                self.fills(f, x, (i, at + 1), Some(kept), words)?;
            }
        }
        Ok(())
    }

    fn fills(&self, f: &Ssa, x: Val, start: (usize, usize), kept: Option<u16>, words: u8) -> Check {
        let kept_field =
            |i: u32| i > 0 && i < u32::from(words) && kept.unwrap_or(0) & (1 << i) != 0;
        let mut seen = HashSet::from([start.0]);
        let mut pending = vec![start];
        'path: while let Some((b, from)) = pending.pop() {
            for &(_, inst) in &f.code[from..f.blocks[b].range().end] {
                match inst {
                    Inst::Field(y, i) if x == y && kept_field(i) => (),
                    Inst::Refill(args, _) if f.args(args)[0] == x => {
                        require!(
                            args.len() == 1 + usize::from(words) && !f.args(args)[1..].contains(&x),
                            "invalid refill of {x:?}"
                        );
                        continue 'path;
                    }
                    Inst::Call(id, args) if kept.is_some() && f.args(args).last() == Some(&x) => {
                        require!(
                            !f.args(args)[..args.len() - 1].contains(&x),
                            "passed {x:?} twice"
                        );
                        let g = &self.functions[&id.index()];
                        let p = g.blocks[0].params().next_back().unwrap();
                        self.fills(g, p, (0, g.blocks[0].range().start), None, words)?;
                        continue 'path;
                    }
                    _ => inst.inputs(&f.operands, |y| assert_ne!(x, y, "{inst:?}")),
                }
            }
            let mut end = f.blocks[b].end;
            require!(!matches!(end, End::Return(_)), "lost the memory of {x:?}");
            end.each_target(|to| {
                if seen.insert(to.index()) {
                    pending.push((to.index(), f.blocks[to.index()].range().start));
                }
            });
        }
        Ok(())
    }

    fn instructions(&self, f: &Ssa, code: &[(Val, Inst)], known: &mut HashSet<Val>) -> Check {
        let mut pending: Vec<(u32, Ty)> = vec![];
        for &(v, inst) in code {
            let mut valid = true;
            inst.inputs(&f.operands, |x| valid &= known.contains(&x));
            require!(valid, "operand used before its definition in {inst:?}");
            let effect = matches!(
                inst,
                Inst::Effect(..) | Inst::ReleaseRest(..) | Inst::Renew(..) | Inst::Vacate(..)
            );
            require!(effect == (v == Val::NONE), "invalid result of {inst:?}");
            match (inst, pending.pop()) {
                (Inst::Result(i), Some((k, t))) if i == k => {
                    require!(fits(t, f.ty(v)), "wrong result {i} in {v:?}");
                }
                (Inst::Result(_), _) => return Err(format!("misplaced {inst:?}")),
                (_, None) => (),
                _ => return Err(format!("missing call result at {inst:?}")),
            }
            if !self.fits(f, v, inst) {
                let mut types = vec![];
                inst.inputs(&f.operands, |x| types.push(f.ty(x)));
                return Err(format!("{v:?} = {inst:?} has inputs of types {types:?}"));
            }
            if let Inst::Call(id, _) = inst {
                let callee = &self.functions[&id.index()];
                pending = (1..)
                    .map_while(|i| Some((i, callee.result(wide(i))?)))
                    .collect();
                pending.reverse();
            }
            if matches!(inst, Inst::Call(..) | Inst::Host(..) | Inst::Effect(..)) {
                known.retain(|x| f.repr[x.index()].lane().is_none());
            }
            if !effect {
                known.insert(v);
            }
        }
        require!(pending.is_empty(), "missing call result");
        Ok(())
    }

    /// Whether the first field of a record can be its tag, if it needs one.
    fn tags(&self, f: &Ssa, record: Val, first: Val) -> bool {
        !self.tagged.has(f.repr[record.index()]) || fits(f.ty(first), U32)
    }

    /// Whether an instruction's operands and result have the right types.
    #[expect(clippy::too_many_lines, reason = "Each instruction has one arm.")]
    fn fits(&self, f: &Ssa, v: Val, inst: Inst) -> bool {
        let is = |x: Val, t: Ty| fits(f.ty(x), t);
        // After `?`, a list still has the representation of the successful result.
        let element = |x| {
            let t = f.ty(x);
            item(payload(t).unwrap_or(t))
        };
        if let Some(fits) = vector(f, v, inst) {
            return fits;
        }
        match inst {
            // An error is negative in the first word. Any second word is an unused 0.
            // A value that can be an error has another type, so `inline` can read
            // the fields of any record.
            // A field that a later call fills starts at 0.
            Inst::Num(n) if (RECORD..=END_RECORD).contains(&f.ty(v)) => n == 0 && f.holds(v),
            Inst::Num(..0)
                if f.ty(v) == FAILED
                    || payload(f.ty(v)).is_some() && (record(f.ty(v)) || list(f.ty(v))) =>
            {
                true
            }
            Inst::Num(n) if f.repr[v.index()].exact() => (-SMALL..SMALL).contains(&n),
            Inst::Num(n) => n == 0 || is(v, INDEX) || is(v, F64),
            Inst::Numeral(..) => is(v, INDEX),
            Inst::Words(..) => false,
            Inst::Argc => is(v, U64),
            Inst::Space(_) => record(f.ty(v)),
            // A constructor without fields is a literal too.
            Inst::Literal(..) => list(f.ty(v)) || record(f.ty(v)),
            Inst::Move(x) => list(f.ty(x)) && is(x, f.ty(v)),
            Inst::Length(x) => list(f.ty(x)) && is(v, U64),
            Inst::Read(list, at, size @ (4 | 8)) if is(list, BYTES) || is(list, TEXT) => {
                is(at, INDEX) && is(v, if size == 4 { U32 } else { U64 })
            }
            Inst::Read(list, at, _) | Inst::MoveItem(list, at) => {
                // Strings are compared as lists of bytes.
                let t = f.ty(list);
                let t = payload(t).unwrap_or(t);
                let list = if t == TEXT { BYTES } else { t };
                // The items of a list that starts empty can have any type.
                is(at, INDEX)
                    && (list == EMPTY || packed(list) || item(list).is_some_and(|t| is(v, t)))
            }
            Inst::StoreBytes(to, at, x) => is(to, BYTES) && is(at, INDEX) && is(x, U64),
            Inst::Store(to, at, x, _) | Inst::Replace(to, at, x, _) => {
                // Slot -1 is the length. A record's fields have their own types.
                let fits = match element(to) {
                    _ if f.ty(to) == U64 => f.number(at, 0) && f.repr[x.index()].pointer(),
                    _ if f.number(at, -1) => is(x, INDEX),
                    None => record(f.ty(to)) || packed(f.ty(to)),
                    Some(t) => is(x, t),
                };
                fits && is(at, INDEX)
            }
            Inst::Field(x, 0) if self.tagged.has(f.repr[x.index()]) => f.ty(v) == U32,
            Inst::Field(x, _) | Inst::ReleaseRest(x, ..) | Inst::Renew(x, ..) => record(f.ty(x)),
            Inst::Refill(args, _) => {
                let [old, tag, ..] = f.args(args) else {
                    return false;
                };
                record(f.ty(v)) && record(f.ty(*old)) && self.tags(f, v, *tag)
            }
            Inst::Record(args) => {
                record(f.ty(v)) && args.len() <= 64 && self.tags(f, v, f.args(args)[0])
            }
            Inst::Effect(op, x) => {
                matches!(op, Host::Drop | Host::Hold | Host::Manage | Host::Pin)
                    && (record(f.ty(x)) || list(f.ty(x)) || f.repr[x.index()].number())
            }
            Inst::TakeField(x, i) => {
                record(f.ty(x)) && i < 64 && (record(f.ty(v)) || list(f.ty(v)))
            }
            Inst::Vacate(x, at, _) => {
                is(at, INDEX)
                    && (packed(f.ty(x)) || element(x).is_some_and(|t| record(t) || list(t)))
            }
            Inst::TakeItem(x, at, _) => {
                is(at, INDEX)
                    && (packed(f.ty(x)) || element(x).is_some_and(|t| is(v, t)))
                    && (record(f.ty(v)) || list(f.ty(v)))
            }
            Inst::Binary(op, a, b) => match op {
                _ if op.compares() => {
                    // A missing line is 0. An error in place of a list or a record is negative.
                    let pointer = record(f.ty(a)) || list(f.ty(a)) || f.ty(a) == FAILED;
                    let missing = pointer && (f.stops(b) || f.ty(b) == FAILED)
                        || f.ty(a) == TRY + TEXT && f.number(b, 0);
                    let numbers = is(a, INDEX) && is(b, INDEX);
                    is(v, if op == Bin::Order { U64 } else { BOOL })
                        && (numbers || is(a, F64) && is(b, F64) || missing)
                }
                // An error can move to a result of another type.
                Bin::To => {
                    is(a, INDEX) && (is(v, INDEX) || is(v, F64))
                        || f.ty(v) == FAILED
                        || f.ty(a) == FAILED
                }
                Bin::Xor if is(v, F64) => is(a, F64) && f.number(b, i64::MIN) || f.number(b, 0),
                // Combining word constants can fold a sign change into to_bits.
                Bin::Xor if is(a, F64) => is(v, U64) && (f.number(b, 0) || f.number(b, i64::MIN)),
                Bin::Shl | Bin::Shr => is(a, f.ty(v)) && is(b, INDEX),
                // The address of a field.
                Bin::Add if f.ty(v) == U64 && record(f.ty(a)) => f.repr[b.index()] == Repr::WORD,
                _ if matches!(f.ty(v), F64 | U8 | U16 | U32) => is(a, f.ty(v)) && is(b, f.ty(v)),
                // The compiler also counts with words, from a length that a program gave it.
                _ => is(a, INDEX) && is(b, INDEX) && is(v, INDEX),
            },
            // The old list supplies memory. Its item type can differ if the
            // new items take the same space and both lists hold plain words.
            Inst::Host(Host::ArrayOver, args) => {
                let &[n, old] = f.args(args) else {
                    return false;
                };
                is(n, INDEX)
                    && f.repr[old.index()].stride() == f.repr[v.index()].stride()
                    && [old, v].iter().all(|&x| {
                        let r = f.repr[x.index()];
                        list(r.ty())
                            && !r.can_fail()
                            && !r.has_records()
                            && crate::share::mode(f, x) == 0
                    })
            }
            Inst::Host(routine, args) => {
                let (params, result) = routine.signature();
                let expected = |t| match t {
                    LIST => f.ty(v),
                    ITEM => element(v).unwrap_or(ANY),
                    t => t,
                };
                let args = f.args(args);
                if args.len() != params.len() {
                    return false;
                }
                let related = match routine {
                    Host::EqualWords => {
                        // Both can be results that are known to have a value.
                        let t = f.ty(args[0]);
                        crate::check::word_equality(payload(t).unwrap_or(t)) && is(args[1], t)
                    }
                    Host::Flatten => element(args[0]).is_some_and(|t| is(v, t) && is(args[1], t)),
                    _ => true,
                };
                related
                    && args.iter().zip(params).all(|(&x, &t)| is(x, expected(t)))
                    && if result == LIST {
                        list(f.ty(v))
                    } else {
                        is(v, result)
                    }
            }
            Inst::Global(slot) => {
                let id = self.constants.get(usize::from(slot).wrapping_sub(1));
                id.is_some_and(|id| self.returns(*id, f.ty(v)))
            }
            Inst::Call(callee, args) => {
                let g = &self.functions[&callee.index()];
                let args = f.args(args);
                args.len() == g.arity()
                    && args
                        .iter()
                        .zip(g.blocks[0].params())
                        // The function may not use what a parameter of the type stands for.
                        .all(|(&x, p)| is(x, g.ty(p)) || record(f.ty(x)) && record(g.ty(p)))
                    && self.returns(callee.index(), f.ty(v))
            }
            Inst::Result(_) => true, // checked with the call
        }
    }

    /// Whether a function's first result can be used as `t`.
    fn returns(&self, id: usize, t: Ty) -> bool {
        // `fail : Str -> Step(a)` never decides `a`. Each call can, as can each
        // use of a generic constant.
        let result = self.functions[&id].result(0);
        result.is_some_and(|x| fits(x, t) || record(x) && record(t))
    }
}

#[test]
fn forward_results() {
    assert!(verify(
        "main.fn",
        r#"main!(h) -> h.run!(|{args}| (
  x = f(0)
  y = f(1)
  "${(x == y).select(1, 0)} ${(flag(0) == flag(1)).select(1, 0)}"
))
f(i) -> g(i)
g(i) -> if i == 0 then -0.0 else 0.0
flag(i) -> i == 0"#,
    ));
}

#[test]
fn share_a_word_computed_by_two_inlined_calls() {
    let text = "mix : (U64, U64) -> U64
mix(x, y) -> x ^ y
loop : (Nat, U64) -> U64
loop(n, x) -> if n == 0 then x else loop(n - 1, mix(x, 255) * mix(x, 255))
main!(h) -> (
  n = h.args!().size()
  h.exit!(U8.wrap(loop(n, U64.wrap(n))))
)";
    let program = build("main.fn", text).unwrap();
    assert!(program.functions.values().any(|f| {
        code(f)
            .iter()
            .any(|op| matches!(op, Inst::Binary(Bin::Mul, x, y) if x == y))
    }));
}

#[test]
fn fold_the_word_offset_of_a_packed_item() {
    let text = "Point = {x: Nat, y: Nat}
at : (List(Point), Nat) -> Point
at(xs, i) -> xs.get(i).ok_or({x: 1, y: 2})

main!(h) -> (
  n = h.args!().size()
  xs = [{x: n, y: n + 1}]
  h.exit!(U8.wrap(at(xs, 0).y))
)";
    let program = build("main.fn", text).unwrap();
    let ops = code(&program.functions[&0]);
    assert!(ops.iter().any(|op| matches!(op, Inst::Read(_, _, 1))));
    assert!(
        !ops.iter()
            .any(|op| matches!(op, Inst::Binary(Bin::Mul, ..)))
    );
}

#[test]
fn copy_a_chain_of_packed_edits() {
    let text = "Point = {x: Nat, y: Nat}
swap : (List(Point), Nat) -> List(Point)
swap(points, i) -> (
  p = points.get(i).ok_or({x: 0, y: 0})
  points = points.update(i, |q| {x: q.y, *q})
  points.update(i, |q| {y: p.x, *q})
)
turns : (List(Point), Nat) -> List(Point)
turns(points, 0) -> points
turns(points, n) -> turns(swap(swap(points, n % 2), 0), n - 1)
main!(h) -> (
  n = h.args!().size()
  points = [{x: n, y: 2}, {x: 3, y: n}]
  done = turns(points, n)
  h.exit!(U8.wrap(done.get(0).ok_or({x: 0, y: 0}).x))
)";
    let program = build("main.fn", text).unwrap();
    // Only `main!` and the loop are left, and the loop only calls itself.
    assert_eq!(program.functions.len(), 2);
}

#[test]
fn search_all_slots_in_the_caller() {
    let text = "seek : (List(U64), U64, U64) -> Nat
seek(xs, key, i) -> (
  if xs.get(i.to_nat()).ok_or(0) == key return i.to_nat()
  seek(xs, key, (i + 1) % U64.wrap(xs.size()))
)
main!(h) -> h.exit!(U8.wrap(seek([1, 2], U64.wrap(h.args!().size() % 2 + 1), 0)))";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let ops = code(main);
    assert!(ops.iter().any(|op| matches!(op, Inst::Read(..))));
    assert!(!ops.iter().any(|op| matches!(op, Inst::Call(..))));
}

#[test]
fn fill_a_field_from_the_next_step() {
    let text = "Chain : [End, Stop, Link(Nat, Chain)]
step : (Chain, Nat) -> Chain
step(End, _) -> End
step(Stop, _) -> Stop
step(Link(x, rest), n) -> CALL
sum : Chain -> Nat
sum(End) -> 0
sum(Stop) -> 1
sum(Link(x, rest)) -> x + sum(rest)
main!(h) -> h.exit!(U8.wrap(sum(step(Link(h.args!().size(), Link(2, End)), 3))))";
    let returns = |call: &str| {
        let program = build("main.fn", &text.replace("CALL", call)).unwrap();
        for f in program.functions.values() {
            program.function(f).unwrap();
        }
        program.functions.values().any(|f| {
            let fills =
                |op: &_| matches!(op, Inst::Store(to, ..) if f.repr[to.index()] == Repr::WORD);
            code(f).iter().any(fills)
        })
    };
    assert!(returns("Link(x + n, step(rest, n))"));
    assert!(returns("Link(x, Link(n, step(rest, n + 1)))"));
    assert!(returns(
        "if x > n then Link(x, step(rest, n)) else step(rest, n)"
    ));
    // Something else reads the result, so the call has to come first.
    assert!(!returns("(next = step(rest, n) Link(sum(next), next))"));
}

#[test]
fn projected_record_needs_no_pointer() {
    no_record_pointer(include_str!("../tests/programs/records/projected_fold.fn"));
    no_record_pointer(include_str!("../tests/programs/records/rotate_fields.fn"));
}

#[test]
fn fold_new_trees_and_share_repeated_subtrees() {
    let text = include_str!("../tests/programs/fusion/tree.fn");
    let program = build("main.fn", text).unwrap();
    let mut recursive = 0;
    for (&id, f) in &program.functions {
        program.function(f).unwrap();
        for op in code(f) {
            assert!(!matches!(op, Inst::Record(..) | Inst::Field(..)));
            if matches!(op, Inst::Call(to, _) if to.index() == id) {
                recursive += 1;
            }
        }
    }
    assert_eq!(recursive, 1);
}

#[test]
fn recursive_results_keep_the_fields_read_after_a_call() {
    let program = build(
        "main.fn",
        include_str!("../tests/programs/records/summary.fn"),
    )
    .unwrap();
    for f in program.functions.values() {
        program.function(f).unwrap();
        for &(_, op) in &f.code {
            if let Inst::Record(args) = op {
                assert!(args.len() <= 3);
            }
        }
    }
    let source = r#"Pair = {x: Nat, y: Str}
        pair(n) -> if n == 0 then {x: n, y: "hello"} else pair(n - 1)
        main!(h) -> h.exit!(U8.wrap(pair(h.args!().size()).x))"#;
    no_record_pointer(source);
}

#[test]
fn two_folds_share_one_tree_builder() {
    no_record_pointer(include_str!("../tests/programs/fusion/two_weights.fn"));
    no_record_pointer(include_str!("../tests/programs/fusion/two_folds.fn"));
    let source = include_str!("../tests/programs/fusion/tree.fn");
    no_record_pointer(&source.replace("weight(grow(n))", "(t = grow(n) weight(t) + weight(t))"));
}

#[test]
fn fold_a_tree_after_an_unrelated_loop() {
    let source = include_str!("../tests/programs/fusion/tree.fn");
    let (trees, _) = source.split_once("main!").unwrap();
    no_record_pointer(&format!(
        r#"{trees}main!(h) -> (
  n = h.args!().size()
  t = grow(n)
  x = n.times(0, |m| 2 * m + n)
  h.println!("after the loop")
  h.exit!(U8.wrap(x + weight(t)))
)"#
    ));
}

#[test]
fn fused_trees_keep_large_forwarded_arguments() {
    let text = "Tree : [Empty, Branch(Nat, Tree, Tree)]
grow : (Nat, Nat) -> Tree
grow(0, _) -> Empty
grow(n, x) -> Branch(x, grow(n - 1, x), grow(n - 1, x))
weight : Tree -> Nat
weight(Empty) -> 0
weight(Branch(n, left, right)) -> n + weight(left) + weight(right)
main!(h) -> h.exit!(U8.wrap(weight(grow(h.args!().size(), 2305843009213693953))))";
    let program = build("main.fn", text).unwrap();
    let worker = program.functions.values().find(|f| f.arity() == 2).unwrap();
    assert!(!worker.ranges[1].small());
    assert!(!code(worker).iter().any(|op| matches!(op, Inst::Record(..))));
}

#[test]
fn keep_a_tree_with_other_uses_or_a_partial_fold() {
    let source = include_str!("../tests/programs/fusion/tree.fn");
    let (trees, _) = source.split_once("main!").unwrap();
    for use_of_tree in [
        "weight(t) + weight(t) + weight(t)",
        "weight(t) + (if n == 0 then 0 else weight(t))",
        "if n == 0 then 0 else weight(t)",
        "n.times(0, |x| x + weight(t))",
    ] {
        let text = format!(
            "{trees}main!(h) -> (
  n = h.args!().size()
  t = grow(n)
  h.exit!(U8.wrap({use_of_tree}))
)"
        );
        assert!(makes_records(&text));
    }
    let partial = source
        .replace("left, right", "left, _")
        .replace(" + 2 * weight(right)", "");
    assert!(makes_records(&partial));
    let shifts = source.replace("2 * weight(right)", "(weight(right) << n)");
    assert!(makes_records(&shifts));
}

fn no_record_pointer(text: &str) {
    let program = build("main.fn", text).unwrap();
    for f in program.functions.values() {
        program.function(f).unwrap();
        for &(_, op) in &f.code {
            assert!(!matches!(op, Inst::Record(..) | Inst::Field(..)));
        }
    }
}

#[test]
fn errors_join_before_the_result_type_is_known() {
    let text = r#"main!(h) -> h.exit!(U8.wrap(U64.from_str("9").ok_or(0)))"#;
    assert!(verify("main.fn", text));
    assert!(!fits(FAILED, NAT));
}

#[test]
fn discard_only_the_call_in_the_wildcard_binding() {
    let text = "f : Nat -> Nat
f(n) -> if n > 9 then f(n - 1) else n + 1
main!(h) -> (
  n = h.args!().size()
  x = f(n)
  _ = x
  _ = f(n + 1)
  h.exit!(U8.wrap(x))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let calls = main.code.iter().filter(|c| matches!(c.1, Inst::Call(..)));
    assert_eq!(calls.count(), 1);
}

#[test]
fn match_a_small_record_without_allocating() {
    let text = "Vec : {x: Nat, y: Nat}
add : (Vec, Vec) -> Vec
add(Vec({x, y}), Vec({x: u, y: v})) -> Vec({x: x + u, y: y + v})
walk : (Vec, Nat) -> Vec
walk(p, n) -> if n > 0 then walk(add(p, p), n - 1) else p
main!(h) -> h.exit!(U8.wrap(walk(Vec({x: 1, y: 2}), h.args!().size()).y))";
    let program = build("main.fn", text).unwrap();
    for ssa in program.functions.values() {
        program.function(ssa).unwrap();
        let mut code = ssa.blocks.iter().flat_map(|b| &ssa.code[b.range()]);
        assert!(!code.any(|c| matches!(c.1, Inst::Record(..))));
    }
}

#[test]
fn copy_a_helper_whose_checks_just_pass_errors_on() {
    let text = "Item = {count: Nat, total: Nat}
item : Nat -> Result(Item, [Empty])
item(n) -> (
  n > 0 else return Error(Empty)
  n < 17 else return Error(Empty)
  n % 3 == 1 else return Error(Empty)
  Ok({count: n + 1, total: n + 3})
)
main!(h) -> (
  n = h.args!().size()
  item(n) is Ok(a) else return h.exit!(1)
  item(n + 3) is Ok(b) else return h.exit!(2)
  h.exit!(U8.wrap(a.count + b.total))
)";
    let program = build("main.fn", text).unwrap();
    assert_eq!(program.functions.len(), 1);
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(!code(main).iter().any(|i| matches!(i, Inst::Call(..))));
}

#[test]
fn return_the_record_in_a_result_as_fields() {
    let text = "Word = {size: Nat, rest: List(U8)}
word : List(U8) -> Result(Word, [Empty])
word(bytes) -> (
  size = bytes.keep_while(|b| b != ' ').size()
  size > 0 else return Error(Empty)
  Ok({size, rest: bytes.drop(size + 1)})
)
second : List(U8) -> Result(Word, [Empty])
second(bytes) -> (
  first = word(bytes)?
  next = word(first.rest)?
  Ok({size: first.size + next.size, *next})
)
main!(h) -> (
  h.stdin.read_all!() is Ok(bytes) else return h.exit!(1)
  second(bytes) is Ok({size, rest}) else return h.exit!(2)
  h.exit!(U8.wrap(size + rest.size()))
)";
    let program = build("main.fn", text).unwrap();
    for f in program.functions.values() {
        program.function(f).unwrap();
        assert!(!code(f).iter().any(|i| matches!(i, Inst::Record(..))));
    }
}

#[test]
fn read_fields_before_a_join_instead_of_building_a_fallback() {
    let text = "Item = {name: Str, size: Nat, count: Nat}
item : (List(Item), Nat) -> Item
item(items, i) -> items.get(i).ok_or({name: \"\", size: 0, count: 1})
main!(h) -> (
  n = h.args!().size()
  items = List.range(9).map(|i| {name: \"${i}\", size: i * n, count: i})
  h.exit!(U8.wrap(item(items, n).size + item(items, 20).count))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let records = |i: &&_| matches!(i, Inst::Record(..));
    // The list holds the fields of each item.
    assert_eq!(code(main).iter().filter(records).count(), 0);
}

#[test]
fn compare_part_of_a_list_in_place() {
    let text = "main!(h) -> (
  n = h.args!().size()
  xs = List.range(20).map(U8.wrap)
  front = xs.keep(n)
  long = [0, 1, 2, 3, 4, 5, 6, 7, 8]
  h.exit!(U8.wrap([front == long, xs.drop(n) == xs, xs.slice(n, 2) == front].count(|x| x)))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let ops = code(main);
    let compares = |i: &_| matches!(i, Inst::Host(Host::EqualPart, _));
    assert_eq!(ops.iter().filter(|i| compares(i)).count(), 3);
    let copies = |i: &_| matches!(i, Inst::Host(Host::Prefix | Host::Suffix, _));
    assert!(!ops.iter().any(copies));
}

#[test]
fn only_the_string_variant_needs_a_slice() {
    let text = r#"Value : [Label(Str), Number(U64), Empty]
main!(h) -> h.run!(|{args}| (
  text = "a=b".split_once("=") is (
    Ok({before: _, after: s}) then s
    Error(_) then ""
  )
  x = if args.size() > 1 then Label(text) else Empty
  x is (
    Number(n) then "${n.to_nat()}"
    Label(_) then "label"
    Empty then "empty"
  )
))"#;
    assert!(verify("main.fn", text));
}

#[test]
fn walk_named_slices_and_both_inputs_of_map2() {
    let text = "main!(h) -> (
  n = h.args!().size()
  xs = List.range(20).map(|i| i * i)
  a = xs.slice(n, n + 2)
  k = n + 1
  b = a.sum()
  c = xs.map2(xs.drop(k), |x, y| x + y).sum()
  h.exit!(U8.wrap(b + c))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(
        !code(main)
            .iter()
            .any(|i| matches!(i, Inst::Host(Host::Suffix | Host::Sublist, _)))
    );
}

#[test]
fn pass_list_tail_by_index_and_move_the_accumulator() {
    let text = "fill : (List(Nat), List(Nat)) -> List(Nat)
fill([], ys) -> ys
fill([x, *xs], ys) -> (
  next = if x == 0 then ys else ys.set(0, x)
  fill(xs, next)
)
main!(h) -> h.exit!(U8.wrap(fill([1, 0, 3], [0]).get(0).ok_or(0)))";
    let program = build("main.fn", text).unwrap();
    let caller = &program.functions[&0];
    assert!(caller.code.iter().all(|c| !matches!(
        c.1,
        Inst::Host(Host::SetWord | Host::Append | Host::Swap, _)
    )));
    let f = program.functions.values().find(|f| f.arity() == 3).unwrap();
    program.function(f).unwrap();
    let mut stored = false;
    for b in &f.blocks {
        for &(_, op) in &f.code[b.range()] {
            assert!(!matches!(
                op,
                Inst::Host(Host::Suffix | Host::Sublist | Host::SetWord, _)
            ));
            stored |= matches!(op, Inst::Store(..) | Inst::Replace(..));
            if let Inst::Call(_, args) = op {
                assert_eq!(f.args(args)[0], Val::new(0));
            }
        }
    }
    assert!(stored);
}

#[test]
fn move_a_checked_item_that_gets_replaced() {
    let text = "add : (List(List(Nat)), Nat) -> List(List(Nat))
add(xs, i) -> (
  xs.get(i) is Ok(x) else return xs
  add(xs.set(i, x.append(3)), i + 1)
)
main!(h) -> h.exit!(U8.wrap(add([[1]], 0).size()))";
    let program = build("main.fn", text).unwrap();
    let add = &program.functions[&1];
    program.function(add).unwrap();
    let mut code = add.blocks.iter().flat_map(|b| &add.code[b.range()]);
    assert!(code.any(|c| matches!(c.1, Inst::TakeItem(..))));
}

#[test]
fn reuse_a_list_if_every_iteration_keeps_it_private() {
    for (step, extra, private) in [
        ("xs.update(i, .add(1))", "", true),
        ("xs.update(i, .add(1))", " + a.sum()", false),
        (
            "if i == 1 then [1, 2, 3] else xs.update(i, .add(1))",
            "",
            false,
        ),
    ] {
        let text = format!(
            "main!(h) -> (
  n = h.args!().size()
  a = List.repeat(n, 3)
  b = List.range(n).fold(a, |xs, i| {step})
  h.exit!(U8.wrap(b.sum(){extra}))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let f = &program.functions[&0];
        program.function(f).unwrap();
        let ops = code(f);
        assert_eq!(ops.iter().any(|i| matches!(i, Inst::Move(_))), private);
        assert_eq!(
            ops.iter()
                .any(|i| matches!(i, Inst::Host(Host::Private, _))),
            !private
        );
    }
}

#[test]
fn only_changed_fields_need_join_parameters() {
    let text = "Point = {x: Nat, y: Nat, z: Nat}
move : (Point, Bool) -> Point
move(p, flag) -> (
  q = if flag then {x: p.z, z: p.x, *p} else p
  if flag then q else {x: q.x, *q}
)
main!(h) -> (
  p = move({x: 2, y: 3, z: 4}, h.args!().size() == 1)
  h.exit!(U8.wrap(p.x + p.y + p.z))
)";
    let program = build("main.fn", text).unwrap();
    let f = &program.functions[&0];
    program.function(f).unwrap();
    let widths: Vec<_> = f.blocks.iter().map(|b| b.params.len()).collect();
    assert_eq!(widths, [0, 0, 0, 2, 0, 0, 0]);
}

#[test]
fn storing_an_outer_record_needs_its_shared_child_once() {
    let text = "Point = {x: Nat}
Edge = {a: Point, b: Point}
main!(h) -> (
  p = {x: h.args!().size()}
  e = {a: p, b: p}
  xs = [e, e]
  h.exit!(U8.wrap(xs.get(0).ok_or(e).b.x))
)";
    let program = build("main.fn", text).unwrap();
    let f = &program.functions[&0];
    program.function(f).unwrap();
    let code = f.blocks.iter().flat_map(|b| &f.code[b.range()]);
    let records = code.filter(|(_, inst)| matches!(inst, Inst::Record(..)));
    assert_eq!(records.count(), 2);
}

#[test]
fn readers_borrow_through_joins_folds_and_recursion() {
    for text in [
        "Tree : [Empty, Node(Tree, Tree)]
size : Tree -> Nat
size(Empty) -> 0
size(Node(a, b)) -> 1 + size(a) + size(b)
main!(h) -> h.exit!(U8.wrap(size(Node(Empty, Empty))))",
        "size : (List(List(Nat)), Nat) -> Nat
size(xs, i) -> if i > 9 then size(xs, i - 1) else xs.get(i).ok_or([]).size()
main!(h) -> h.exit!(U8.wrap(size([[1], [2]], h.args!().size())))",
        "Row = {items: List(Nat)}
size : List(Row) -> Nat
size(rows) -> rows.fold(0, |n, row| n + row.items.size())
main!(h) -> h.exit!(U8.wrap(size([{items: [1, 2]}])))",
    ] {
        let program = build("main.fn", text).unwrap();
        let size = &program.functions[&1];
        program.function(size).unwrap();
        let mut code = size.blocks.iter().flat_map(|b| &size.code[b.range()]);
        assert!(
            code.clone()
                .any(|c| matches!(c.1, Inst::Read(..) | Inst::Field(..)))
        );
        assert!(!code.any(|c| counts_pointer(size, &c.1)));
    }
}

#[test]
fn release_an_input_before_allocating_and_borrow_one_read_later() {
    let text = "grow : (List(U8), List(Nat), List(U16)) -> Nat
grow(xs, ys, zs) -> (
  n = xs.size()
  fresh = ys.append(n)
  fresh.sum() + zs.size()
)
main!(h) -> (
  n = h.args!().size()
  h.exit!(U8.wrap(grow(List.repeat(U8.wrap(1), n), [2], List.repeat(U16.wrap(3), n))))
)";
    let program = build("main.fn", text).unwrap();
    let grow = &program.functions[&1];
    program.function(grow).unwrap();
    assert!(!grow.repr[0].is_borrowed());
    assert!(grow.repr[2].is_borrowed());
}

#[test]
fn borrow_only_inputs_that_cannot_alias_an_update() {
    for (item, borrow) in [("U8", true), ("Nat", false)] {
        let text = format!(
            "grow : (List({item}), List(Nat), Nat) -> List(Nat)
grow(xs, ys, 0) -> ys
grow(xs, ys, n) -> grow(xs, ys.append(xs.size()), n - 1)
main!(h) -> h.exit!(U8.wrap(grow([1], [2], h.args!().size()).sum()))"
        );
        let program = build("main.fn", &text).unwrap();
        let grow = &program.functions[&1];
        program.function(grow).unwrap();
        assert_eq!(grow.repr[0].is_borrowed(), borrow);
        assert!(!grow.repr[1].is_borrowed());
    }
}

#[test]
fn borrow_the_arguments_of_a_long_function() {
    // Each list that grows is numbered higher than `xs`, some by 64.
    for count in 20..28 {
        let grown = " + make(n).append(n).size()".repeat(count);
        let text = format!(
            "make : Nat -> List(Nat)
make(n) -> if n > 5 then make(n / 2).append(n) else [n]
long : (List(U8), Nat) -> Nat
long(xs, n) -> xs.get(n{grown}).ok_or(0).to_nat()
main!(h) -> (
  xs = [U8.wrap(h.args!().size())]
  h.exit!(U8.wrap(long(xs, xs.size()) + long(xs, 7) + xs.size()))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let mut long = program.functions.values().filter(|f| f.repr.len() > 64);
        assert!(long.any(|f| f.repr[0].is_borrowed()), "{count}");
    }
}

#[test]
fn copy_a_slice_from_a_live_list_of_plain_items() {
    for (item, plain) in [
        ("U8.wrap(i)", true),
        ("U32.wrap(i)", true),
        ("i", false),
        ("\"${i}\"", false),
    ] {
        let text = format!(
            r#"main!(h) -> h.run!(|{{args}}| (
  n = args.size()
  xs = List.range(n).map(|i| {item})
  part = xs.slice(n / 2, n + 1).reverse()
  "${{part}} ${{xs}}"
))"#
        );
        let program = build("main.fn", &text).unwrap();
        let copies = program.functions.values().any(|f| {
            code(f)
                .iter()
                .any(|op| matches!(op, Inst::Host(Host::CopySlice, _)))
        });
        assert_eq!(copies, plain, "{item}");
    }
}

#[test]
fn parts_of_a_split_need_a_copy_only_if_something_keeps_them() {
    let build = |first: &str, second: &str| {
        let text = format!(
            "read : (List(Str), Nat) -> List(Str)
read(lines, h) -> lines.map(|line| line.split(\",\") is (
  [n, *] if {first} then \"\"
  [_, name] then {second}
  _ then \"\"
))
main!(h) -> h.exit!(U8.wrap(read(h.args!().map(|x| Str.from_utf8(x).ok_or(\"\")), h.args!().size()).size()))"
        );
        let program = build("main.fn", &text).unwrap();
        let counts = program.functions.values().map(|f| {
            let count = |op| {
                let is = |i: &&Inst| matches!(i, Inst::Host(x, _) if *x == op);
                code(f).iter().filter(is).count()
            };
            [Host::SplitPrefix, Host::CopyPart].map(count)
        });
        counts.max().unwrap()
    };
    for first in ["Nat.from_str(n) == Ok(7)", "h > 1"] {
        let [splits, copies] = build(first, "name");
        assert!(splits > 0 && copies == splits);
    }
    let [splits, copies] = build(
        "Nat.from_str(n) == Ok(7)",
        "if name == \"b\" then \"x\" else \"y\"",
    );
    assert!(splits > 0 && copies == 0);
}

#[test]
fn copy_a_part_only_for_the_error_that_keeps_it() {
    let text = "number : Str -> Result(Nat, [Bad(Str)])
number(text) -> Nat.from_str(text).set_error(Bad(text))
sum : Str -> Result(Nat, [Bad(Str), Other])
sum(line) -> line.split(\",\") is (
  [a, b] then Ok(number(a)? + number(b)?)
  _ then Error(Other)
)
main!(h) -> (
  line = Str.from_utf8(h.args!().first().ok_or([])).ok_or(\"\")
  shown = sum(line) is (
    Ok(n) then \"${n}\"
    Error(Bad(text)) then text
    Error(Other) then \"\"
  )
  h.println!(shown)
  h.exit!(0)
)";
    let program = build("main.fn", text).unwrap();
    let all = || program.functions.values().flat_map(code);
    let uses = |op| {
        all()
            .filter(|i| matches!(i, Inst::Host(x, _) if *x == op))
            .count()
    };
    assert!(uses(Host::SplitPrefix) > 0 && uses(Host::Sublist) > 0);
    assert_eq!(uses(Host::CopyPart), 0);
}

#[test]
fn forward_the_fields_of_a_tail_call_through_nested_joins() {
    let text = "add : (Map(Nat, Nat), Nat) -> Map(Nat, Nat)
add(m, n) -> if n > 100 then add(m, n - 100) else m.update_or(n, 0, .add(1))

walk : (List(U8), Map(Nat, Nat)) -> Map(Nat, Nat)
walk([], counts) -> counts
walk([x, *rest], counts) ->
  if x == 0 then walk(rest, counts)
  else walk(rest, add(counts, x.to_nat()))

main!(h) -> h.exit!(U8.wrap(walk([1, 0, 2], Map.empty).size()))";
    let program = build("main.fn", text).unwrap();
    let mut tails = 0;
    for (&id, f) in &program.functions {
        for block in &f.blocks {
            let End::Jump(to, args) = block.end else {
                continue;
            };
            let code = &f.code[block.range()];
            let join = &f.blocks[to.index()];
            if args.len() > 1
                && matches!(join.end, End::Jump(..))
                && code
                    .iter()
                    .any(|c| matches!(c.1, Inst::Call(g, _) if g.index() == id))
            {
                assert!(crate::ssa::returned_call(code, f.args(args)).is_some());
                assert!(f.forwards(join));
                tails += 1;
            }
        }
    }
    assert_eq!(tails, 2);
}

#[test]
fn mutual_tail_calls_need_no_release_afterwards() {
    let text = "first : (List(Nat), Nat) -> Nat
first(xs, 0) -> xs.size()
first(xs, n) -> second(xs, n - 1)
second : (List(Nat), Nat) -> Nat
second(xs, 0) -> xs.size()
second(xs, n) -> first([xs.size(), n, n + 1, n + 2, n + 3, n + 4, n + 5], n - 1)
main!(h) -> (
  xs = [h.args!().size()]
  h.exit!(U8.wrap(first(xs, 10) + second(xs, 20)))
)";
    let program = build("main.fn", text).unwrap();
    for id in [1, 2] {
        let f = &program.functions[&id];
        assert!(
            f.blocks
                .iter()
                .any(|b| matches!(f.code[b.range()].last(), Some((_, Inst::Call(..)))))
        );
    }
}

#[test]
fn a_literal_needs_no_release() {
    let text = "main!(h) -> h.exit!(U8.wrap([1, 2].get(0).ok_or(0)))";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(main.repr.iter().any(|r| r.is_borrowed()));
    assert!(
        !main
            .blocks
            .iter()
            .flat_map(|b| &main.code[b.range()])
            .any(|c| counts_pointer(main, &c.1))
    );
}

/// The instructions of a function in block order.
#[cfg(test)]
fn code(f: &Ssa) -> Vec<Inst> {
    let code = f.blocks.iter().flat_map(|b| &f.code[b.range()]);
    code.map(|c| c.1).collect()
}

/// Whether some function makes a record.
#[cfg(test)]
fn makes_records(text: &str) -> bool {
    let program = build("main.fn", text).unwrap();
    program.functions.values().any(|f| {
        program.function(f).unwrap();
        code(f)
            .iter()
            .any(|i| matches!(i, Inst::Record(_) | Inst::Refill(..)))
    })
}

#[test]
fn keep_the_fields_of_a_recursive_result_after_a_local_check() {
    no_record_pointer(
        "pair : Nat -> Result((Nat, Nat), [Missing])
pair(n) -> next(n)

next : Nat -> Result((Nat, Nat), [Missing])
next(0) -> Ok((1, 2))
next(n) -> (
  (a, b) = checked(pair(n - 1), n)?
  Ok((b, a + b))
)

checked : (Result((Nat, Nat), [Missing]), Nat) -> Result((Nat, Nat), [Missing])
checked(value, n) -> if n > 6 then Error(Missing) else value

main!(h) -> (
  n = pair(h.args!().size()) is (Ok((a, b)) then a + b Error(_) then 0)
  h.exit!(U8.wrap(n))
)",
    );
}

#[test]
fn join_positive_and_negative_parses_without_boxing() {
    no_record_pointer(
        r#"main!(host) -> host.run!(|{args}| (
  text = args.get(1).ok_or("42".to_utf8())
  n = Int.from_utf8(text).ok_or(17)
  "${n}"
))"#,
    );
}

#[test]
fn take_apart_nested_pairs_after_checking_success() {
    no_record_pointer(
        "main!(h) -> (
  n = h.args!().size()
  pair = if n == 1 then Error(Missing) else Ok(((n, n + 1), n + 2))
  total = pair is (
    Ok(((a, b), c)) then a + b + c
    Error(_) then 0
  )
  h.exit!(U8.wrap(total))
)",
    );
}

#[test]
fn pass_returned_fields_through_a_join() {
    no_record_pointer(
        r#"State = {a: Nat, b: Nat, c: Nat, d: Nat}
step : (State, Nat) -> (State, Nat)
step(s, 0) -> ({a: s.a + 1, *s}, s.a)
step(s, n) -> step({a: s.a + 2, *s}, n - 1)
main!(h) -> h.run!(|{args}| (
  n = args.size()
  s = {a: n, b: 2, c: 3, d: 4}
  (t, k) = if n == 1 then step(s, n) else step(s, n + 1)
  "${t.a + t.b + t.c + t.d + k}"
))"#,
    );
}

#[test]
fn return_the_fields_of_a_record() {
    let text = "Point = {x: Nat, y: Nat}
at : (List(Point), Nat) -> Point
at(xs, i) -> if i > 9 then at(xs, i - 1) else xs.get(i).ok_or({x: 0, y: 0})
main!(h) -> h.exit!(U8.wrap(at([{x: 1, y: 2}], 0).x))";
    assert!(!makes_records(text));
}

#[test]
fn return_variants_with_different_fields() {
    let text = "Place : [Found(Nat), Free(Nat, Str), Full]
place : (List(Nat), Nat, Nat) -> Place
place(xs, x, i) -> xs.get(i) is (
  Ok(y) then if x == y then Found(i) else place(xs, x, i + 1)
  Error(_) then if i > 9 then Full else Free(i, \"end\")
)
main!(h) -> h.exit!(U8.wrap(place([1, 2, h.args!().size()], 7, 0) is (
  Found(i) then i
  Free(i, name) then i + name.size()
  Full then 0
)))";
    assert!(!makes_records(text));
}

#[test]
fn pass_the_fields_of_a_record() {
    let text = "State = {items: List(Nat), sum: Nat, last: Nat, steps: Nat}
step : (State, Nat) -> State
step({items, sum, last, steps}, i) -> if i % 3 == 0 then {
  items, sum: sum + i * last % 7 + items.size(), last: i, steps: steps + 1,
} else {items, sum: sum * 3 % 1000 + i, last: last + 1, steps: steps + 2}
main!(h) -> (
  start = {items: h.args!().map(|a| a.size()), sum: 0, last: 1, steps: 0}
  end = List.range(20).fold(start, step)
  h.exit!(U8.wrap(end.sum + end.last + end.steps + end.items.size()))
)";
    assert!(!makes_records(text));
}

#[test]
fn pass_a_rebuilt_record_past_the_register_limit() {
    let text = "Pair = {x: F64, y: F64}
walk : (Nat, Nat, Nat, Nat, Pair, Pair) -> Nat
walk(0, a, b, _, p, _) -> if p.x > p.y then a else b
walk(n, a, b, c, p, step) ->
  walk(n - 1, c, a, b, {x: p.y + step.x, y: p.x + step.y}, step)
main!(h) -> (
  n = h.args!().size()
  result = walk(n, 1, 2, 3, {x: 0.0, y: 1.0}, {x: 3.0, y: 5.0})
  h.exit!(U8.wrap(result))
)";
    assert!(!makes_records(text));
}

#[test]
fn build_the_accumulator_only_on_a_successful_exit() {
    let text = "State = {sum: Nat, count: Nat}
add : (State, Str) -> State
add(s, line) -> {sum: s.sum + line.size(), count: s.count + 1}
main!(h) -> (
  result = h.stdin.fold_lines!({sum: 0, count: 0}, add)
  result is Ok(s) else return h.exit!(1)
  h.exit!(U8.wrap(s.sum + s.count))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    // The loop test and the check for an input error both precede the record.
    for block in &main.blocks {
        if matches!(block.end, End::Branch(..)) {
            assert!(
                !main.code[block.range()]
                    .iter()
                    .any(|c| matches!(c.1, Inst::Record(_)))
            );
        }
    }
}

#[test]
fn renumber_each_copy_of_a_variant_once() {
    let text = "Tree : [Empty, Node(Int, Tree, Tree)]

total : Tree -> Int
total(Empty) -> 0
total(Node(x, a, b)) -> x + total(a) + total(b)

main!(h) -> (
  n = h.args!().size().to_int()
  v = List.range(1).fold(Node(n, Empty, Empty), |x, _| Node(n, x, Empty))
  v = Node(n, v, Empty)
  v = Node(n, v, Empty)
  v = Node(n, v, Empty)
  v = Node(n, v, Empty)
  t = if True then Empty else Empty
  h.exit!(U8.wrap(total(v) + total(t)))
)";
    assert!(verify("main.fn", text));
}

#[test]
fn carry_the_fields_of_a_nested_record_around_a_loop() {
    no_record_pointer(
        "Pair = {x: Nat, y: Nat}
State = {pair: Pair, total: Nat}
step : (State, Nat) -> State
step(s, i) -> (
  pair = {x: s.pair.y, y: s.pair.x + i}
  {pair, total: s.total + pair.y}
)
main!(h) -> (
  s = List.range(h.args!().size()).fold({pair: {x: 1, y: 2}, total: 0}, step)
  h.exit!(U8.wrap(s.total + s.pair.x))
)",
    );
}

#[test]
fn pass_the_fields_already_read_before_a_conditional_update() {
    let text = "State = {items: List(Nat), count: Nat}
Boxed = {state: State, flag: Bool}
base : Boxed
base = {state: {items: [1], count: 2}, flag: False}
change : (State, Bool) -> Nat
change(s, flag) -> (
  {items, count} = s
  after = if flag then {items: items.append(count), count: count + 1} else s
  after.items.size() + after.count
)
main!(h) -> h.exit!(U8.wrap(change(base.state, h.args!().size() > 1)))";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(!code(main).iter().any(|i| matches!(i, Inst::Record(..))));
}

#[test]
fn pass_a_conditional_update_its_fields() {
    let text = "State = {items: List(Nat), count: Nat}
change : (State, Nat) -> State
change(s, n) -> (
  {items, count} = s
  sum = List.range(n).fold(0, |x, i| x + i)
  if sum > count then {items: items.append(sum), count: count + 1} else s
)
main!(h) -> (
  after = change({items: [1], count: 2}, h.args!().size())
  h.exit!(U8.wrap(after.items.size() + after.count))
)";
    assert!(!makes_records(text));
}

#[test]
fn pass_fields_read_before_an_inlined_search() {
    let text = "State = {items: List(U64), count: Nat}
Boxed = {state: State, flag: Bool}
base : Boxed
base = {state: {items: [1, 2], count: 2}, flag: False}
seek : (List(U64), U64, U64) -> Nat
seek(xs, key, i) -> (
  if xs.get(i.to_nat()).ok_or(0) == key return i.to_nat()
  seek(xs, key, (i + 1) % U64.wrap(xs.size()))
)
main!(h) -> (
  s = base.state
  {items, count} = s
  key = U64.wrap(h.args!().size() % 2 + 1)
  after = if seek(items, key, 0) == 0 then {items: items.append(key), count: count + 1} else s
  h.exit!(U8.wrap(after.items.size() + after.count))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(
        !code(main)
            .iter()
            .any(|i| matches!(i, Inst::Call(..) | Inst::Record(..)))
    );
}

#[test]
fn return_fields_read_out_of_order() {
    let text = "State = {sum: Nat, items: List(Nat), step: Nat}
walk : State -> State
walk(s) if s.step >= s.items.size() then s
walk(s) -> walk({sum: s.sum + s.items.get(s.step).ok_or(0), step: s.step + 1, *s})
main!(h) -> (
  s = walk({items: [1, 2, 3], sum: 4, step: 0})
  h.exit!(U8.wrap(s.sum + s.step + s.items.size()))
)";
    no_record_pointer(text);
}

#[test]
fn allocate_an_updated_record_only_in_the_arm_that_returns_it() {
    let text = "State = {items: List(Nat), sum: Nat, step: Nat, left: Nat, right: Nat}
walk : (State, Nat) -> State
walk(s, n) -> (
  t = {sum: s.sum + s.items.size(), step: s.step + 1, *s}
  if n > 0 then walk(t, n - 1) else t
)
main!(h) -> (
  s = walk({items: [1, 2, 3], sum: 4, step: 0, left: 6, right: 7}, h.args!().size())
  h.exit!(U8.wrap(s.sum + s.step + s.left + s.right))
)";
    no_record_pointer(text);

    // Nine fields cannot come back separately. Keep the arguments the same
    // size by writing the four new fields without reading them.
    let wide = text
        .replace("left: Nat", "a: Nat, b: Nat, c: Nat, d: Nat, left: Nat")
        .replace("left: 6", "a: 0, b: 0, c: 0, d: 0, left: 6")
        .replace("*s}", "a: 1, b: 2, c: 3, d: 4, *s}")
        .replace("s.left +", "s.a + s.b + s.c + s.d + s.left +");
    let program = build("main.fn", &wide).unwrap();
    let walk = &program.functions[&1];
    program.function(walk).unwrap();
    let records = |b: &crate::ssa::Block| {
        walk.code[b.range()]
            .iter()
            .any(|c| matches!(c.1, Inst::Record(_)))
    };
    assert!(!records(&walk.blocks[0]));
    assert_eq!(walk.blocks.iter().filter(|b| records(b)).count(), 1);
}

#[test]
fn rebuild_a_recursive_record_only_at_the_exit() {
    let text = "State = {items: List(Nat), sum: Nat, step: Nat, left: Nat, right: Nat}

walk : State -> State
walk(s) if s.step >= s.items.size() then s
walk(s) -> walk({sum: s.sum + s.items.get(s.step).ok_or(0), step: s.step + 1, *s})

main!(h) -> (
  s = walk({items: [1, 2, 3], sum: 4, step: 0, left: 6, right: 7})
  h.exit!(U8.wrap(s.sum + s.step + s.left + s.right))
)";
    let program = build("main.fn", text).unwrap();
    let walk = &program.functions[&1];
    program.function(walk).unwrap();
    assert_eq!(walk.arity(), 5);
    for b in &walk.blocks {
        let block = &walk.code[b.range()];
        if block.iter().any(|c| matches!(c.1, Inst::Call(..))) {
            assert!(!block.iter().any(|c| matches!(c.1, Inst::Record(..))));
        }
    }

    // Nothing reads the original right field, which the base case still returns.
    let partial = text.replace("*s}", "right: 0, *s}");
    let program = build("main.fn", &partial).unwrap();
    let walk = &program.functions[&1];
    program.function(walk).unwrap();
    assert_eq!(walk.arity(), 5);
}

#[test]
fn bound_second_result_after_unpacking_an_earlier_argument() {
    let text = "Pair = {left: Nat, right: Nat}
parts : Nat -> (Nat, Nat)
parts(n) -> (n, n % 5)
plus : (Nat, Nat) -> Nat
plus(a, b) -> a + b
walk : (Pair, Nat) -> Nat
walk(p, n) ->
  if n < 18446744073709551616 then plus(p.left, p.right) + n
  else walk(p, n >> 64)
main!(h) -> (
  (_, n) = parts(h.args!().size())
  h.exit!(U8.wrap(walk({left: 1, right: 2}, n)))
)";
    let small = build("main.fn", text).unwrap();
    assert_eq!(small.functions.len(), 1);
    assert!(
        !code(&small.functions[&0])
            .iter()
            .any(|op| matches!(op, Inst::Call(..) | Inst::Binary(Bin::Lt, ..)))
    );

    let large = text.replace("n % 5", "18446744073709551616");
    let program = build("main.fn", &large).unwrap();
    let walk = program.functions.values().find(|f| f.arity() == 3).unwrap();
    assert!(
        code(walk)
            .iter()
            .any(|op| matches!(op, Inst::Binary(Bin::Lt, ..)))
    );
}

#[test]
fn read_a_constant_field_only_when_all_calls_agree() {
    let text = "Scale = {factor: U64}
Settings = {scale: Scale}
factor : U64 -> U64
factor(seed) -> ((seed + 0xfffffffffffffffe) * 0x8000000000000001) >> 62
scale : U64 -> Scale
scale(seed) -> {factor: factor(seed) & 255}
settings : Settings
settings = {scale: scale(1)}
other : Settings
other = {scale: {factor: 2}}
multiply : (Scale, U64) -> U64
multiply(s, x) -> s.factor * x
apply : (Scale, U64) -> U64
apply(s, x) -> multiply(s, x)
main!(h) -> (
  x = U64.wrap(h.args!().size())
  h.exit!(U8.wrap(apply(settings.scale, x).to_nat()))
)";
    let both = text.replace(
        "settings.scale",
        "if x == 1 then settings.scale else other.scale",
    );
    for (source, multiply) in [(text, false), (both.as_str(), true)] {
        let program = build("main.fn", source).unwrap();
        let ops = code(&program.functions[&0]);
        assert_eq!(
            ops.iter()
                .any(|op| matches!(op, Inst::Binary(Bin::Mul, ..))),
            multiply
        );
    }
}

#[test]
fn split_only_a_word_with_high_bits() {
    let text = "pack : (U64, U64) -> U64
pack(x, k) -> (x & 255) + (x >> 8) * k
step : Nat -> U64
step(n) -> pack(U64.wrap(n), 3)
main!(h) -> h.exit!(U8.wrap(step((U64.wrap(h.args!().size()) % 256).to_nat()).to_nat()))";
    for (modulus, expected) in [("256", 0), ("257", 4)] {
        let program = build("main.fn", &text.replace("256", modulus)).unwrap();
        let ops = code(&program.functions[&0]);
        let split = ops.iter().filter(|op| {
            matches!(
                op,
                Inst::Binary(Bin::And | Bin::Shr | Bin::Mul | Bin::Add, ..)
            )
        });
        assert_eq!(split.count(), expected);
    }
}

#[test]
fn bound_each_field_returned_by_a_recursive_call() {
    let text = "State = {total: Nat, first: Nat, second: Nat, last: Nat}

walk : Nat -> State
walk(n) if n == 0 then {total: 1, first: n + 2, second: 3, last: n + 4}
walk(1) -> {total: 1, first: 2, second: 2305843009213693952, last: 4}
walk(n) -> walk(n - 2)

main!(host) -> (
  s = walk(host.args!().size())
  host.exit!(U8.wrap(s.total + s.first + s.second + s.last))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let fields: Vec<_> = main
        .blocks
        .iter()
        .flat_map(|b| &main.code[b.range()])
        .filter(|c| matches!(c.1, Inst::Result(_)))
        .map(|c| main.ranges[c.0.index()].small())
        .collect();
    assert_eq!(fields, [true, false, true]);
    let walk = &program.functions[&1];
    for block in &walk.blocks {
        let code = &walk.code[block.range()];
        if let End::Jump(_, args) = block.end
            && code.iter().any(|c| matches!(c.1, Inst::Call(..)))
        {
            assert!(crate::ssa::returned_call(code, walk.args(args)).is_some());
        }
    }
}

#[test]
fn bound_arguments_that_cannot_grow() {
    let text = "walk : (Nat, Nat, Nat) -> Nat
walk(0, left, right) -> left + right
walk(n, left, right) -> walk(n - 1, left, right)
main!(h) -> (
  n = h.args!().size()
  x = walk(n, 12, 0)
  y = walk(n, 19, 2305843009213693953)
  h.exit!(U8.wrap(x + y))
)";
    let program = build("main.fn", text).unwrap();
    let walk = program.functions.values().find(|f| f.arity() == 3).unwrap();
    assert!(walk.ranges[0].small());
    assert_eq!(walk.ranges[1], crate::range::Range::new(0, 19));
    assert!(!walk.ranges[2].small());

    // No program runs long enough for small steps to add up to a large number.
    for (next, small) in [
        ("left + 1", true),
        ("left + left", false),
        ("left + 300", false),
    ] {
        let growing = text.replace("n - 1, left", &format!("n - 1, {next}"));
        let program = build("main.fn", &growing).unwrap();
        let walk = program.functions.values().find(|f| f.arity() == 3).unwrap();
        assert_eq!(walk.ranges[1].small(), small);
    }

    let masked = "walk : (Nat, U64, U64) -> Nat
walk(0, i, _) -> i.to_nat()
walk(n, i, mask) -> walk(n - 1, (i + 1) & mask, mask)
main!(h) -> (
  n = h.args!().get(1).ok_or([]).size()
  h.exit!(U8.wrap(walk(n, 0, U64.wrap(n - 1))))
)";
    for (text, small) in [(masked.to_owned(), true), (masked.replace('&', "|"), false)] {
        let program = build("main.fn", &text).unwrap();
        let walk = program.functions.values().find(|f| f.arity() == 3).unwrap();
        assert_eq!(walk.ranges[1].small(), small);
        assert_eq!(walk.ranges[2], crate::range::Range::INDEX);
    }
}

#[test]
fn only_a_loop_over_the_same_length_proves_the_remainder_fits() {
    for (bound, checks) in [("xs.size()", 1), ("k", 2)] {
        let text = format!(
            "rotate : (List(Nat), Nat) -> Nat
rotate(xs, k) -> List.range({bound}).fold(0, |sum, i|
  sum + xs.get((i + k) % xs.size()).ok_or(2)
)
main!(h) -> h.exit!(U8.wrap(rotate(h.args!().map(.size()), h.args!().size())))"
        );
        let program = build("main.fn", &text).unwrap();
        let rotate = &program.functions[&1];
        program.function(rotate).unwrap();
        let branches = rotate
            .blocks
            .iter()
            .filter(|b| matches!(b.end, End::Branch(..)));
        assert_eq!(branches.count(), checks);
    }
}

#[test]
fn share_the_bounds_check_in_a_repeated_lookup() {
    let text = "at : (List(U32), Nat) -> U32
at(xs, i) -> xs.get(i).ok_or(0)
twice : (List(U32), Nat) -> U32
twice(xs, i) -> at(xs, i) + at(xs, i)
main!(h) -> h.exit!(U8.wrap(twice(List.repeat(U32.wrap(4), h.args!().size()), 1)))";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let ops = code(main);
    assert_eq!(
        ops.iter().filter(|i| matches!(i, Inst::Length(_))).count(),
        1
    );
    assert_eq!(
        ops.iter().filter(|i| matches!(i, Inst::Read(..))).count(),
        1
    );
}

#[test]
fn check_a_guarded_lookup_once() {
    let text = "Cursor = {items: List(U32), current: Nat, fallback: U32}

at : (List(U32), Nat) -> U32
at(items, i) -> items.get(i).ok_or(0)

read : Cursor -> U32
read(c) if c.current >= c.items.size() then c.fallback
read(c) -> at(c.items, c.current)

main!(h) -> (
  c = {items: [4, 5, 6], current: h.args!().size(), fallback: 7}
  h.exit!(U8.wrap(read(c)))
)";
    let deep = "c.current + 1 + 2 + 3 + 4 + 5";
    for (guard, index, checks) in [
        ("c.current", "c.current", 1),
        ("c.current", deep, 2),
        (deep, deep, 1),
    ] {
        let text = text
            .replace("c.current >=", &format!("{guard} >="))
            .replace("at(c.items, c.current)", &format!("at(c.items, {index})"));
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        program.function(main).unwrap();
        assert_eq!(
            main.blocks
                .iter()
                .filter(|b| matches!(b.end, End::Branch(..)))
                .count(),
            checks
        );
        assert_eq!(
            code(main)
                .iter()
                .filter(|i| matches!(i, Inst::Length(_)))
                .count(),
            checks
        );
    }
}

#[test]
fn choose_an_arm_after_substituting_a_constant() {
    let text = "choose : Nat -> Nat
choose(n) -> if n * 2 + 1 == 7 then 9 else 42
main!(h) -> h.exit!(U8.wrap(choose(3)))";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let ops = code(main);
    assert!(ops.iter().any(|i| matches!(i, Inst::Num(9))));
    assert!(!ops.iter().any(|i| matches!(
        i,
        Inst::Num(42) | Inst::Binary(Bin::Mul | Bin::Add | Bin::Eq, ..)
    )));
}

#[test]
fn copy_small_functions_through_each_other() {
    let text = "Point = {x: Nat, y: Nat}
swap : Point -> Point
swap({x, y}) -> {x: y, y: x}
twice : Point -> Point
twice(p) -> swap(swap(p))
main!(h) -> h.exit!(U8.wrap(twice({x: h.args!().size(), y: 2}).x))";
    let program = build("main.fn", text).unwrap();
    assert_eq!(program.functions.len(), 1);
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(!code(main).iter().any(|i| matches!(i, Inst::Call(..))));
}

#[test]
fn copy_a_small_function_even_when_it_reads_many_fields() {
    let text = "Row = {a: Nat, b: Nat, c: Nat, d: Nat}
score : Row -> Nat
score(r) -> r.a * r.b + r.b * r.c + r.c * r.d + r.d * r.a + r.a * r.c + r.b * r.d
main!(h) -> (
  n = h.args!().size()
  x = score({a: n, b: 2, c: 3, d: 4})
  y = score({a: 1, b: x, c: 3, d: n})
  h.exit!(U8.wrap(y))
)";
    let program = build("main.fn", text).unwrap();
    assert_eq!(program.functions.len(), 1);
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(
        !code(main)
            .iter()
            .any(|i| matches!(i, Inst::Call(..) | Inst::Record(..) | Inst::Field(..)))
    );
}

#[test]
fn copy_straight_line_arithmetic_when_a_call_can_repeat() {
    let mix = "mix : (Nat, Nat) -> Nat
mix(a, b) -> (a * 3 + b * 5) % 7 + (a * 11 + b * 13) % 17 + (a * 19 + b * 23) % 29";
    let one = "mix(n, 1)";
    let sum = "List.range(n).fold(0, mix)";
    for (body, count) in [
        (one.into(), 1),
        (sum.into(), 1),
        (format!("{sum} + {sum}"), 1),
        (format!("{sum} + {one}"), 1),
        (format!("{one} + mix(n, 2)"), 2),
    ] {
        let text = format!(
            "{mix}
main!(h) -> (
  n = h.args!().size()
  h.exit!(U8.wrap({body}))
)"
        );
        let program = build("main.fn", &text).unwrap();
        assert_eq!(program.functions.len(), count, "{body}");
        let calls = |f| code(f).iter().any(|i| matches!(i, Inst::Call(..)));
        assert_eq!(calls(&program.functions[&0]), count == 2, "{body}");
    }
    let text = format!(
        "{mix}
walk : (Nat, Nat) -> Nat
walk(0, x) -> x
walk(n, x) -> walk(n - 1, mix(mix(x, n), n))
main!(h) -> h.exit!(U8.wrap(walk(h.args!().size(), 0)))"
    );
    let program = build("main.fn", &text).unwrap();
    assert_eq!(program.functions.len(), 2);
    for f in program.functions.values() {
        program.function(f).unwrap();
    }
}

#[test]
fn keep_a_small_function_that_calls_itself() {
    let text = "down : Nat -> Nat
down(n) -> if n == 0 then 7 else down(n - 1)
main!(h) -> h.exit!(U8.wrap(down(h.args!().size())))";
    let program = build("main.fn", text).unwrap();
    assert_eq!(program.functions.len(), 2);
    for f in program.functions.values() {
        program.function(f).unwrap();
    }
}

const TREE: &str = "Tree : [Leaf, Node(Tree, Nat, Tree)]
insert : (Tree, Nat) -> Tree
insert(Leaf, n) -> Node(Leaf, n, Leaf)
insert(Node(a, m, b), n) -> (
  if n < m then Node(insert(a, n), m, b) else Node(a, m, insert(b, n))
)
last : Tree -> Nat
last(Leaf) -> 0
last(Node(_, n, Leaf)) -> n
last(Node(_, _, b)) -> last(b)
main!(h) -> h.exit!(U8.wrap(last(insert(insert(Leaf, h.args!().size()), 2))))";

#[test]
fn release_a_record_and_take_its_fields_at_once() {
    // Take the children in either case. Take the number too if it can be large.
    let big = TREE.replace(", 2)", ", 2305843009213693952)");
    for (text, fields) in [(TREE, 0b1010), (big.as_str(), 0b1110)] {
        let program = build("main.fn", text).unwrap();
        let insert = &program.functions[&1];
        program.function(insert).unwrap();
        let code = code(insert);
        assert!(
            code.iter()
                .any(|i| matches!(i, Inst::Renew(_, bits, ..) if *bits == fields))
        );
        assert!(
            !code
                .iter()
                .any(|i| matches!(i, Inst::Effect(Host::Hold, _)))
        );
    }
}

#[test]
fn take_the_memory_of_a_node_before_making_its_children() {
    // The calls are in the block of the record, or in a loop before it.
    let two = "Tree : [Leaf, Node(Tree, Tree)]
make : Nat -> Tree
make(0) -> Leaf
make(n) -> Node(make(n - 1), make(n - 1))
main!(h) -> h.exit!(if make(h.args!().size()) is Leaf then 0 else 1)";
    let many = "Box : {a: Nat, b: Nat, c: Nat, d: Nat}
Tree : {inner: Box, outer: Box, under: List(Tree)}
make : Nat -> Tree
make(n) -> (
  under = List.range(n).map(|_| make(n - 1))
  inner = Box({a: n, b: n + 1, c: n + 2, d: n + 3})
  Tree({inner, outer: Box({a: n + 4, b: n + 5, c: n + 6, d: n + 7}), under})
)
main!(h) -> h.exit!(U8.wrap(make(h.args!().size()).under.size()))";
    for text in [two, many] {
        let program = build("main.fn", text).unwrap();
        let early = program.functions.values().any(|f| {
            program.function(f).unwrap();
            let code = code(f);
            let space = code.iter().position(|i| matches!(i, Inst::Space(_)));
            let call = |i: &Inst| matches!(i, Inst::Call(..));
            space.is_some_and(|at| at < code.iter().position(call).unwrap())
        });
        assert!(early, "{text}");
    }
}

#[test]
fn never_make_a_rest_that_is_only_read() {
    let text = "word : (List(U8), List(U8)) -> List(U8)
word(text, expected) -> (
  text = text.drop_while(|byte| byte == 32)
  text.keep(expected.size()) == expected else return []
  text.drop(expected.size())
)
main!(h) -> (
  n = U8.wrap(h.args!().size())
  text = [32, 32, n, n, 7]
  h.exit!(U8.wrap(word(word(text, [n]), [n]).size()))
)";
    let program = build("main.fn", text).unwrap();
    let suffix = |i: &_| matches!(i, Inst::Host(Host::Suffix | Host::Sublist, _));
    for f in program.functions.values() {
        program.function(f).unwrap();
        assert!(!code(f).iter().any(suffix));
    }
}

#[test]
fn write_short_rows_into_the_result() {
    let text = "quoted : List(U8) -> List(U8)
quoted(text) -> text.flat_map(|byte| if byte == 34 then [92, byte] else [byte])
main!(h) -> h.exit!(U8.wrap(quoted(List.repeat(34, h.args!().size())).size()))";
    for (rows, joins) in [("[92, byte]", false), ("List.repeat(byte, 2)", true)] {
        let program = build("main.fn", &text.replace("[92, byte]", rows)).unwrap();
        let found = program.functions.values().any(|f| {
            program.function(f).unwrap();
            code(f)
                .iter()
                .any(|i| matches!(i, Inst::Host(Host::Concat | Host::Grow, _)))
        });
        assert_eq!(found, joins);
    }
}

#[test]
fn read_a_pattern_field_after_its_guard() {
    let text = "Tree : [Leaf, Bud, Node(Tree, Nat)]
find : (Tree, Nat) -> Nat
find(Node(a, m), n) if n < m then find(a, n)
find(_, n) -> n
main!(h) -> h.exit!(U8.wrap(find(Node(Leaf, 2), h.args!().size())))";
    let program = build("main.fn", text).unwrap();
    let find = &program.functions[&1];
    program.function(find).unwrap();
    // The recursive call gets its child from a projection in its own block.
    assert!(find.blocks.iter().any(|block| {
        let code = &find.code[block.range()];
        code.iter().any(|&(_, inst)| {
            matches!(inst, Inst::Call(_, args) if code.iter().any(|&(v, op)|
                v == find.args(args)[0] && matches!(op, Inst::Field(_, 1))))
        })
    }));
}

#[test]
fn take_a_field_only_in_the_branch_that_uses_it() {
    let text = "Tree : [Leaf, Node(Tree, Nat, Tree)]
find : (Tree, Nat) -> Tree
find(Leaf, n) -> if n > 9 then Node(Leaf, n, Leaf) else Leaf
find(Node(a, m, _), n) -> if n < m then find(a, n) else Leaf
main!(h) -> h.exit!(U8.wrap(size(find(Node(Leaf, 2, Leaf), h.args!().size()))))
size : Tree -> Nat
size(Leaf) -> 0
size(Node(a, _, b)) -> size(a) + 1 + size(b)";
    let program = build("main.fn", text).unwrap();
    let find = &program.functions[&1];
    program.function(find).unwrap();
    // `Leaf`, the arm that needs `a`, and the arm that needs no field.
    let released = code(find).into_iter().filter_map(|i| match i {
        Inst::ReleaseRest(_, bits, _) => Some(bits.count_ones()),
        i if counts_pointer(find, &i) => Some(0),
        _ => None,
    });
    assert_eq!(released.collect::<Vec<_>>(), [0, 1, 0]);
}

/// Whether this holds or drops a list or a record.
#[cfg(test)]
fn counts_pointer(f: &Ssa, inst: &Inst) -> bool {
    matches!(inst, Inst::Effect(Host::Hold | Host::Drop, x) if f.repr[x.index()].pointer())
}

/// How often the first function with this many parameters holds or drops one.
#[cfg(test)]
fn counted(text: &str, arity: usize) -> usize {
    let program = build("main.fn", text).unwrap();
    let mut functions = program.functions.values();
    let f = functions.find(|f| f.arity() == arity).unwrap();
    program.function(f).unwrap();
    code(f).iter().filter(|i| counts_pointer(f, i)).count()
}

#[test]
fn read_only_the_fields_the_caller_uses() {
    let text = "Row = {a: Nat, b: Nat, c: Nat, d: Nat}

empty : Row
empty = {a: 0, b: 0, c: 0, d: 0}

row : (List(Row), Nat) -> Row
row(rows, i) -> rows.get(i).ok_or(empty)

main!(h) -> (
  n = h.args!().size()
  rows = List.range(n).map(|i| {a: i, b: i + 1, c: i + 2, d: i + 3})
  h.exit!(U8.wrap(row(rows, n).b + row(rows, 0).d))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let fields: Vec<_> = code(main)
        .iter()
        .filter_map(|i| match i {
            Inst::Read(_, _, field) => Some(*field),
            _ => None,
        })
        .collect();
    assert_eq!(fields, [1, 3]);
}

#[test]
fn a_recursive_update_keeps_a_length_only_if_every_call_agrees() {
    for (other, update, fixed) in [
        ("[3, 4]", "xs.swap(0, n)", true),
        ("[3, 4, 5]", "xs.swap(0, n)", false),
        ("[3, 4]", "[n, *xs]", false),
        ("[3, 4]", "xs.keep_if(|x| x > n)", false),
    ] {
        let text = format!(
            "step : (List(Nat), Nat) -> List(Nat)
step(xs, 0) -> xs
step(xs, n) -> step({update}, n - 1)
main!(h) -> (
  n = h.args!().size()
  a = step([1, 2], n)
  b = step({other}, n)
  h.exit!(U8.wrap(a.size() + b.size()))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        let reads = code(main)
            .iter()
            .filter(|i| matches!(i, Inst::Length(_)))
            .count();
        assert_eq!(reads, if fixed { 0 } else { 2 }, "{text}");
    }
}

#[test]
fn a_recursive_step_keeps_a_length_through_slices_and_a_join() {
    for (end, more, known) in [
        (9, "[1, 2, 3]", true),
        (1, "[1, 2, 3]", false),
        (9, "xs.keep(3)", true),
        (9, "xs.keep(4)", false),
        (9, "List.repeat(n, 3)", true),
    ] {
        let text = format!(
            "step : (List(Nat), Nat) -> List(Nat)
step(xs, 0) -> xs
step(xs, n) -> (
  halves = xs.keep(3).map2(xs.drop(3), |x, y| x + y)
  step(halves.concat({more}), n - 1)
)
main!(h) -> (
  xs = [1, 2, 3, 4, 5, 6].slice(0, {end})
  result = step(xs, h.args!().size())
  h.exit!(U8.wrap(result.size()))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        let dynamic = code(main).iter().any(|i| matches!(i, Inst::Length(_)));
        assert_eq!(dynamic, !known, "{text}");
    }
}

#[test]
fn an_inlined_getter_checks_only_indices_that_may_miss() {
    for (last, checks) in [(2, 0), (3, 1)] {
        let text = format!(
            "at : (List(Nat), Nat) -> Nat
at(xs, i) -> xs.get(i).ok_or(0)
read : (List(Nat), Nat, Nat, Nat) -> Nat
read(xs, i, j, k) -> 2.times(0, |total| total + at(xs, i) + at(xs, j) + at(xs, k))
main!(h) -> (
  xs = [1, 2, 3]
  h.exit!(U8.wrap(read(xs, 0, 1, 2) + read(xs, {last}, 1, 0)))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let found = program
            .functions
            .values()
            .flat_map(code)
            .filter(|i| matches!(i, Inst::Binary(Bin::Ge, ..)))
            .count();
        assert_eq!(found, checks);
    }
}

fn replaces(program: &Program) -> bool {
    program
        .functions
        .values()
        .flat_map(|f| &f.code)
        .any(|(_, op)| matches!(op, Inst::Replace(..)))
}

#[test]
fn bound_items_from_every_write() {
    for (last, small) in [
        ("7", true),
        ("2305843009213693952", false),
        ("U64.wrap(18446744073709551615).to_nat()", false),
    ] {
        let text = format!(
            "items : Nat -> List(Nat)
items(n) -> (
  xs = List.range(n).append(7)
  ys = xs.set(0, {last})
  if n > 1 then ys else xs
)
main!(h) -> (
  xs = items(h.args!().size())
  h.exit!(U8.wrap(xs.get(0).ok_or(0)))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        let &(x, _) = main
            .code
            .iter()
            .find(|i| matches!(i.1, Inst::Read(..)))
            .unwrap();
        assert_eq!(main.ranges[x.index()].small(), small);
        assert_eq!(replaces(&program), !small);
    }
}

#[test]
fn values_bounded_by_their_index_need_no_release() {
    for (test, small) in [("x <= i", true), ("i >= x", true), ("x > i", false)] {
        let text = format!(
            "write : (List(Nat), Nat) -> List(Nat)
write(xs, i) -> (
  x = xs.get(i).ok_or(0) + 300
  if {test} then xs.set(i, x) else xs
)
main!(host) -> (
  n = host.args!().size()
  ys = write(List.range(n), n - 1)
  host.exit!(U8.wrap(ys.get(0).ok_or(0)))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        program.function(main).unwrap();
        assert_eq!(replaces(&program), !small);
    }
}

#[test]
fn bound_the_sums_of_a_loop_by_its_variable() {
    let text = "main!(h) -> h.exit!(U8.wrap(
  h.args!().fold(42, |seed, _| (seed * 3877 + 29573) % 139968)
))";
    for (text, small) in [(text.to_owned(), true), (text.replace("% 1", "+ 1"), false)] {
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        let sums = main
            .code
            .iter()
            .filter(|(_, inst)| matches!(inst, Inst::Binary(Bin::Mul, ..)));
        let sums: Vec<_> = sums.map(|(v, _)| main.ranges[v.index()].small()).collect();
        assert!(!sums.is_empty() && sums.iter().all(|&s| s == small));
    }
}

#[test]
fn bound_parts_of_numbers_in_a_list() {
    for (item, small) in [
        ("x % 7", true),
        ("x.min(9)", true),
        ("i / 3 * 5", true),
        ("x / 3", false),
        ("x", false),
    ] {
        let text = format!(
            "add : (List(Nat), Nat) -> Nat
add(xs, i) -> if i < xs.size() then xs.get(i).ok_or(0) + add(xs, i + 1) else 0
main!(h) -> (
  x = h.args!().get(0).try_map(Nat.from_utf8).ok_or(1)
  h.exit!(U8.wrap(add(List.range(h.args!().size()).map(|i| {item}), 0)))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let reads: Vec<_> = program
            .functions
            .values()
            .flat_map(|f| f.code.iter().map(move |&(v, inst)| (f, v, inst)))
            .filter(|(f, v, inst)| {
                matches!(inst, Inst::Read(..)) && f.repr[v.index()].unborrowed() == Repr::NAT
            })
            .map(|(f, v, _)| f.ranges[v.index()].small())
            .collect();
        assert!(
            !reads.is_empty() && reads.iter().all(|&s| s == small),
            "{item} {reads:?}"
        );
    }
}

#[test]
fn an_argument_is_a_size_if_the_program_first_makes_a_list_from_it() {
    for (code, reads) in [
        ("xs = List.range(n)", Host::ArgSize),
        ("xs = List.repeat(7, n)", Host::ArgSize),
        ("xs = List.range(n * n).map(|i| i + n)", Host::ArgSide),
        ("xs = List.range(3 * n + 1)", Host::ArgSize),
        ("xs = made(n)", Host::ArgSize),
        ("xs = made(n * n)", Host::ArgSide),
        ("xs = made(n * n * 3)", Host::ArgSide),
        ("side = n + 1\n  xs = made(side * side)", Host::ArgSide),
        (
            "ys = made(n + 1)\n  xs = made(n * n).concat(ys)",
            Host::ArgSize,
        ),
        ("xs = List.range(n / 2)", Host::ArgNat),
        ("xs = List.range(n * host.args!().size())", Host::ArgNat),
        (
            "host.println!(\"${n}\")\n  xs = List.range(n)",
            Host::ArgNat,
        ),
        ("xs = if n > 9 then [n] else List.range(n)", Host::ArgNat),
    ] {
        let text = format!(
            "made : Nat -> List(Nat)
made(n) -> List.range(n).map(|i| i * n)
total : (List(Nat), Nat) -> Nat
total(xs, i) -> if i == 0 then 0 else xs.get(i - 1).ok_or(0) + total(xs, i - 1)
main!(host) -> (
  n = host.args!().get(1).try_map(Nat.from_utf8).ok_or(5)
  {code}
  host.println!(\"${{total(xs, n)}}\")
  host.exit!(0)
)"
        );
        let program = build("main.fn", &text).unwrap();
        let is = |c: &(Val, Inst)| matches!(c.1, Inst::Host(x, _) if x == reads);
        assert!(program.functions[&0].code.iter().any(is), "{code}");
    }
}

#[test]
fn bound_numbers_with_a_sign() {
    for (value, small) in [
        ("Int.of_nat(i) - 7", true),
        ("(Int.of_nat(i) - 7) * -3", true),
        ("if i > 3 then -1 else 5", true),
        ("-2305843009213693952 - Int.of_nat(i)", false),
        ("Int.of_nat(big) - 7", false),
    ] {
        let text = format!(
            "Cell = {{value: Int, name: Nat}}
total : (List(Cell), Nat) -> Int
total(xs, 0) -> if xs.size() > 9 then 1 else 0
total(xs, n) -> xs.get(n - 1).ok_or({{value: 0, name: 0}}).value % 1000 + total(xs, n - 1)
main!(h) -> (
  big = h.args!().get(1).try_map(Nat.from_utf8).ok_or(5)
  n = h.args!().size()
  xs = List.range(n).map(|i| {{value: {value}, name: i}})
  h.exit!(U8.wrap(Nat.from_int(total(xs, n) % 256).ok_or(big)))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let reads: Vec<_> = program
            .functions
            .values()
            .flat_map(|f| f.code.iter().map(move |&(v, inst)| (f, v, inst)))
            .filter(|(f, v, inst)| {
                matches!(inst, Inst::Read(..)) && f.repr[v.index()].unborrowed() != Repr::WORD
            })
            .map(|(f, v, _)| f.ranges[v.index()].small())
            .collect();
        assert!(
            !reads.is_empty() && reads.iter().all(|&s| s == small),
            "{value} {reads:?}"
        );
    }
}

#[test]
fn bound_a_field_from_every_constructor() {
    for (key, small) in [
        ("9", true),
        ("2305843009213693952", false),
        ("U64.wrap(18446744073709551615).to_nat()", false),
    ] {
        let text = format!(
            r#"Cell(a) = {{key: a, name: Str}}
make : Nat -> List(Cell(Nat))
make(x) -> (
  a = {{key: 7, name: "a"}}
  b = {{key: {key}, name: "b"}}
  [a, if x > 2 then a else b]
)
main!(h) -> (
  xs = make(h.args!().size())
  h.exit!(U8.wrap(xs.count(|c| c.key + 2 > 3)))
)"#
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        let &(field, _) = main
            .code
            .iter()
            .find(|i| matches!(i.1, Inst::Read(_, _, 0)))
            .unwrap();
        assert_eq!(main.ranges[field.index()].small(), small);
    }
}

#[test]
fn a_replacement_can_widen_one_packed_field() {
    for (last, small) in [
        ("7", true),
        ("2305843009213693952", false),
        ("U64.wrap(18446744073709551615).to_nat()", false),
    ] {
        let text = format!(
            "Cell = {{key: Nat, value: Nat}}
items : Nat -> List(Cell)
items(n) -> (
  xs = List.repeat({{key: 1, value: 2}}, n)
  ys = xs.update(0, |x| {{value: {last}, *x}})
  if n > 1 then ys else xs
)
main!(h) -> (
  xs = items(h.args!().size())
  h.exit!(U8.wrap(xs.fold(0, |sum, cell| sum + cell.key + cell.value)))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let mut seen = [false; 2];
        for f in program.functions.values() {
            for &(v, inst) in &f.code {
                if let Inst::Read(_, _, i) = inst {
                    seen[usize::from(i)] = true;
                    assert_eq!(f.ranges[v.index()].small(), i == 0 || small);
                }
            }
        }
        assert_eq!(seen, [true; 2]);
        assert_eq!(replaces(&program), !small);
    }
}

#[test]
fn bounds_of_fields_in_a_constant_list() {
    // Too long to write out each step.
    let more = "(1, 2), ".repeat(40);
    for (last, small) in [(4, true), (1_u64 << 61, false)] {
        let text = format!(
            "offsets : List((Nat, Nat))
offsets = [{more}(3, {last})]
main!(host) -> host.exit!(U8.wrap(offsets.count(|(x, y)| x + y > 5)))"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        let &(y, _) = main
            .code
            .iter()
            .find(|i| matches!(i.1, Inst::Read(_, _, 1)))
            .unwrap();
        assert_eq!(main.ranges[y.index()].small(), small);
    }
}

#[test]
fn constants_need_no_counts() {
    let text = "names = List.range(3).map(|i| List.range(i))
last : Nat -> Nat
last(i) -> if i > 9 then last(i - 1) else names.get(i).ok_or([]).size()
main!(h) -> h.exit!(U8.wrap(last(h.args!().size())))";
    assert_eq!(counted(text, 1), 0);
}

#[test]
fn borrow_a_map_slot_even_with_a_literal_fallback() {
    let text = "main!(h) -> (
  n = h.args!().size()
  xs = List.range(10).fold(Map.empty, |m, x| m.insert(x, [x + n]))
  h.exit!(U8.wrap(xs.get(n).ok_or([]).size()))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    assert!(!main.code.windows(2).any(|pair| {
        matches!(pair, [(v, Inst::Read(..)), (_, Inst::Effect(Host::Hold, x))] if x == v)
    }));
}

#[test]
fn borrow_an_item_through_a_join() {
    let text = "Row = {cells: List(Nat), next: Nat}
blank = {cells: [], next: 0}
walk : (List(Row), Nat, List(Nat)) -> List(Nat)
walk(rows, i, out) -> (
  r = rows.get(i).ok_or(blank)
  n = if r.next > 2 then r.cells.size() else r.cells.get(0).ok_or(1)
  if n > 5 then out.append(n) else walk(rows, r.next, out.append(n))
)
main!(h) -> (
  rows = List.range(h.args!().size()).map(|i| {cells: [i], next: i + 1})
  h.exit!(U8.wrap(walk(rows, 0, []).size()))
)";
    assert_eq!(counted(text, 3), 0);
}

#[test]
fn an_update_ends_a_borrow() {
    // A list takes the whole record. The loop takes `path` but still reads `delta`.
    let text = "Closure = {path: List(Nat), delta: List(Nat), initial: Bool}
grow : (Closure, Nat) -> List(Closure)
grow(c, n) -> if n == 0 then [c] else (
  grown = c.delta.fold(c.path, |path, x| path.append(x))
  grow({path: grown, delta: [n], initial: False}, n - 1)
)
start : Closure
start = {path: [1], delta: [2], initial: True}
main!(h) -> h.exit!(U8.wrap(grow(start, h.args!().size()).map(.path.size()).sum()))";
    let program = build("main.fn", text).unwrap();
    let grow = &program.functions[&2];
    program.function(grow).unwrap();
    assert!(
        code(grow)
            .iter()
            .any(|i| matches!(i, Inst::TakeField(_, 0)))
    );
}

#[test]
fn filtered_sum_joins_doubles() {
    assert!(verify(
        "main.fn",
        r#"main!(h) -> h.run!(|{args}| (
  x = List.range(6).keep_if(|i| i < 4).map(|i| F64.round_of_nat(i)).sum()
  "${x.to_fixed(1)}"
))"#,
    ));
}

#[test]
fn undecided_types_fit_a_byte() {
    use std::fmt::Write;
    let (mut calls, mut functions) = (String::new(), String::new());
    for i in 0..300 {
        writeln!(calls, "  x{i} = f{i}([])").unwrap();
        writeln!(functions, "f{i}(xs) -> f{i}(xs)").unwrap();
    }
    let text = format!("main!(h) -> h.run!(|{{args}}| (\n{calls}  \"${{x0}}\"\n))\n{functions}");
    assert!(verify("main.fn", &text));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Each change has its own expected error."
)]
fn reject_broken_functions() {
    // The first test, after the numbers that it and the rest use.
    fn test(f: &mut Ssa) -> &mut (Val, Inst) {
        let mut code = f.code.iter_mut();
        code.find(|c| matches!(c.1, Inst::Binary(..))).unwrap()
    }
    let text = "f : (Nat, F64) -> Nat
f(n, x) -> if n == 0 then n + 1 else (if x > 0.5 then f(n - 1, x) else n)
main!(h) -> h.exit!(U8.wrap(f(h.args!().size(), 1.5)))";
    let change = |edit: &dyn Fn(&mut Ssa)| {
        let mut program = build("main.fn", text).unwrap();
        let f = program.functions.get_mut(&1).unwrap();
        edit(f);
        program.function(&program.functions[&1])
    };
    change(&|_| ()).unwrap();
    let rejects = |edit: &dyn Fn(&mut Ssa), reason: &str| {
        let error = change(edit).unwrap_err();
        assert!(error.contains(reason), "{error}");
    };
    // The first arm's result, which the other arm never computes.
    let sum = |f: &Ssa| f.code[f.blocks[1].range()].last().unwrap().0;
    rejects(
        &|f| test(f).1 = Inst::Host(Host::EqualWords, Args::default()),
        "inputs of types",
    );
    rejects(
        &|f| {
            let v = test(f).0;
            let at = f.code.iter().position(|c| c.0 == v).unwrap();
            f.code[..=at].reverse();
        },
        "before its definition",
    );
    rejects(
        &|f| {
            let v = sum(f);
            f.blocks[2].end = End::Branch(v, BlockId::new(3), BlockId::new(4));
        },
        "before its definition",
    );
    rejects(&|f| test(f).0 = f.code[0].0, "defined twice");
    rejects(
        &|f| f.blocks.last_mut().unwrap().params.start -= 1,
        "defined twice",
    );
    rejects(
        &|f| f.blocks[1].end = End::Jump(BlockId::new(f.blocks.len() - 1), Args::default()),
        "passes 0 values",
    );
    rejects(
        &|f| {
            let args = f.arguments([Val::new(1)]);
            f.blocks[1].end = End::Jump(BlockId::new(f.blocks.len() - 1), args);
        },
        &format!("of type {F64} as"),
    );
    rejects(
        &|f| test(f).1 = Inst::Binary(Bin::Eq, Val::new(1), Val::new(0)),
        "inputs of types",
    );
}

#[test]
fn check_compilable_programs() {
    let mut dirs = vec![
        std::env::var_os("CASES")
            .map_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")), PathBuf::from),
    ];
    let mut checked = 0;
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if entry.file_type().unwrap().is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "fn") {
                let text = std::fs::read_to_string(&path).unwrap();
                checked += usize::from(verify(path.to_str().unwrap(), &text));
            }
        }
    }
    eprintln!("{checked} programs");
    assert!(checked > 0);
}

#[test]
fn return_the_first_number_and_length_of_a_range() {
    let source = include_str!("../tests/programs/fusion/series.fn");
    let escaped = source.replace("${negative}", "${negative} ${series(21, n)}");
    for (text, stored) in [(source, false), (escaped.as_str(), true)] {
        assert!(verify("main.fn", text));
        let program = build("main.fn", text).unwrap();
        let has = |host| {
            program.functions.values().any(|f| {
                f.code
                    .iter()
                    .any(|(_, op)| matches!(op, Inst::Host(h, _) if *h == host))
            })
        };
        assert_eq!(has(Host::Array), stored);
        assert_eq!(has(Host::ArraySize), !stored);
    }
}

#[test]
fn store_only_the_length_or_number_of_a_name() {
    let count = r#"names.count(|s| s == "red")"#;
    let total = "names.map(.size()).sum()";
    let both = format!("{total} + {count}");
    for (read, length, slot) in [
        (total, 7, BYTES),
        (count, 256, BYTES),
        (&both, 255, crate::check::SHORTS),
        (&both, 256, TEXTS),
    ] {
        let other = "a".repeat(length);
        let text = format!(
            r#"main!(host) -> host.run!(|{{args}}| (
  names = List.range(args.size()).map(|i| if i % 2 == 0 then "red" else "{other}")
  n = {read}
  "${{n}}"
))"#
        );
        let program = build("main.fn", &text).unwrap();
        let f = &program.functions[&0];
        let arrays: Vec<_> = f
            .code
            .iter()
            .filter(|(_, op)| matches!(op, Inst::Host(Host::Array, _)))
            .map(|&(v, _)| f.ty(v))
            .collect();
        assert!(arrays.contains(&slot), "{arrays:?} {read} {length}");
    }
}

#[test]
fn calls_and_recursive_readers_agree_on_the_numbers_of_names() {
    let source = include_str!("../tests/programs/ownership/shared_names.fn");
    let escaped = source.replace("${a}", "${xs} ${a}");
    for (text, slot) in [(source, crate::check::SHORTS), (escaped.as_str(), TEXTS)] {
        assert!(verify("main.fn", text));
        let program = build("main.fn", text).unwrap();
        let main = &program.functions[&0];
        let calls = main
            .blocks
            .iter()
            .flat_map(|b| &main.code[b.range()])
            .filter(|(v, op)| matches!(op, Inst::Call(..)) && main.ty(*v) == slot);
        assert_eq!(calls.count(), 2);
        assert!(program.functions.values().any(|f| f.arity() == 3
            && f.repr[0].ty() == slot
            && f.repr[1].ty() == item(slot).unwrap()));
    }
}

#[test]
fn read_adjacent_bytes_at_once() {
    for (bytes, size) in [
        ("U64.of_le_bytes(a, b, c, d, e, f, g, h)", Some(8)),
        ("U32.of_le_bytes(b, c, d, e)", Some(4)),
        ("U32.of_le_bytes(b, c, e, d)", None),
        ("U32.of_le_bytes(a, c, d, e)", None),
        ("U32.of_be_bytes(a, b, c, d)", None),
    ] {
        let text = format!(
            "sum : (List(U8), Nat) -> Nat
sum([a, b, c, d, e, f, g, h, *rest], total) ->
  sum(rest, (total + {bytes}.to_nat()) % 1000)
sum(_, total) -> total
main!(host) -> host.run_stdin!(|{{stdin, *}}| \"${{sum(stdin, 0)}}\")"
        );
        let program = build("main.fn", &text).unwrap();
        let sizes: Vec<_> = program
            .functions
            .values()
            .flat_map(code)
            .filter_map(|inst| match inst {
                Inst::Read(_, _, size @ 1..) => Some(size),
                _ => None,
            })
            .collect();
        assert_eq!(sizes, Vec::from_iter(size), "{bytes}");
    }
}

#[test]
fn loop_over_short_new_lists_without_making_them() {
    for (body, made) in [
        ("[n, n + 3].fold(1, |t, x| t * x + 1)", false),
        ("[(n, 2), (4, n)].fold(1, |t, (x, y)| t * x + y)", false),
        ("[n * 9, n].fold([7], |xs, x| [x, *xs]).size()", false),
        (
            "(xs = [n, 3]
  xs.fold(1, |t, x| t * x + xs.get(n).ok_or(0)))",
            true,
        ),
        (
            "(xs = [n, 5, n]
  List.range(2).fold(0, |t, i| t * 9 + xs.get(i).ok_or(1)))",
            true,
        ),
    ] {
        let text = format!(
            "main!(host) -> (
  n = host.args!().size()
  host.exit!(U8.wrap({body}))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        program.function(main).unwrap();
        // The items are stored in the new list, and not only when it grows.
        let stores = |i: &Inst| matches!(i, Inst::Store(..));
        let arrays = |i: &Inst| matches!(i, Inst::Host(Host::Array, _));
        let code = code(main);
        assert_eq!(
            code.iter().filter(|i| arrays(i)).count() > 0 && code.iter().any(stores),
            made,
            "{body} {code:?}"
        );
    }
}

fn writes_over_list(text: &str) -> bool {
    let program = build("main.fn", text).unwrap();
    program.functions.values().any(|f| {
        program.function(f).unwrap();
        let over = |i: &Inst| matches!(i, Inst::Host(Host::ArrayOver, _));
        code(f).iter().any(over)
    })
}

#[test]
fn pass_the_parent_to_the_helper_after_a_recursive_call() {
    let source = include_str!("../tests/programs/ownership/shared_branches.fn");
    let program = build("main.fn", source).unwrap();
    let found = program.functions.iter().any(|(&id, f)| {
        program.function(f).unwrap();
        let ops = code(f);
        ops.iter().enumerate().any(|(i, op)| {
            if !matches!(op, Inst::Call(to, _) if to.index() == id) {
                return false;
            }
            let mut after = ops[i + 1..].iter();
            let Some(Inst::Field(parent, _)) = after.next() else {
                return false;
            };
            let next = after.find(|op| !matches!(op, Inst::Field(..)));
            matches!(next, Some(Inst::Call(to, args)) if to.index() != id && f.args(*args).last() == Some(parent))
                && ops[..i].iter().any(|op| matches!(op, Inst::Renew(x, ..) if x == parent))
        })
    });
    assert!(found);
}

#[test]
fn write_over_a_list_that_only_the_loop_needs() {
    for (body, over) in [
        ("xs.map2(ys, |x, y| x + y)", true),
        ("List.range(n).map(|i| xs.get(i).ok_or(1))", true),
        (
            "List.range(n).map(|i| fs.get(i).ok_or(1.5).to_bits())",
            true,
        ),
        (
            "List.range(n).map(|i| if i > 9 then xs.get(i).ok_or(1) else ys.get(i + 1).ok_or(2))",
            true,
        ),
        (
            "List.range(n).map(|i| xs.get(i).ok_or(1) + xs.get(i + 1).ok_or(1))",
            false,
        ),
        ("List.range(n).map(|i| xs.get(n - i).ok_or(1))", false),
        // Something still needs the old list.
        (
            "(zs = List.range(n).map(|i| xs.get(i).ok_or(1))
  if zs.get(3).ok_or(0) > 5 then xs else zs)",
            false,
        ),
        (
            "List.range(n).flat_map(|k| List.range(n).map(|i| xs.get(i).ok_or(1) + U64.wrap(k)))",
            false,
        ),
    ] {
        let text = format!(
            "main!(host) -> (
  n = host.args!().size() + 9
  xs = List.range(n).map(|i| U64.wrap(i * i))
  ys = List.repeat(U64.wrap(n), n).append(3)
  fs = List.repeat(1.25, n).append(2.5)
  out = {body}
  host.exit!(U8.wrap(out.fold(ys.get(4).ok_or(1), |h, x| h * 31 + x + out.get(2).ok_or(0))))
)"
        );
        assert_eq!(writes_over_list(&text), over, "{body}");
    }
}

fn stores_items(text: &str) -> bool {
    let program = build("main.fn", text).unwrap();
    for f in program.functions.values() {
        program.function(f).unwrap();
    }
    program
        .functions
        .values()
        .any(|f| code(f).iter().any(|op| matches!(op, Inst::Store(..))))
}

#[test]
fn fold_all_readers_that_always_run() {
    let two = include_str!("../tests/programs/fusion/several_folds.fn");
    assert!(!stores_items(two));
    for call in ["sum = total(ps)", "code = hash(ps)"] {
        let text = two.replace(call, &format!("len = ps.size()\n  {call}"));
        assert!(!stores_items(&text.replace("${sum}", "${len} ${sum}")));
    }
    assert!(!stores_items(&two.replace(" ${ps.size()}", "")));
    assert!(stores_items(&two.replace(
        "code = hash(ps)",
        "code = if sum > 7 then hash(ps) else 1"
    )));
}

#[test]
fn fold_a_list_as_the_recursive_calls_append_to_it() {
    let points = include_str!("../tests/programs/records/selected_fields.fn");
    assert!(!stores_items(points));
    assert!(!stores_items(include_str!(
        "../tests/programs/fusion/skip.fn"
    )));
    assert!(!stores_items(include_str!(
        "../tests/programs/fusion/append_by_size.fn"
    )));
    assert!(!stores_items(&points.replace(
        "ps.append(p)",
        "if n % 2 == 0 then ps.append(p) else ps",
    )));
    assert!(!stores_items(
        &points
            .replace("sum + p.y", "sum * 3 + p.z")
            .replace(" ${ps.size()}", "")
    ));
    assert!(stores_items(
        &points.replace("total(ps)", "total(ps) + total(ps.reverse())")
    ));
    assert!(stores_items(
        &points.replace("total(ps)", "if n > 7 then total(ps) else 0")
    ));
    assert!(stores_items(
        &points.replace("points(n, [])", "points(n, [{x: 2, y: 3, z: 4}])")
    ));
}

#[test]
fn keep_only_the_columns_read_across_calls() {
    let points = include_str!("../tests/programs/records/selected_fields.fn");
    for (sum, stride) in [("p.y", 4), ("p.x + p.z", 8), ("p.x + p.y + p.z", 12)] {
        // Reversing the points keeps the list between the two calls.
        let text = points
            .replace("p.y", sum)
            .replace("total(ps)", "total(ps.reverse())");
        let program = build("main.fn", &text).unwrap();
        let mut functions = 0;
        for f in program.functions.values() {
            let mut lists = f.repr.iter().filter(|r| r.packed()).peekable();
            functions += usize::from(lists.peek().is_some());
            assert!(lists.all(|r| r.stride() == stride), "{sum}");
        }
        assert!(functions > 1);
    }
}

#[test]
fn leave_out_a_tag_that_all_items_share() {
    let build = |more: &str| {
        let text = format!(
            "main!(host) -> (
  n = host.args!().size()
  ages = List.range(n).fold(Map.empty, |map, i| map.insert(i, U64.wrap(i)))
  older = ages.map_values(|age| age + 1).update(3, |age| age * 2){more}
  host.println!(\"${{older.to_list()}} ${{older.get(3).ok_or(0)}}\")
  host.exit!(0)
)"
        );
        build("main.fn", &text).unwrap()
    };
    let widest = |program: &Program| {
        let all = program.functions.values().flat_map(|f| &f.repr);
        let lists = all.filter(|r| r.packed());
        lists.map(|r| r.stride()).max()
    };
    assert_eq!(widest(&build("")), Some(16));
    assert_eq!(widest(&build(".remove(2)")), Some(24));
}

#[test]
fn fold_into_the_fields_of_a_recursive_reader() {
    let text = include_str!("../tests/programs/fusion/recursive_state.fn");
    let direct = text.replace("with_record(ps)", "scan(ps, {total: 3, last: 1})");
    for source in [text, &direct] {
        let program = build("main.fn", source).unwrap();
        for f in program.functions.values() {
            program.function(f).unwrap();
            assert!(!code(f).iter().any(|op| matches!(
                op,
                Inst::Store(..) | Inst::Record(_) | Inst::Host(Host::Append, _)
            )));
        }
    }
}

#[test]
fn size_fields_for_every_write_before_inlining() {
    let pixels = include_str!("../tests/programs/records/compact_fields.fn");
    for (width, stride) in [("U8", 3), ("U16", 6), ("U32", 12), ("U64", 24)] {
        let text = pixels.replace("U8", width);
        let program = build("main.fn", &text).unwrap();
        let lists = program
            .functions
            .values()
            .flat_map(|f| &f.repr)
            .filter(|r| r.packed())
            .collect::<Vec<_>>();
        assert!(!lists.is_empty());
        assert!(lists.iter().all(|r| r.stride() == stride), "{width}");
    }
}

#[test]
fn store_fixed_rows_directly() {
    for (width, shift, whole, flat) in [
        ("8", "8 * i", true, true),
        ("8", "7 * i", false, true),
        ("7", "8 * i", false, true),
        ("n", "8 * i", false, false),
    ] {
        let text = format!(
            "words : List(U64)
words = [257, 1024]
main!(host) -> (
  n = host.args!().size()
  bytes = words.flat_map(|r| List.range({width}).map(|i| U8.wrap(r >> ({shift}))))
  host.exit!(bytes.get(0).ok_or(0))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        program.function(main).unwrap();
        let instructions = code(main);
        assert_eq!(
            instructions
                .iter()
                .any(|op| matches!(op, Inst::StoreBytes(..))),
            whole
        );
        assert_eq!(
            instructions
                .iter()
                .any(|op| matches!(op, Inst::Host(Host::Grow, _))),
            !flat
        );
    }
}

#[test]
fn inline_a_call_over_a_constant_table() {
    for (last, repeats) in [("4", 2), ("2305843009213693952", 1)] {
        let text = format!(
            "offsets : List((Nat, Nat))
offsets = [(1, 2), (3, {last})]
test : (Nat, Nat, Nat) -> Bool
test(x, y, n) -> x + y > n
main!(host) -> (
  n = host.args!().size()
  host.exit!(U8.wrap(offsets.count(|(x, y)| test(x, y, n))))
)"
        );
        let program = build("main.fn", &text).unwrap();
        let main = &program.functions[&0];
        let instructions = code(main);
        assert_eq!(
            instructions
                .iter()
                .filter(|i| matches!(i, Inst::Binary(Bin::Gt, ..)))
                .count(),
            repeats
        );
        assert_eq!(
            instructions.iter().any(|i| matches!(i, Inst::Read(..))),
            repeats == 1
        );
    }
}

#[test]
fn bound_what_loops_replace() {
    for (step, small) in [
        ("if xs.get(i) == Ok(3) then i else found", true),
        (
            "if xs.get(i) == Ok(3) then (if i > 5 then i else 7) else found",
            true,
        ),
        ("if xs.get(i) == Ok(3) then found + 1 else found", true),
        ("if xs.get(i) == Ok(3) then found + 300 else found", false),
        ("if xs.get(i) == Ok(3) then found + found else found", false),
        ("List.range(i).fold(found, |sum, j| sum + j * found)", false),
    ] {
        let text = format!(
            "last : List(Nat) -> Nat
last(xs) -> List.range(xs.size()).fold(1, |found, i| {step})
main!(host) -> host.exit!(U8.wrap(last(host.args!().map(.size()))))"
        );
        let program = build("main.fn", &text).unwrap();
        let header = |f: &Ssa| {
            let back = f.blocks.iter().enumerate().rev();
            back.filter_map(|(i, b)| match b.end {
                End::Jump(to, _) if to.index() <= i => f.blocks[to.index()].params().nth(1),
                _ => None,
            })
            .find(|v| f.repr[v.index()].number())
            .map(|v| f.ranges[v.index()].small())
        };
        let found: Vec<_> = program.functions.values().filter_map(header).collect();
        assert_eq!(found, [small], "{step}");
    }
}

#[test]
fn bound_positions_in_an_image() {
    for (at, small) in [
        ("(i / n + 4) / 8 * (n / 8 + 2) * 17 + i % n", true),
        ("i / n * n + i % n", true),
        ("(i + 1) / 2 * (n + 1) * 17", false),
        ("i * n * n", false),
    ] {
        let text = format!(
            "image : Nat -> List(Nat)
image(n) -> List.range(n * n).map(|i| i % 7)
main!(host) -> (
  n = host.args!().get(1).try_map(Nat.from_utf8).ok_or(5)
  pixels = image(n)
  total = List.range(pixels.size()).fold(0, |sum, i| sum ^ ({at}))
  host.println!(\"${{total}}\")
  host.exit!(0)
)"
        );
        let program = build("main.fn", &text).unwrap();
        let large = program.functions.values().any(|f| {
            f.code.iter().any(|&(v, inst)| {
                matches!(inst, Inst::Binary(Bin::Mul, ..))
                    && f.repr[v.index()] == Repr::NAT
                    && !f.ranges[v.index()].small()
            })
        });
        assert_eq!(!large, small, "{at}");
    }
}

#[test]
fn write_out_loops_that_stop() {
    for (search, steps) in [
        ("List.range(9).all(|i| xs.get(k + i * 9) != Ok(3))", 9),
        ("[4, 2, 8].any(|i| xs.get(k + i) == Ok(3))", 3),
        ("List.range(99).all(|i| xs.get(k + i * 9) != Ok(3))", 1),
    ] {
        let text = format!(
            "test : (List(U8), Nat) -> Bool
test(xs, k) -> {search}
main!(host) -> (
  xs = host.args!().map(|x| U8.wrap(x.size()))
  host.exit!(U8.wrap(List.range(40).count(|k| test(xs, k))))
)"
        );
        assert!(verify("main.fn", &text));
        let reads = build("main.fn", &text)
            .unwrap()
            .functions
            .values()
            .map(|f| {
                let reads = f.code.iter().filter(|c| matches!(c.1, Inst::Read(..)));
                reads.filter(|c| f.repr[c.0.index()] == Repr::U8).count()
            })
            .max();
        assert_eq!(reads, Some(steps), "{search}");
    }
}

#[test]
fn compute_repeated_values_once_in_busy_functions() {
    let text = "levels = 16
depth = 256 / levels + 1
f : (Nat, Nat) -> Nat
f(a, b) ->
  if a * b > depth then (if a * b == 99 then b else f(a * b % 7, a / 2)) else f(a / 3, b) + 1
main!(host) -> host.exit!(U8.wrap(f(host.args!().size(), 5)))";
    assert!(verify("main.fn", text));
    let program = build("main.fn", text).unwrap();
    let count = |test: fn(Inst) -> bool| {
        let code = program.functions.values().flat_map(|f| &f.code);
        code.filter(|c| test(c.1)).count()
    };
    assert_eq!(count(|i| matches!(i, Inst::Binary(Bin::Mul, ..))), 1);
    assert_eq!(count(|i| matches!(i, Inst::Global(1..))), 0);
}

#[test]
fn copy_the_helpers_of_what_loops_call() {
    for (last, calls) in [("0", false), ("outer(xs, n, 1)", true)] {
        let text = format!(
            "at : (List(U8), Nat) -> Nat
at(xs, i) -> if i < 3 then 7 else xs.get(i).ok_or(0).to_nat()
inner : (List(U8), Nat, Nat) -> Nat
inner(xs, n, i) -> (at(xs, i * n) + at(xs, i * n + 1)) / (if i > n then 2 else i + 1)
outer : (List(U8), Nat, Nat) -> Nat
outer(xs, n, i) -> if i % 3 == 0 then inner(xs, n, i) + inner(xs, n, i + 1) else n
main!(host) -> (
  n = host.args!().size()
  xs = List.range(99).map(|i| U8.wrap(i * n))
  sum = List.range(50).map(|i| outer(xs, n, i)).sum()
  host.exit!(U8.wrap(sum + {last}))
)"
        );
        assert!(verify("main.fn", &text));
        let program = build("main.fn", &text).unwrap();
        let mut code = program.functions.values().flat_map(|f| &f.code);
        assert_eq!(code.any(|c| matches!(c.1, Inst::Call(..))), calls, "{last}");
    }
}

#[test]
fn decide_checks_in_unrolled_steps() {
    let text = "order = [2, 0, 3, 1]
word : (List(U32), Nat) -> U32
word(words, i) -> words.get(i).ok_or(0)
main!(host) -> (
  n = host.args!().size()
  start = List.range(4).map(|i| U32.wrap(i * n))
  mixed = 7.times(start, |words| order.map(|i| word(words, i) + 1))
  host.exit!(U8.wrap(mixed.map(.to_nat()).sum()))
)";
    assert!(verify("main.fn", text));
    for f in build("main.fn", text).unwrap().functions.values() {
        let number = |v: Val| {
            f.code
                .iter()
                .any(|c| c.0 == v && matches!(c.1, Inst::Num(_)))
        };
        for &(_, inst) in &f.code {
            let Inst::Binary(op, a, b) = inst else {
                continue;
            };
            assert!(!(op.compares() && number(a) && number(b)), "{inst:?}");
        }
    }
}

#[test]
fn do_sixteen_bytes_at_once() {
    let vectors = |byte: &str| {
        let text = format!(
            "at : (List(U8), Nat) -> Nat
at(xs, k) -> xs.get(k).ok_or(0).to_nat()
main!(host) -> (
  xs = host.args!().flat_map(|arg| arg)
  n = xs.size()
  ys = List.range(n).map(|k| {byte})
  host.exit!(ys.get(n / 2).ok_or(0))
)"
        );
        assert!(verify("main.fn", &text), "{byte}");
        let program = build("main.fn", &text).unwrap();
        program.functions.values().any(|f| f.vectors)
    };
    for byte in [
        "U8.wrap((at(xs, k) * 3 + at(xs, k + 1) + 2) / 4)",
        "U8.wrap((at(xs, k) * 5).min(255) - 7)",
        "xs.get(k).ok_or(0) ^ 32",
        "if k > 0 & k + 1 < n then U8.wrap(at(xs, k - 1).max(at(xs, k + 1))) else 0",
    ] {
        assert!(vectors(byte), "{byte}");
    }
    for byte in [
        // The product can need 17 bits.
        "U8.wrap(at(xs, k) * 300 / 256)",
        "U8.wrap(at(xs, k) / 3)",
        "if at(xs, k) > 9 then 1 else 0",
    ] {
        assert!(!vectors(byte), "{byte}");
    }
}

#[test]
fn do_four_steps_at_once() {
    let vectors = |step: &str| {
        let text = format!(
            "at : (List(F64), Nat) -> F64
at(xs, k) -> xs.get(k).ok_or(0.0)
main!(host) -> (
  n = host.args!().size()
  xs = List.range(n).map(|k| F64.round_of_nat(k * k))
  ys = {step}
  host.exit!(U8.wrap(ys.map(|y| y.to_bits().to_nat()).sum()))
)"
        );
        assert!(verify("main.fn", &text), "{step}");
        let program = build("main.fn", &text).unwrap();
        program.functions.values().any(|f| f.vectors)
    };
    for step in [
        "[List.range(n).fold(0.5, |sum, k| sum + at(xs, k) * at(xs, k + n))]",
        "xs.map(|x| x * 0.5)",
        "xs.map2(xs.drop(1), |x, y| x - y)",
        "List.range(n).map(|k| if k >= 1 & k + 1 < n then at(xs, k - 1) + at(xs, k + 1) else 1.0)",
        "List.range(n).map(|k| at(xs, k.min(n - 1)) - at(xs, (k + 2).min(n - 1).max(3)))",
        "[xs.fold((0.0, 1.0), |(sum, place), x| (sum + x / place, place + 1.0))].map(|(sum, _)| sum)",
    ] {
        assert!(vectors(step), "{step}");
    }
    for step in [
        // Each step needs the sum so far.
        "[List.range(n).fold(0.5, |sum, k| sum * 0.5 + at(xs, k))]",
        // A step reads what the one before it wrote.
        "List.range(n).fold(xs, |list, k| list.set(k + 1, at(list, k) * 0.5))",
        // The item decides the path.
        "xs.map(|x| if x > 2.0 then x * 0.5 else x)",
    ] {
        assert!(!vectors(step), "{step}");
    }
}

#[test]
fn read_a_wrapped_index_once_inside_the_loop_that_proves_it_fits() {
    let text = "rows : (List(List(Nat)), Nat) -> Nat
rows(xs, k) -> List.range(xs.size()).fold(0, |total, i|
  total + List.range(k).fold(0, |sum, j|
    sum + xs.get((i + k) % xs.size()).ok_or([]).size() + j
  )
)
main!(h) -> h.exit!(U8.wrap(rows(List.repeat(List.range(3), h.args!().size()), 3)))";
    let program = build("main.fn", text).unwrap();
    let rows = &program.functions[&1];
    program.function(rows).unwrap();
    let mut guards = 0;
    let mut reads = vec![];
    let mut lengths = vec![];
    for block in &rows.blocks {
        for (_, inst) in &rows.code[block.range()] {
            if matches!(inst, Inst::Read(..)) {
                reads.push(guards);
            } else if matches!(inst, Inst::Length(_)) {
                lengths.push(guards);
            }
        }
        guards += usize::from(matches!(block.end, End::Branch(..)));
    }
    assert_eq!(reads, [1]);
    assert_eq!(lengths, [0, 1]);
    assert_eq!(guards, 2);
}

#[test]
fn consecutive_list_updates_share_the_first_private_copy() {
    let text = "word : List(U32) -> U32
word(xs) -> xs.get(0).ok_or(0)
update : (List(U32), U32) -> List(U32)
update(xs, x) -> (
  y = word(xs) * x + 1
  xs.set(0, y).set(1, y * 3 + x)
)
main!(host) -> (
  n = U32.wrap(host.args!().size())
  xs = update([1, 2, 3, 4], n)
  ys = update(xs, n + 1)
  host.exit!(U8.wrap(ys.get(1).ok_or(0)))
)";
    let program = build("main.fn", text).unwrap();
    let main = &program.functions[&0];
    program.function(main).unwrap();
    let operations = code(main);
    assert!(!operations.iter().any(|i| matches!(i, Inst::Call(..))));
    assert!(operations.iter().any(|i| matches!(i, Inst::Move(_))));
}

#[test]
fn bound_an_increment_after_a_strict_test() {
    let text = "walk : (Nat, Nat) -> Nat
walk(i, n) if i < 80 & n > 0 then walk(i + 1, n - 1)
walk(i, _) -> i

main!(host) -> host.exit!(U8.wrap(walk(0, host.args!().size())))";
    for (guard, small) in [("i < 80", true), ("80 > i", true), ("i > 80", false)] {
        let program = build("main.fn", &text.replace("i < 80", guard)).unwrap();
        let walk = &program.functions[&1];
        assert_eq!(walk.ranges[0].bits() <= 7, small);
    }
}

#[test]
fn a_test_bounds_a_number_only_in_its_arm() {
    let program = build(
        "main.fn",
        "after : (List(Nat), Nat) -> Nat
after(xs, i) -> (
  left = 2 * i + 1
  near = if left < xs.size() then (left + i) * 10 else 7
  if near > 50 then after(xs.append(near), i + near) else near + i * 3
)
main!(h) -> h.exit!(U8.wrap(after([1, 2, 3], h.args!().size())))",
    )
    .unwrap();
    let f = program
        .functions
        .values()
        .find(|f| !f.tested.is_empty())
        .unwrap();
    let i = f.blocks[0].params().last().unwrap();
    let tested = f.tested.iter().find(|t| t.v == i).unwrap();
    let blocks = wide(tested.blocks.start)..wide(tested.blocks.end);
    assert!(!f.ranges[i.index()].small());
    assert!(blocks.start > 0 && blocks.end < f.blocks.len());
    for (b, block) in f.blocks.iter().enumerate() {
        assert_eq!(f.small_in(b, i), blocks.contains(&b));
        for (v, inst) in &f.code[block.range()] {
            let counts = |x| f.small_in(b, x);
            assert!(!matches!(inst, Inst::Effect(Host::Hold | Host::Drop, x) if counts(*x)));
            if let Inst::Binary(Bin::Mul, ..) = inst
                && blocks.contains(&b)
            {
                assert!(f.ranges[v.index()].small());
            }
        }
    }
}

#[test]
fn carry_earlier_terms_only_when_every_call_looks_back() {
    for (lag, recursive) in [(3, false), (4, true)] {
        // At n = 3 the fourth preceding index would wrap around.
        let text = format!(
            "series : U64 -> U64
series(n) if n < 3 then n * 2
series(n) -> series(n - 1) ^ series(n - {lag})
main!(host) -> host.run!(|{{args}}| \"${{series(U64.wrap(args.size()))}}\")"
        );
        let program = build("main.fn", &text).unwrap();
        let calls_itself = program.functions.iter().any(|(&id, f)| {
            program.function(f).unwrap();
            code(f)
                .iter()
                .any(|op| matches!(op, Inst::Call(to, _) if to.index() == id))
        });
        assert_eq!(calls_itself, recursive, "{text}");
    }
}

#[test]
fn a_bound_passed_to_a_recursive_function() {
    let text = "down : Nat -> Nat
down(0) -> 1
down(n) -> 2 + down(n - 1)
main!(h) -> (
  n = h.args!().size() + 1
  h.exit!(U8.wrap(if n >= 12 then 0 else down(n)))
)";
    for (guard, most) in [("n >= 12", 11), ("12 < n", 12)] {
        let program = build("main.fn", &text.replace("n >= 12", guard)).unwrap();
        let down = &program.functions[&1];
        assert_eq!(down.ranges[0].max, most, "{guard}");
    }
}
