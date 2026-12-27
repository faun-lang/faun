//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Length::Local, Value};
use crate::check::Ty;
use crate::check::{BOOL, DOUBLES, EMPTY, F64, FLAGS, INT, LONGS, PAIR, RANGE, U64, WORDS};
use crate::native::{ARG_NAT, REPEAT};
use crate::standard::ty;
use crate::{
    Bin, Inst,
    facts::{Length, Op, Op::*},
};
use faun_syntax::lex::Kind::{Bar, Comma, Dot, Ident, RParen, TypeIdent};

pub(super) const REPEAT_WORD: usize = ARG_NAT + 12;
const CHECKPOINT: usize = ARG_NAT + 13;
pub(super) const RESTORE: usize = ARG_NAT + 14;
const FLATTEN: usize = ARG_NAT + 15;
pub(super) const ARRAY: usize = ARG_NAT + 17;

pub(super) fn item(t: Ty) -> Option<Ty> {
    match t {
        RANGE | WORDS | INT => Some(INT),
        DOUBLES => Some(F64),
        LONGS => Some(U64),
        _ => None,
    }
}
pub(super) fn list_of(t: Ty) -> Option<Ty> {
    match t {
        INT => Some(WORDS),
        F64 => Some(DOUBLES),
        U64 => Some(LONGS),
        _ => None,
    }
}

impl Front<'_, '_> {
    pub(super) fn list(&mut self, op: Op, next: u16) -> Option<Value> {
        if op == Range {
            let n = self.typed(INT, next)?;
            self.end_args()?;
            return Some((n, RANGE));
        }
        (op == Repeat).then_some(())?;
        let (v, t) = self.expr(next)?;
        self.take(Comma)?;
        let n = self.typed(INT, next)?;
        self.end_args()?;
        let ty = self.types.root(t);
        let (fun, out) = if ty == BOOL {
            (REPEAT, FLAGS)
        } else {
            (REPEAT_WORD, list_of(ty)?)
        };
        let list = self.ssa.call(fun, &[v, n], out);
        if out != FLAGS {
            self.bounds.insert(list, Local(n));
        }
        Some((list, out))
    }

    pub(super) fn list_method(&mut self, v: Value, next: u16) -> Option<Value> {
        self.take(Dot)?;
        let name = self
            .take(Ident)
            .or_else(|| self.take(faun_syntax::lex::Kind::EffectIdent))?;
        self.take(faun_syntax::lex::Kind::CallParen)?;
        let entry = crate::standard::lookup(ty::LIST, name)?;
        if let Some(op) = entry.optimized(self.recognize)
            && (self.types.root(v.1) != EMPTY || matches!(op, Map | KeepIf | Sum))
        {
            return self.sequence_call(v, op, next);
        }
        let def = self.library_def(entry)?;
        self.call(def, Some(v), next)
    }

    pub(super) fn sequence_call(&mut self, (v, t): Value, mut op: Op, next: u16) -> Option<Value> {
        let t = self.types.root(t);
        let ty = if t == EMPTY { INT } else { item(t)? };
        if matches!(op, Swap | Append) && matches!(t, WORDS..=LONGS) {
            let update = if op == Swap {
                let i = self.typed(INT, next)?;
                self.take(Comma)?;
                let j = self.typed(INT, next)?;
                let list = self.copy_list(v);
                self.ssa.call(ARG_NAT + 21, &[list, i, j], t)
            } else {
                let (x, u) = self.expr(next)?;
                (self.types.common(ty, u)? == ty).then_some(())?;
                let list = self.copy_list(v);
                self.ssa.call(ARG_NAT + 22, &[list, x], t)
            };
            self.end_args()?;
            return Some((update, t));
        }
        let mut bound = if t == EMPTY {
            self.ssa.int(0)
        } else if matches!(t, RANGE | INT) {
            v
        } else {
            self.bound(v)
        };

        let indexed = op == WithIndex;
        if indexed {
            self.take(RParen)?;
            op = self.method(ty::LIST)?;
        }
        let times = op == Times;
        if times != (t == INT) || (indexed && !matches!(op, Map | Fold | FlatMap | KeepIf)) {
            return None;
        }
        if matches!(op, Size | IsEmpty) {
            self.end_args()?;
            if op == Size {
                return Some((bound, INT));
            }
            let zero = self.ssa.int(0);
            return Some((self.ssa.binary(Bin::Eq, bound, zero, BOOL), BOOL));
        }
        if matches!(op, Get | First | Last) {
            let at = match op {
                First => self.ssa.int(0),
                Last => {
                    let one = self.ssa.int(1);
                    self.ssa.binary(Bin::Sub, bound, one, INT)
                }
                _ => self.typed(INT, next)?,
            };
            self.end_args()?;
            self.expect_method(ty::RESULT, OkOr)?;
            let (fallback, u) = self.expr(next)?;
            if self.types.common(ty, u)? != ty {
                return None;
            }
            self.end_args()?;
            let test = self.ssa.binary(Bin::Ult, at, bound, BOOL);
            let val = self.ssa.branch(test, ty, |s, yes| {
                if !yes {
                    fallback
                } else if t == RANGE {
                    at
                } else {
                    s.read(v, at, ty)
                }
            });
            return Some((val, ty));
        }
        let zero = self.ssa.int(0);
        let mut other = None;
        let init = match op {
            Fold | Times | RunningFold | MapWithState => {
                let x = self.expr(next)?;
                self.take(Comma)?;
                x
            }
            Map2 => {
                let (p, u) = self.expr(next)?;
                self.take(Comma)?;
                let u = self.types.root(u);
                if !matches!(u, WORDS..=LONGS) {
                    return None;
                }
                other = Some((p, item(u)?));
                let n = self.bound(p);
                let test = self.ssa.binary(Bin::Lt, n, bound, BOOL);
                bound = self
                    .ssa
                    .branch(test, INT, |_, yes| if yes { n } else { bound });
                (zero, INT)
            }
            Count | TryEach | Map | FlatMap | KeepIf => (zero, INT),
            Sum => (zero, ty),
            All | Any => (self.ssa.bind(Inst::Num(i64::from(op == All)), BOOL), BOOL),
            _ => return None,
        };
        let output = op.length().map(|length| {
            let dst = self.ssa.call(ARRAY, &[zero, bound], WORDS);
            if op != Map && matches!(length, Length::Input | Length::Minimum) {
                self.bounds.insert(dst, Local(bound));
            }
            dst
        });
        if matches!(op, RunningFold | MapWithState) && init.1 == PAIR {
            return None;
        }
        let (a, b) = self.split(init).map_or((init, None), |(a, b)| (a, Some(b)));
        let array = |t| matches!(t, WORDS..=LONGS | EMPTY);
        let record = self.types.root(a.1) == crate::check::RECORD;
        let dest = if record {
            Some(self.record_space()?)
        } else {
            None
        };
        let checkpoint = (record
            || op == TryEach
            || array(self.types.root(a.1))
            || b.is_some_and(|b| array(self.types.root(b.1))))
        .then(|| self.ssa.call(CHECKPOINT, &[], U64));
        let (header, i) = self.ssa.loop_start(bound, zero, a, b);
        let acc = if let Some(b) = b {
            self.pair((i + 1, a.1), (i + 2, b.1))?
        } else {
            (i + 1, a.1)
        };
        let mut x = if matches!(t, RANGE | INT | EMPTY) {
            (i, INT)
        } else {
            (self.ssa.read(v, i, ty), ty)
        };
        if indexed {
            x = self.pair((i, INT), x)?;
        }
        if matches!(op, Map | KeepIf | Sum) {
            let mut filters = Vec::new();
            while op != Sum {
                let y = self.apply(&[x], next)?;
                self.end_args()?;
                if op == Map {
                    x = y;
                } else {
                    self.types.unify(y.1, BOOL)?;
                    filters.push((y.0, self.ssa.start(None)));
                }
                if !matches!(self.peek_method(ty::LIST), Some(Map | KeepIf | Sum)) {
                    break;
                }
                op = self.method(ty::LIST)?;
            }
            let ty = self.types.root(x.1);
            let list = list_of(ty)?;
            let filtered = !filters.is_empty();
            let mut step = if op == Sum {
                self.end_args()?;
                if let Some(dst) = output {
                    // Drop the tentative array allocation just before the loop.
                    let before = &mut self.ssa.blocks[header - 1];
                    before.code.end -= 1;
                    debug_assert_eq!(self.ssa.code[crate::wide(before.code.end)].0, dst);
                }
                let add = if ty == F64 { Bin::FAdd } else { Bin::Add };
                self.ssa.binary(add, acc.0, x.0, ty)
            } else if filtered {
                self.ssa.store(output?, acc.0, x.0);
                let one = self.ssa.int(1);
                self.ssa.binary(Bin::Add, acc.0, one, INT)
            } else {
                self.bounds.insert(output?, Local(bound));
                self.ssa.store(output?, i, x.0);
                acc.0
            };
            for (test, yes) in filters.into_iter().rev() {
                let no = self.ssa.start(None);
                step = self
                    .ssa
                    .join(test, yes, step, no, acc.0, self.ssa.types[acc.0]);
            }
            self.ssa.loop_end(header, i, step, None);
            if op == Sum {
                self.ssa.types[acc.0] = ty;
                return Some((acc.0, ty));
            }
            self.ssa.types[output?] = list;
            if filtered {
                let length = self.ssa.int(-1);
                self.ssa.store(output?, length, acc.0);
            }
            return Some((output?, list));
        }
        if matches!(op, Count | Any | All) {
            let (test, ty) = self.apply(&[x], next)?;
            self.types.unify(ty, BOOL)?;
            self.end_args()?;
            if op == Count {
                let n = self.ssa.binary(Bin::Add, acc.0, test, INT);
                self.ssa.loop_end(header, i, n, None);
            } else {
                let stop = op == Any;
                let j = self.ssa.branch(test, INT, |s, yes| {
                    if yes == stop {
                        bound
                    } else {
                        let one = s.int(1);
                        s.binary(Bin::Add, i, one, INT)
                    }
                });
                self.ssa.loop_jump(header, j, test, None);
            }
            return Some(acc);
        }
        let result = match op {
            Times => self.apply_into(&[acc], next, dest)?,
            TryEach | FlatMap => self.apply(&[x], next)?,
            Map2 => {
                let (p, u) = other?;
                let y = self.ssa.read(p, i, u);
                self.apply(&[x, (y, u)], next)?
            }
            _ => self.apply_into(&[acc, x], next, dest)?,
        };
        self.end_args()?;
        if let Some(dst) = output {
            if op == MapWithState {
                let (state, value) = self.split(result)?;
                let ty = self.state_type(init.1, state.1)?;
                let list = list_of(self.types.root(value.1))?;
                self.ssa.types[i + 1] = ty;
                self.ssa.types[dst] = list;
                self.ssa.store(dst, i, value.0);
                if let Some(mark) = checkpoint {
                    self.ssa.call(RESTORE, &[mark, state.0, zero], U64);
                }
                self.ssa.loop_end(header, i, state.0, None);
                return self.pair((i + 1, ty), (dst, list));
            }
            let ty = self.types.root(result.1);
            self.ssa.store(dst, i, result.0);
            if op == RunningFold {
                self.ssa.types[i + 1] = self.types.common(ty, init.1)?;
                self.ssa.loop_end(header, i, result.0, None);
            } else {
                self.ssa.loop_end(header, i, i + 1, None);
            }
            if op == FlatMap {
                if !matches!(ty, WORDS..=LONGS) {
                    return None;
                }
                return Some((self.ssa.call(FLATTEN, &[dst], ty), ty));
            }
            let list = list_of(ty)?;
            self.ssa.types[dst] = list;
            return Some((dst, list));
        }
        let (x, y) = self
            .split(result)
            .map_or((result, None), |(x, y)| (x, Some(y)));
        let t = self.state_type(a.1, x.1)?;
        self.ssa.types[i + 1] = t;
        let value = match (b, y) {
            (Some(b), Some(y)) => {
                let u = self.state_type(b.1, y.1)?;
                self.ssa.types[i + 2] = u;
                self.pair((i + 1, t), (i + 2, u))?
            }
            (None, None) => (i + 1, t),
            _ => return None,
        };
        if let Some(mark) = checkpoint {
            self.ssa
                .call(RESTORE, &[mark, x.0, y.map_or(zero, |v| v.0)], U64);
        }
        self.ssa.loop_end(header, i, x.0, y.map(|v| v.0));
        Some(value)
    }

    fn state_type(&mut self, init: Ty, step: Ty) -> Option<Ty> {
        self.types.common(init, step)
    }

    fn apply<const N: usize>(&mut self, args: &[Value; N], next: u16) -> Option<Value> {
        self.apply_into(args, next, None)
    }

    fn apply_into<const N: usize>(
        &mut self,
        args: &[Value; N],
        next: u16,
        dest: Option<usize>,
    ) -> Option<Value> {
        if self.take(Bar).is_some() {
            let base = self.locals.len();
            for (i, &v) in args.iter().enumerate() {
                if i != 0 {
                    self.take(Comma)?;
                }
                self.pattern(v)?;
            }
            self.take(Bar)?;
            let result = if dest.is_some() && self.kind() == faun_syntax::lex::Kind::LBrace {
                self.record(next, dest)?
            } else {
                self.expr(next)?
            };
            self.locals.truncate(base);
            return Some(result);
        }
        if let [v] = &args[..] {
            if self.kind() == Dot {
                return self.numeric_method(*v, next);
            }
            if self.take(TypeIdent) == Some(ty::U8) {
                (self.reference(ty::U8)? == Wrap).then_some(())?;
                return self.wrap_byte(*v);
            }
        }
        let name = self.take(Ident)?;
        let (Arg::Callback(def), _) = self.lookup(name)? else {
            return None;
        };
        let base = self.inputs.len();
        let types = args.map(|v| self.pass(v));
        let (id, t) = self.instance(def, &types)?;
        self.invoke(id, t, base)
    }
}
