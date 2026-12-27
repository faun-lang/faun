//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Value};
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
const RESTORE: usize = ARG_NAT + 14;
const FLATTEN: usize = ARG_NAT + 15;
pub(super) const ARRAY: usize = ARG_NAT + 17;

pub(super) fn item(t: usize) -> Option<usize> {
    match t {
        RANGE | WORDS | INT => Some(INT),
        DOUBLES => Some(F64),
        LONGS => Some(U64),
        _ => None,
    }
}
pub(super) fn list_of(t: usize) -> Option<usize> {
    match t {
        INT => Some(WORDS),
        F64 => Some(DOUBLES),
        U64 => Some(LONGS),
        _ => None,
    }
}

impl<'a, const DIRECT: bool> Front<'a, '_, DIRECT> {
    pub(super) fn list(&mut self, next: u16) -> Option<Value> {
        let op = self.method(ty::LIST)?;
        if op == Range {
            let n = self.typed(INT, next)?;
            self.end_args()?;
            return Some((n, RANGE));
        }
        (op == Repeat).then_some(())?;
        let (v, t) = self.expr(0, next)?;
        self.take(Comma)?;
        let n = self.typed(INT, next)?;
        self.end_args()?;
        let ty = self.types.root(t);
        let (fun, out) = if ty == BOOL {
            (REPEAT, FLAGS)
        } else {
            (REPEAT_WORD, list_of(ty)?)
        };
        let list = self.ssa.bind(Inst::Call(fun, vec![v, n]));
        if out != FLAGS {
            self.bounds.insert(list, n);
        }
        Some((list, out))
    }

    fn bound(&mut self, list: usize) -> usize {
        self.bounds
            .get(&list)
            .copied()
            .unwrap_or_else(|| self.ssa.bind(Inst::Length(list)))
    }

    pub(super) fn list_method(&mut self, v: Value, next: u16) -> Option<Value> {
        self.take(Dot)?;
        let name = self
            .take(Ident)
            .or_else(|| self.take(faun_syntax::lex::Kind::EffectIdent))?;
        self.take(faun_syntax::lex::Kind::CallParen)?;
        let entry = crate::standard::lookup(ty::LIST, name)?;
        if let Some(op) = entry.op
            && (self.recognize
                || !matches!(
                    op,
                    Size | IsEmpty
                        | Map
                        | Map2
                        | KeepIf
                        | Fold
                        | RunningFold
                        | MapWithState
                        | Any
                        | Append
                        | Count
                        | All
                ))
            && v.1 != EMPTY
        {
            return self.sequence_call(v, op, next);
        }
        entry.pure.then_some(())?;
        let def = self.library_def(entry)?;
        self.call(def, Some(v), next)
    }

    pub(super) fn sequence_call(&mut self, (v, t): Value, mut op: Op, next: u16) -> Option<Value> {
        let t = self.types.root(t);
        let ty = item(t)?;
        if matches!(op, Swap | Append) && matches!(t, WORDS..=LONGS) {
            let update = if op == Swap {
                let i = self.typed(INT, next)?;
                self.take(Comma)?;
                let j = self.typed(INT, next)?;
                Inst::Call(ARG_NAT + 21, vec![self.copy_list(v), i, j])
            } else {
                let (x, u) = self.expr(0, next)?;
                (self.types.common(ty, u)? == ty).then_some(())?;
                Inst::Call(ARG_NAT + 22, vec![self.copy_list(v), x])
            };
            self.end_args()?;
            return Some((self.ssa.bind(update), t));
        }
        let mut bound = if matches!(t, RANGE | INT) {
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
            let zero = self.ssa.bind(Inst::Num(0));
            return Some((self.ssa.bind(Inst::Binary(Bin::Eq, bound, zero)), BOOL));
        }
        if matches!(op, Get | First | Last) {
            let at = match op {
                First => self.ssa.bind(Inst::Num(0)),
                Last => {
                    let one = self.ssa.bind(Inst::Num(1));
                    self.ssa.bind(Inst::Binary(Bin::Sub, bound, one))
                }
                _ => self.typed(INT, next)?,
            };
            self.end_args()?;
            self.expect_method(ty::RESULT, OkOr)?;
            let (fallback, u) = self.expr(0, next)?;
            if self.types.common(ty, u)? != ty {
                return None;
            }
            self.end_args()?;
            let test = self.ssa.bind(Inst::Binary(Bin::Ult, at, bound));
            let val = self.ssa.branch(test, |s, yes| {
                if !yes {
                    fallback
                } else if t == RANGE {
                    at
                } else {
                    s.bind(Inst::Read(v, at))
                }
            });
            return Some((val, ty));
        }
        let zero = self.ssa.bind(Inst::Num(0));
        let mut other = None;
        let init = match op {
            Fold | Times | RunningFold | MapWithState => {
                let x = self.expr(0, next)?;
                self.take(Comma)?;
                x
            }
            Map2 => {
                let (p, u) = self.expr(0, next)?;
                self.take(Comma)?;
                let u = self.types.root(u);
                if !matches!(u, WORDS..=LONGS) {
                    return None;
                }
                other = Some((p, item(u)?));
                let n = self.bound(p);
                let test = self.ssa.bind(Inst::Binary(Bin::Lt, n, bound));
                bound = self.ssa.branch(test, |_, yes| if yes { n } else { bound });
                (zero, INT)
            }
            Count | TryEach | Map | FlatMap | KeepIf => (zero, INT),
            Sum => (zero, ty),
            All | Any => (self.ssa.bind(Inst::Num(i64::from(op == All))), BOOL),
            _ => return None,
        };
        let output = op.length().map(|length| {
            let dst = self.ssa.bind(Inst::Call(ARRAY, vec![zero, bound]));
            if matches!(length, Length::Input | Length::Minimum) {
                self.bounds.insert(dst, bound);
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
        .then(|| self.ssa.bind(Inst::Call(CHECKPOINT, vec![])));
        let (header, i) = self.ssa.loop_start(bound, zero, a.0, b.map(|x| x.0));
        let acc = if let Some(b) = b {
            self.pair((i + 1, a.1), (i + 2, b.1))?
        } else {
            (i + 1, a.1)
        };
        let mut x = if matches!(t, RANGE | INT) {
            (i, INT)
        } else {
            (self.ssa.bind(Inst::Read(v, i)), ty)
        };
        if indexed {
            x = self.pair((i, INT), x)?;
        }
        if matches!(op, Map | KeepIf) {
            let dst = output?;
            let mut keep = None;
            loop {
                let y = self.apply(&[x], next)?;
                self.end_args()?;
                if op == Map {
                    x = y;
                } else {
                    self.types.unify(y.1, BOOL)?;
                    keep = Some((y.0, self.ssa.start(None)));
                }
                match self.peek_method(ty::LIST) {
                    Some(Map) => (),
                    Some(KeepIf) if keep.is_none() => (),
                    _ => break,
                }
                op = self.method(ty::LIST)?;
            }
            let list = list_of(self.types.root(x.1))?;
            if let Some((test, yes)) = keep {
                // A fused predicate invalidates the length of an earlier map.
                self.bounds.remove(&dst);
                self.ssa.bind(Inst::Store(dst, acc.0, x.0));
                let one = self.ssa.bind(Inst::Num(1));
                let len = self.ssa.bind(Inst::Binary(Bin::Add, acc.0, one));
                let no = self.ssa.start(None);
                let count = self.ssa.join(test, yes, len, no, acc.0);
                self.ssa.loop_end(header, i, count, None);
                let length = self.ssa.bind(Inst::Num(-1));
                self.ssa.bind(Inst::Store(dst, length, acc.0));
            } else {
                self.ssa.bind(Inst::Store(dst, i, x.0));
                self.ssa.loop_end(header, i, acc.0, None);
            }
            return Some((dst, list));
        }
        if matches!(op, Count | Any | All) {
            let (test, ty) = self.apply(&[x], next)?;
            self.types.unify(ty, BOOL)?;
            self.end_args()?;
            if op == Count {
                let n = self.ssa.bind(Inst::Binary(Bin::Add, acc.0, test));
                self.ssa.loop_end(header, i, n, None);
            } else {
                let stop = op == Any;
                let j = self.ssa.branch(test, |s, yes| {
                    if yes == stop {
                        bound
                    } else {
                        let one = s.bind(Inst::Num(1));
                        s.bind(Inst::Binary(Bin::Add, i, one))
                    }
                });
                self.ssa.loop_jump(header, j, test, None);
            }
            return Some(acc);
        }
        let result = match op {
            Sum => {
                let op = if ty == F64 { Bin::FAdd } else { Bin::Add };
                (self.ssa.bind(Inst::Binary(op, acc.0, x.0)), ty)
            }
            Times => self.apply_into(&[acc], next, dest)?,
            TryEach | FlatMap => self.apply(&[x], next)?,
            Map2 => {
                let (p, u) = other?;
                let y = self.ssa.bind(Inst::Read(p, i));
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
                self.ssa.bind(Inst::Store(dst, i, value.0));
                if let Some(mark) = checkpoint {
                    self.ssa
                        .bind(Inst::Call(RESTORE, vec![mark, state.0, zero]));
                }
                self.ssa.loop_end(header, i, state.0, None);
                return self.pair((i + 1, ty), (dst, list));
            }
            let ty = self.types.root(result.1);
            self.ssa.bind(Inst::Store(dst, i, result.0));
            if op == RunningFold {
                self.types.common(ty, init.1)?;
                self.ssa.loop_end(header, i, result.0, None);
            } else {
                self.ssa.loop_end(header, i, i + 1, None);
            }
            if op == FlatMap {
                if !matches!(ty, WORDS..=LONGS) {
                    return None;
                }
                return Some((self.ssa.bind(Inst::Call(FLATTEN, vec![dst])), ty));
            }
            return Some((dst, list_of(ty)?));
        }
        let (x, y) = self
            .split(result)
            .map_or((result, None), |(x, y)| (x, Some(y)));
        let t = self.state_type(a.1, x.1)?;
        let value = match (b, y) {
            (Some(b), Some(y)) => {
                let u = self.state_type(b.1, y.1)?;
                self.pair((i + 1, t), (i + 2, u))?
            }
            (None, None) => (i + 1, t),
            _ => return None,
        };
        if let Some(mark) = checkpoint {
            self.ssa.bind(Inst::Call(
                RESTORE,
                vec![mark, x.0, y.map_or(zero, |v| v.0)],
            ));
        }
        self.ssa.loop_end(header, i, x.0, y.map(|v| v.0));
        Some(value)
    }

    fn state_type(&mut self, init: usize, step: usize) -> Option<usize> {
        let t = self.types.root(step);
        if init == EMPTY && matches!(t, WORDS..=LONGS) {
            return Some(t);
        }
        self.types.common(init, t)
    }

    fn apply(&mut self, args: &[Value], next: u16) -> Option<Value> {
        self.apply_into(args, next, None)
    }

    fn apply_into(&mut self, args: &[Value], next: u16, dest: Option<usize>) -> Option<Value> {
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
                self.expr(0, next)?
            };
            self.locals.truncate(base);
            return Some(result);
        }
        if let [v] = args {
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
        let mut values = Vec::with_capacity(args.len());
        let types = args
            .iter()
            .map(|&v| self.pass(v, &mut values))
            .collect::<Vec<_>>();
        let (id, t) = self.instance(def, &types)?;
        self.invoke(id, t, values)
    }
}
