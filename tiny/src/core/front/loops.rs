//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Value};
use crate::check::{BOOL, DOUBLES, EMPTY, F64, FLAGS, INT, LONGS, PAIR, RANGE, U64, WORDS};
use crate::native::{ARG_NAT, REPEAT};
use crate::{Bin, Inst};
use faun_syntax::lex::Kind::{Bar, CallParen, Comma, Dot, EffectIdent, Ident, RParen, TypeIdent};

pub(super) const REPEAT_WORD: usize = ARG_NAT + 12;
const CHECKPOINT: usize = ARG_NAT + 13;
const RESTORE: usize = ARG_NAT + 14;
const FLATTEN: usize = ARG_NAT + 15;
const ARRAY: usize = ARG_NAT + 17;

fn item(t: usize) -> Option<usize> {
    match t {
        RANGE | WORDS | INT => Some(INT),
        DOUBLES => Some(F64),
        LONGS => Some(U64),
        _ => None,
    }
}
fn list_of(t: usize) -> Option<usize> {
    match t {
        INT => Some(WORDS),
        F64 => Some(DOUBLES),
        U64 => Some(LONGS),
        _ => None,
    }
}

impl<'a, const DIRECT: bool> Front<'a, '_, DIRECT> {
    pub(super) fn list(&mut self, next: u16) -> Option<Value> {
        self.take(Dot)?;
        let op = self.take(Ident)?;
        self.take(CallParen)?;
        if op == "range" {
            let n = self.typed(INT, next)?;
            self.end_args()?;
            return Some((n, RANGE));
        }
        (op == "repeat").then_some(())?;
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
        Some((self.ssa.bind(Inst::Call(fun, vec![v, n])), out))
    }

    fn sequence_op(&mut self) -> Option<&'a str> {
        self.take(Dot)?;
        let name = self.take(Ident).or_else(|| self.take(EffectIdent))?;
        self.take(CallParen)?;
        Some(name)
    }

    pub(super) fn list_method(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        let t = self.types.root(t);
        let ty = item(t)?;
        let mut bound = if matches!(t, RANGE | INT) {
            v
        } else {
            self.ssa.bind(Inst::Length(v))
        };
        let mut op = self.sequence_op()?;
        let indexed = op == "with_index";
        if indexed {
            self.take(RParen)?;
            op = self.sequence_op()?;
        }
        let times = op == "times";
        if times != (t == INT)
            || (indexed && !matches!(op, "map" | "fold" | "flat_map" | "keep_if"))
        {
            return None;
        }
        if op == "size" {
            self.take(RParen)?;
            return Some((bound, INT));
        }
        if op == "get" {
            let at = self.typed(INT, next)?;
            self.end_args()?;
            self.method(Ident, "ok_or")?;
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
            "fold" | "times" | "running_fold" => {
                let x = self.expr(0, next)?;
                self.take(Comma)?;
                x
            }
            "map2" => {
                let (p, u) = self.expr(0, next)?;
                self.take(Comma)?;
                let u = self.types.root(u);
                if !matches!(u, WORDS..=LONGS) {
                    return None;
                }
                other = Some((p, item(u)?));
                let n = self.ssa.bind(Inst::Length(p));
                let test = self.ssa.bind(Inst::Binary(Bin::Lt, n, bound));
                bound = self.ssa.branch(test, |_, yes| if yes { n } else { bound });
                (zero, INT)
            }
            "try_each!" | "map" | "flat_map" | "keep_if" => (zero, INT),
            "sum" => (zero, ty),
            _ => return None,
        };
        let output = matches!(op, "map" | "keep_if" | "map2" | "flat_map" | "running_fold")
            .then(|| self.ssa.bind(Inst::Call(ARRAY, vec![zero, bound])));
        let (a, b) = self.split(init).map_or((init, None), |(a, b)| (a, Some(b)));
        let array = |t| matches!(t, WORDS..=LONGS | EMPTY);
        let record = self.types.root(a.1) == crate::check::RECORD;
        let dest = if record {
            Some(self.record_space()?)
        } else {
            None
        };
        let checkpoint = (record
            || op == "try_each!"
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
        if matches!(op, "map" | "keep_if") {
            let dst = output?;
            let mut keep = None;
            loop {
                let y = self.apply(&[x], next)?;
                self.end_args()?;
                if op == "map" {
                    x = y;
                } else {
                    self.types.unify(y.1, BOOL)?;
                    keep = Some((y.0, self.ssa.start(None)));
                }
                let f = &self.frame;
                if self.kind() != Dot {
                    break;
                }
                match f.file.tokens[f.at + 1].text(f.file.source) {
                    "map" => (),
                    "keep_if" if keep.is_none() => (),
                    _ => break,
                }
                op = self.sequence_op()?;
            }
            let list = list_of(self.types.root(x.1))?;
            if let Some((test, yes)) = keep {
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
        let result = match op {
            "sum" => {
                let op = if ty == F64 { Bin::FAdd } else { Bin::Add };
                (self.ssa.bind(Inst::Binary(op, acc.0, x.0)), ty)
            }
            "times" => self.apply_into(&[acc], next, dest)?,
            "try_each!" | "flat_map" => self.apply(&[x], next)?,
            "map2" => {
                let (p, u) = other?;
                let y = self.ssa.bind(Inst::Read(p, i));
                self.apply(&[x, (y, u)], next)?
            }
            _ => self.apply_into(&[acc, x], next, dest)?,
        };
        self.end_args()?;
        if let Some(dst) = output {
            let ty = self.types.root(result.1);
            self.ssa.bind(Inst::Store(dst, i, result.0));
            if op == "running_fold" {
                self.types.common(ty, init.1)?;
                self.ssa.loop_end(header, i, result.0, None);
            } else {
                self.ssa.loop_end(header, i, i + 1, None);
            }
            if op == "flat_map" {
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
        if args.iter().any(|v| v.1 == PAIR) {
            return None;
        }
        if let [v] = args {
            if self.kind() == Dot {
                return self.numeric_method(*v, next);
            }
            if self.take(TypeIdent) == Some("U8") {
                self.take(Dot)?;
                (self.take(Ident)? == "wrap").then_some(())?;
                return self.wrap_byte(*v);
            }
        }
        let name = self.take(Ident)?;
        let (Arg::Callback(def), _) = self.lookup(name)? else {
            return None;
        };
        let types = args
            .iter()
            .map(|v| Arg::Data(self.types.root(v.1)))
            .collect::<Vec<_>>();
        let (id, t) = self.instance(def, &types)?;
        let result = self
            .ssa
            .bind(Inst::Call(id, args.iter().map(|v| v.0).collect()));
        Some((result, t))
    }
}
