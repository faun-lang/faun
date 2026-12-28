//! Constructors, associated functions and numeric methods.
use super::{Arg, Front, Value};
use crate::{
    check::{
        BOOL, BYTES, DATA, END_LIST, F64, FOUND, INT, NAT, NUM, PAIR, RECORD, TEXT, TRY_NAT,
        TRY_PAIR, Ty, U8, U16, U32, U64, integer, numerals, payload, result,
    },
    ssa::{Bin, Host, Inst, Val},
    standard::{Entry, Op, ty},
};
use faun_syntax::lex::Kind::{CallParen, Comma, Dot, Ident, TypeIdent};

impl Front<'_, '_> {
    pub(super) fn tag(&mut self, next: u16) -> Option<Value> {
        const BUILTINS: [&str; 10] = {
            use ty::{BOOL, F64, INT, LIST, NAT, STR, U8, U16, U32, U64};
            [LIST, NAT, INT, BOOL, U16, U32, U64, F64, U8, STR]
        };
        let tag = self.take(TypeIdent)?;
        if matches!(tag, ty::TRUE | ty::FALSE) {
            let bit = i64::from(tag == ty::TRUE);
            return Some((self.ssa.bind(Inst::Num(bit), BOOL), BOOL));
        }
        if BUILTINS.contains(&tag) {
            return self.builtin(tag, next);
        }
        if matches!(tag, ty::OK | ty::ERROR) {
            return self.result_constructor(tag, next);
        }
        if let Some(owner) = self.frame.file.methods.iter().find(|m| m.name == tag) {
            if self.eat(CallParen).is_some() {
                let value = self.record(next, Some(owner.ty))?;
                self.end_args()?;
                return Some(value);
            }
            self.eat(Dot)?;
            let name = self.take(Ident)?;
            let def = *owner.names.get(name)?;
            return match self.named(def)? {
                (Arg::Callback(_), _) => self.call(def, None, next),
                (Arg::Data(t), v) => Some((v, t)),
                _ => None,
            };
        }
        self.constructor(tag, next)
    }

    fn constructor(&mut self, tag: &str, next: u16) -> Option<Value> {
        if let Some((index, ty, fields)) = self.frame.file.constructor(tag) {
            let zero = self.ssa.int(0);
            let bytes = self.ssa.int(32 + 8 * i64::try_from(fields.len()).ok()?);
            let dst = self.ssa.host(Host::RecordAlloc, &[zero, bytes], ty);
            let tag = self.ssa.int(index);
            self.ssa.store(dst, zero, tag);
            if !fields.is_empty() {
                self.eat(CallParen)?;
                for (i, &t) in fields.iter().enumerate() {
                    self.separator(i)?;
                    let v = self.typed(t, next)?;
                    let slot = self.ssa.int((i + 1).try_into().ok()?);
                    self.ssa.store(dst, slot, v);
                }
                self.end_args()?;
            }
            return Some((dst, ty));
        }
        let data = self.frame.file.data?;
        if tag == data.empty {
            return Some((self.ssa.bind(Inst::Num(0), DATA), DATA));
        }
        (tag == data.node).then_some(())?;
        self.eat(CallParen)?;
        self.node(data, next)
    }

    fn result_constructor(&mut self, tag: &str, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        if tag == ty::OK {
            let (v, t) = self.expr(next)?;
            self.end_args()?;
            let expected = self.types.root(self.instances[self.frame.id].result);
            let t = self.settle((v, t), payload(expected).unwrap_or(NUM))?;
            let result = match self.types.root(t) {
                BOOL => FOUND,
                PAIR => {
                    let head = self.types.root(self.members[v.index()].value.1);
                    matches!(head, RECORD..=END_LIST).then_some(TRY_PAIR)?
                }
                // The signature names the payload.
                t if numerals(t) => {
                    self.types.unify(t, payload(expected)?)?;
                    expected
                }
                t => result(t)?,
            };
            return Some((v, result));
        }

        (self.take(TypeIdent)? == self.frame.file.error_tag?).then_some(())?;
        self.end_args()?;
        let t = self.types.root(self.instances[self.frame.id].result);
        if t == TRY_PAIR {
            // The first field is always a pointer. Its missing sentinel
            // makes the second register irrelevant on the error path.
            let super::Output::Pair(a, b) = self.aggregates.get(&self.frame.id)?.output? else {
                return None;
            };
            let bad = self.ssa.bind(Inst::Num(-1), a);
            let unused = self.ssa.bind(Inst::Num(0), b);
            return Some((self.pair((bad, a), (unused, b))?.0, t));
        }
        payload(t)?;
        Some((self.ssa.bind(Inst::Num(-1), t), t))
    }

    fn builtin(&mut self, tag: &str, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let entry = crate::standard::lookup(tag, self.take(Ident)?)?;
        if entry.arity == 0 && tag == ty::F64 {
            let (_, body) = entry.code().1.split_once('=')?;
            let digits = body
                .trim()
                .strip_prefix(tag)?
                .strip_prefix("(0x")?
                .strip_suffix(')')?;
            let bits = u64::from_str_radix(digits, 16).ok()?;
            return Some((self.ssa.bind(Inst::Num(bits.cast_signed()), F64), F64));
        }
        let Some(op) = entry.op else {
            let def = self.library_def(entry)?;
            return self.call(def, None, next);
        };
        if op == Op::Zero {
            return Some((self.ssa.bind(Inst::Num(0), U64), U64));
        }
        self.eat(CallParen)?;
        if tag == ty::LIST {
            return self.list(op, next);
        }
        if op == Op::PackLittle {
            return self.pack_little(next);
        }
        self.conversion(op, tag, next)
    }

    fn pack_little(&mut self, next: u16) -> Option<Value> {
        let byte = self.typed(U8, next)?;
        let mut v = self.wrap((byte, U8), U32)?.0;
        for bits in [8, 16, 24] {
            self.eat(Comma)?;
            let byte = self.typed(U8, next)?;
            let byte = self.wrap((byte, U8), U32)?.0;
            let shift = self.ssa.int(bits);
            let high = self.ssa.binary(Bin::Shl, byte, shift, U32);
            v = self.ssa.binary(Bin::Or, v, high, U32);
        }
        self.end_args()?;
        Some((v, U32))
    }

    fn decode(&mut self, op: Op, value: Val, ty: Ty, next: u16) -> Option<Value> {
        self.types.argument(ty, BYTES)?;
        if op == Op::Hex {
            return Some((self.ssa.host(Host::HexText, &[value], TEXT), TEXT));
        }
        self.expect_method(ty::RESULT, Op::OkOr)?;
        let fallback = self.typed(TEXT, next)?;
        self.end_args()?;
        Some((
            self.ssa.host(Host::FromAscii, &[value, fallback], TEXT),
            TEXT,
        ))
    }

    fn conversion(&mut self, op: Op, tag: &str, next: u16) -> Option<Value> {
        let (v, t) = self.expr(next)?;
        self.end_args()?;
        Some(match op {
            Op::Hex | Op::FromAscii => self.decode(op, v, t, next)?,
            Op::Wrap => self.wrap((v, t), self.frame.file.scalar(tag)?)?,
            Op::Sqrt => {
                self.types.unify(t, F64)?;
                (self.ssa.binary(Bin::Sqrt, v, v, F64), F64)
            }
            Op::OfU32 => {
                self.types.argument(t, U32)?;
                (v, U64)
            }
            Op::RoundWord => {
                self.types.unify(t, U64)?;
                (self.ssa.host(Host::RoundWord, &[v], F64), F64)
            }
            Op::FromInt => {
                self.types.unify(t, INT)?;
                let zero = self.ssa.int(0);
                let neg = self.ssa.binary(Bin::Lt, v, zero, BOOL);
                let bad = self.ssa.bind(Inst::Num(-1), TRY_NAT);
                (self.ssa.select(neg, bad, v, TRY_NAT), TRY_NAT)
            }
            Op::OfNat => {
                self.types.unify(t, NAT)?;
                (v, INT)
            }
            Op::Round => {
                if self.types.root(t) != INT {
                    self.types.unify(t, NAT)?;
                }
                (self.ssa.binary(Bin::To, v, v, F64), F64)
            }
            _ => return None,
        })
    }

    pub(super) fn wrap(&mut self, (v, t): Value, out: Ty) -> Option<Value> {
        let t = self.types.root(t);
        self.types.unify(t, NUM)?;
        let number = if t == NUM {
            self.ssa.number(v)
        } else {
            self.ssa.low_digit(v)
        };
        if let Some(n) = number {
            let mask = match out {
                U8 => 255,
                U16 => 0xffff,
                U32 => i64::from(u32::MAX),
                _ => -1,
            };
            return Some((self.ssa.bind(Inst::Num(n & mask), out), out));
        }
        Some((self.ssa.binary(Bin::To, v, v, out), out))
    }

    pub(super) fn numeric_method(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        use Op::{Add, Max, Min, Mul, Select, Sub, Times};
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        self.eat(CallParen)?;
        let ty = self.types.root(t);
        let entry = self.numeric_entry(ty, name)?;
        let Some(op) = entry.op else {
            let def = self.library_def(entry)?;
            return self.call(def, Some((v, t)), next);
        };
        let result = match op {
            Times => {
                self.types.unify(ty, NAT)?;
                return self.sequence_call((v, NAT), Times, next);
            }
            Select | Min | Max => self.choose(op, (v, t), next)?,
            Add | Sub | Mul => {
                let b = self.expr(next)?;
                let bin = match op {
                    Add => Bin::Add,
                    Sub => Bin::Sub,
                    _ => Bin::Mul,
                };
                self.arithmetic(bin, (v, ty), b)?
            }
            _ => self.numeric_unary(op, v, ty, next)?,
        };
        self.end_args()?;
        Some(result)
    }

    fn choose(&mut self, op: Op, receiver: Value, next: u16) -> Option<Value> {
        let ty = self.types.root(receiver.1);
        let arg = self.expr(next)?;
        let (test, left, right) = if op == Op::Select {
            self.eat(Comma)?;
            (receiver.0, arg, self.expr(next)?)
        } else {
            let cmp = if op == Op::Max { Bin::Gt } else { Bin::Lt };
            self.types.binary(cmp, ty, arg.1)?;
            let test = self.ssa.binary(cmp, receiver.0, arg.0, BOOL);
            (test, receiver, arg)
        };
        let yes = self.ssa.start();
        let no = self.ssa.start();
        self.join(test, (yes, left), (no, right))
    }

    fn numeric_entry(&self, ty: Ty, name: &str) -> Option<&'static Entry> {
        use Op::{Add, Max, Min, Mul, Sub};
        let owner = match ty {
            INT => ty::INT,
            NAT | NUM => ty::NAT,
            BOOL => ty::BOOL,
            U64 => ty::U64,
            U16 => ty::U16,
            U32 => ty::U32,
            U8 => ty::U8,
            F64 => ty::F64,
            _ if self.types.undecided(ty) => ty::NAT,
            _ => return None,
        };
        let shared = if ty == INT {
            crate::standard::lookup(ty::NAT, name)
        } else {
            None
        };
        shared
            .filter(|e| matches!(e.op, Some(Add | Sub | Mul | Min | Max)))
            .or_else(|| crate::standard::lookup(owner, name))
    }

    fn numeric_unary(&mut self, op: Op, v: Val, ty: Ty, next: u16) -> Option<Value> {
        use Op::{OfNat, Sqrt, ToNat};
        Some(match op {
            // A narrower word has the same bits as a natural.
            ToNat if ty == U64 => (self.ssa.binary(Bin::To, v, v, NAT), NAT),
            ToNat => (v, NAT),
            OfNat if ty == U64 => (self.ssa.binary(Bin::To, v, v, INT), INT),
            OfNat => {
                if !integer(ty) {
                    self.types.unify(ty, NAT)?;
                }
                (v, INT)
            }
            Op::Not => {
                let mask = self.ssa.bind(Inst::Num(-1), ty);
                (self.ssa.binary(Bin::Xor, v, mask, ty), ty)
            }
            Op::RotateRight => {
                let n = self.typed(NAT, next)?;
                (self.ssa.host(Host::RotateRight, &[v, n], U32), U32)
            }
            Op::LittleBytes | Op::BigBytes => self.unpack_bytes(v, op)?,
            Op::Abs => {
                let zero = self.ssa.int(0);
                let neg = self.ssa.binary(Bin::Lt, v, zero, BOOL);
                let opposite = self.ssa.binary(Bin::Sub, zero, v, INT);
                (self.ssa.select(neg, opposite, v, NAT), NAT)
            }
            Op::IntegerPart => self.integer_part(v, next)?,
            Op::Floor => (self.ssa.host(Host::Floor, &[v], F64), F64),
            Sqrt => (self.ssa.binary(Bin::Sqrt, v, v, F64), F64),
            _ => return None,
        })
    }

    fn unpack_bytes(&mut self, v: Val, op: Op) -> Option<Value> {
        let mut bytes = [(v, U8); 4];
        for (i, byte) in bytes.iter_mut().enumerate() {
            let shift = self.ssa.int(i64::try_from(i * 8).ok()?);
            let v = self.ssa.binary(Bin::Shr, v, shift, U32);
            *byte = self.wrap((v, U32), U8)?;
        }
        if op == Op::BigBytes {
            bytes.reverse();
        }
        self.tuple(&bytes)
    }

    fn integer_part(&mut self, v: Val, next: u16) -> Option<Value> {
        self.end_args()?;
        let natural = self.peek_method(ty::RESULT) == Some(Op::TryMap);
        if natural {
            self.expect_method(ty::RESULT, Op::TryMap)?;
            (self.take(TypeIdent)? == ty::NAT && self.reference(ty::NAT)? == Op::FromInt)
                .then_some(())?;
            self.end_args()?;
        }
        self.expect_method(ty::RESULT, Op::OkOr)?;
        let result = if natural { NAT } else { INT };
        let default = self.typed(result, next)?;
        let flag = self.ssa.bind(Inst::Num(natural.into()), BOOL);
        Some((
            self.ssa
                .host(Host::IntegerPart, &[v, default, flag], result),
            result,
        ))
    }
}
