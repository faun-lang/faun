//! Constructors, associated functions and numeric methods.
use super::{Arg, DefId, Front, Value, parse::operator};
use crate::{
    check::{
        BOOL, BYTES, END_RECORD, F64, FAILED, INT, NAT, NUM, RECORD, TEXT, TRY_NAT, Ty, U8, U16,
        U32, U64, integer, scalar,
    },
    ssa::{Bin, Host, Inst, Val},
    standard::{Entry, Op, ty},
};
use faun_syntax::lex::Kind::{CallParen, Comma, Dot, EffectIdent, Ident, LBrace, TypeIdent};

const BUILTINS: [&str; 10] = {
    use ty::{BOOL, F64, INT, LIST, NAT, STR, U8, U16, U32, U64};
    [LIST, NAT, INT, BOOL, U16, U32, U64, F64, U8, STR]
};

fn word_mask(t: Ty) -> i64 {
    match t {
        U8 => 255,
        U16 => 0xffff,
        U32 => i64::from(u32::MAX),
        _ => -1,
    }
}

impl Front<'_, '_> {
    pub(super) fn tag(&mut self, next: u16) -> Option<Value> {
        let tag = self.take(TypeIdent)?;
        if matches!(tag, ty::TRUE | ty::FALSE) {
            let bit = i64::from(tag == ty::TRUE);
            return Some((self.ssa.bind(Inst::Num(bit), BOOL), BOOL));
        }
        if tag == ty::RESULT || BUILTINS.contains(&tag) && self.before_builder() {
            self.frame.at -= 1;
            let def = self.function_named(None)?;
            return self.call(def, None, next);
        }
        // `Str.join` names the type even if the program declares `Str(Str)`.
        let own = self.kind() != Dot && !self.frame.file.in_library();
        if BUILTINS.contains(&tag) && !own
            || self.frame.file.in_library() && matches!(tag, ty::POS | ty::NEGSUCC)
        {
            return self.builtin(tag, next);
        }
        if matches!(tag, ty::OK | ty::ERROR) {
            return self.result_constructor(tag == ty::OK, next);
        }
        if let Some(ty) = self.method_owner(tag) {
            return self.own_function(ty, next);
        }
        self.frame.at -= 1;
        if let Some(c) = self.constructor() {
            return self.construct(c, next);
        }
        self.frame.at += 1;
        if self.kind() == CallParen {
            let ty = self.wrapped_record(tag)?;
            self.frame.at += 1;
            return self.wrap_record(ty, next);
        }
        let Some(ty) = self.frame.file.scalar(tag) else {
            return self.error_value(tag);
        };
        matches!(ty, RECORD..=END_RECORD).then_some(())?;
        self.own_function(ty, next)
    }

    /// The type of a method. `Log.read(x)` names the type even if it has a constructor
    /// `Log`.
    fn method_owner(&self, tag: &str) -> Option<Ty> {
        if self.kind() != Dot {
            return None;
        }
        let file = self.frame.file;
        let ty = file.scalar(tag)?;
        let name = self.frame.tokens.get(self.frame.at + 1)?;
        self.method_named(ty, name.text(file.source)).map(|_| ty)
    }

    fn own_function(&mut self, ty: Ty, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let name = self.take(Ident).or_else(|| self.take(EffectIdent))?;
        let Some(def) = self.method_named(ty, name) else {
            return self.derived_function(ty, name, next);
        };
        match self.named(def)? {
            (Arg::Callback(_), _) => self.call(def, None, next),
            (Arg::Data(t), v) => Some((v, t)),
            _ => None,
        }
    }

    /// The value of `a.zero` or `a.of(x)`, if the caller decides what `a` is.
    pub(super) fn type_function(&mut self, t: Ty, next: u16) -> Option<Value> {
        let t = self.types.fix(t)?;
        let template = self.types.template(t);
        if self.home(template).is_some() {
            return self.own_function(template, next);
        }
        let Some(owner) = self.number(template) else {
            return self.types.fail("can't tell what this type variable is");
        };
        self.builtin(owner, next)
    }

    /// Whether `List.map2.{` comes next. The builder calls the library's own
    /// definition, because a native operation reads its arguments from tokens.
    fn before_builder(&self) -> bool {
        let next = self.frame.tokens[self.frame.at..].get(2..4);
        next.is_some_and(|t| t[0].kind == Dot && t[1].kind == LBrace)
    }

    /// The value of `Log(record)`, after the parenthesis.
    fn wrap_record(&mut self, ty: Ty, next: u16) -> Option<Value> {
        let value = if self.kind() == LBrace {
            self.record(next, Some(ty))?
        } else {
            let record = self.expr(next)?;
            self.converted(record, Some(ty))?
        };
        self.end_args()?;
        Some(value)
    }

    /// `NegSucc(n)` is -1 - n. The same operation recovers the field.
    pub(super) fn negative_successor(&mut self, n: Val) -> Val {
        let minus_one = self.ssa.int(-1);
        self.ssa.binary(Bin::Sub, minus_one, n, INT)
    }

    /// The argument of `Str(bytes)`, `F64(word)` or `U8(n)` as that type.
    fn represented(&mut self, tag: &str, next: u16) -> Option<Value> {
        Some(match tag {
            ty::POS => (self.typed(NAT, next)?, INT),
            ty::NEGSUCC => {
                let n = self.typed(NAT, next)?;
                (self.negative_successor(n), INT)
            }
            ty::STR => (self.typed(BYTES, next)?, TEXT),
            ty::F64 => {
                let word = self.typed(U64, next)?;
                self.same_bits(word, F64)
            }
            _ => {
                let n = self.typed(NAT, next)?;
                self.wrap((n, NAT), self.frame.file.scalar(tag)?)?
            }
        })
    }

    pub(super) fn scalar_constant(&mut self, tag: &str, entry: &Entry) -> Option<Value> {
        let t = self.frame.file.scalar(tag).filter(|&t| scalar(t))?;
        // Such as `F64(0x7ff0000000000000)`, `Pos(0)` or `0`.
        let (_, body) = entry.code().1.split_once('=')?;
        let digits = body.rsplit('(').next()?.trim().trim_end_matches(')');
        let hex = digits.strip_prefix("0x");
        let bits = u64::from_str_radix(hex.unwrap_or(digits), 10 + 6 * u32::from(hex.is_some()));
        Some((self.ssa.bind(Inst::Num(bits.ok()?.cast_signed()), t), t))
    }

    fn builtin(&mut self, tag: &str, next: u16) -> Option<Value> {
        if self.frame.file.in_library() && self.eat(CallParen).is_some() {
            let value = self.represented(tag, next)?;
            self.end_args()?;
            return Some(value);
        }
        self.eat(Dot)?;
        let entry = crate::standard::lookup(tag, self.take(Ident)?)?;
        // Like `a.compare(b)`, compare the two numbers in one step. The library
        // definition walks them down to zero, even for the ranks of floats.
        if entry.key() == "Nat.compare" {
            self.eat(CallParen)?;
            let a = self.typed(NAT, next)?;
            self.eat(Comma)?;
            let b = self.typed(NAT, next)?;
            self.end_args()?;
            let code = self.order_of(a, b);
            return self.order(code);
        }
        if entry.arity == 0 {
            return self.scalar_constant(tag, entry);
        }
        let Some(op) = entry.op.filter(|&op| op != Op::FromUtf8) else {
            let def = self.library_def(entry)?;
            return self.call(def, None, next);
        };
        self.eat(CallParen)?;
        if tag == ty::LIST {
            if matches!(op, Op::Range | Op::Repeat) {
                return self.list(op, next);
            }
            // List.map(xs, f) and xs.map(f) enter the same traversal.
            let xs = self.expr(next)?;
            self.types.item(xs.1)?;
            if entry.arity > 1 {
                self.eat(Comma)?;
            }
            return self.sequence_call(xs, op, next);
        }
        self.conversion(op, tag, next)
    }

    fn decode(&mut self, op: Op, value: Val, ty: Ty, next: u16) -> Option<Value> {
        let ty = self.settle(ty, BYTES)?;
        self.types.unify(ty, BYTES)?;
        if op == Op::Hex {
            return Some((self.ssa.host(Host::HexText, &[value], TEXT), TEXT));
        }
        let (check, error) = if matches!(op, Op::IsAscii | Op::FromAscii) {
            (Host::IsAscii, "NotAscii")
        } else {
            (Host::IsUtf8, "NotUtf8")
        };
        let test = self.ssa.host(check, &[value], BOOL);
        if matches!(op, Op::IsAscii | Op::IsUtf8) {
            return Some((test, BOOL));
        }
        // A caller supplying a fallback only needs to choose between two texts.
        if self.peek_method(ty::RESULT) == Some(Op::OkOr) {
            self.method(ty::RESULT)?;
            let fallback = self.typed(TEXT, next)?;
            self.end_args()?;
            return Some((self.ssa.select(test, value, fallback, TEXT), TEXT));
        }
        let yes = self.ssa.start();
        let found = self.succeed((value, TEXT), FAILED)?;
        let no = self.ssa.start();
        let error = self.known_error(error);
        self.join(test, (yes, found), (no, error))
    }

    pub(super) fn conversion(&mut self, op: Op, tag: &str, next: u16) -> Option<Value> {
        let value = self.expr(next)?;
        self.end_args()?;
        self.convert(op, tag, value, next)
    }

    /// Call a function such as `Nat.from_utf8` that an argument names.
    pub(super) fn referenced<const N: usize>(
        &mut self,
        args: &[Value; N],
        next: u16,
    ) -> Option<Value> {
        let start = self.frame.at;
        let tag = self.take(TypeIdent)?;
        let own = self.frame.file.scalar(tag);
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        if let [value] = args[..]
            && let Some(entry) = crate::standard::lookup(tag, name)
        {
            match entry.op {
                Some(Op::ToUtf8) => {
                    self.types.unify(value.1, TEXT)?;
                    return Some((value.0, BYTES));
                }
                Some(op) if op != Op::FromUtf8 && tag != ty::LIST => {
                    return self.convert(op, tag, value, next);
                }
                _ => {}
            }
        }
        let own_name = own.is_some_and(|t| self.method_named(t, name).is_some());
        if let ([value], "inspect", Some(t @ RECORD..=END_RECORD), false) =
            (&args[..], name, own, own_name)
        {
            // Every type can be shown.
            if self.types.template(value.1) == t {
                return Some((self.inspect(*value)?, TEXT));
            }
        }
        if let &[a, b] = &args[..]
            && let Some(op) = operator(name)
            && let Some(t) = own.filter(|&t| scalar(t) && t != BOOL)
        {
            self.types.unify(a.1, t)?;
            self.types.unify(b.1, t)?;
            return self.arithmetic(op, (a.0, t), (b.0, t));
        }
        self.frame.at = start;
        let def = self.function_named(own)?;
        self.invoke_values(def, args)
    }

    /// The definition of `Type.function`, where `own` is the type if a file declares it.
    pub(super) fn function_named(&mut self, own: Option<Ty>) -> Option<DefId> {
        let tag = self.take(TypeIdent)?;
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        if let Some(t @ (RECORD..=END_RECORD)) = own {
            return self.method_named(t, name);
        }
        self.library_def(crate::standard::lookup(tag, name)?)
    }

    fn convert(&mut self, op: Op, tag: &str, (v, t): Value, next: u16) -> Option<Value> {
        use Op::{DecodeUtf8, FromAscii, Hex, IsAscii, IsUtf8};
        Some(match op {
            Hex | IsAscii | FromAscii | DecodeUtf8 | IsUtf8 => self.decode(op, v, t, next)?,
            Op::Wrap => self.wrap((v, t), self.frame.file.scalar(tag)?)?,
            Op::Sqrt | Op::ToNat => {
                let word = self.frame.file.scalar(tag)?;
                self.types.unify(t, word)?;
                self.numeric_unary(op, v, word, next)?
            }
            Op::Decimal => self.numeric_unary(op, v, t, next)?,
            Op::OfU32 => {
                self.types.unify(t, U32)?;
                (v, U64)
            }
            Op::RoundWord | Op::RoundU32 => {
                let word = if op == Op::RoundWord { U64 } else { U32 };
                self.types.unify(t, word)?;
                (self.ssa.host(Host::RoundWord, &[v], F64), F64)
            }
            Op::FromInt => {
                self.types.unify(t, INT)?;
                let zero = self.ssa.int(0);
                let neg = self.ssa.binary(Bin::Lt, v, zero, BOOL);
                let bad = self.known_error("Negative").0;
                let result = self.ssa.select(neg, bad, v, TRY_NAT);
                self.set_errors(result, self.errors_of(bad));
                (result, TRY_NAT)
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

    /// The bits of a float as a word, or the reverse.
    pub(super) fn same_bits(&mut self, v: Val, t: Ty) -> Value {
        let zero = self.ssa.bind(Inst::Num(0), U64);
        (self.ssa.binary(Bin::Xor, v, zero, t), t)
    }

    /// The low bits of a number, a `Bool` or a value with a `to_int` method.
    pub(super) fn wrap(&mut self, (mut v, t): Value, out: Ty) -> Option<Value> {
        let mut t = self.types.root(t);
        let owner = self.types.template(t);
        if t == BOOL {
            (v, t) = self.same_bits(v, U64);
        } else if let Some(own) = self.method_named(owner, "to_int") {
            (v, t) = self.invoke_values(own, &[(v, t)])?;
            t = self.types.root(t);
        }
        self.types.unify(t, NUM)?;
        let number = if t == NUM {
            self.ssa.number(v)
        } else {
            self.ssa.digits(v).and_then(|n| n.first().copied())
        };
        if let Some(n) = number {
            let mask = word_mask(out);
            return Some((self.ssa.bind(Inst::Num(n & mask), out), out));
        }
        Some((self.ssa.binary(Bin::To, v, v, out), out))
    }

    pub(super) fn numeric_method(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        self.eat(CallParen)?;
        let ty = self.types.root(t);
        if ty != BOOL
            && let Some(op) = operator(name)
        {
            let other = self.expr(next)?;
            self.end_args()?;
            return self.arithmetic(op, (v, ty), other);
        }
        if let Some(entry) = self.numeric_entry(ty, name) {
            return self.numeric_operation(entry, (v, ty), next);
        }
        // An Int method can settle a numeral before it defaults to Nat.
        (ty == NUM || self.types.undecided(ty)).then_some(())?;
        let entry = crate::standard::lookup(ty::INT, name)?;
        self.types.unify(ty, INT)?;
        self.numeric_operation(entry, (v, INT), next)
    }

    /// Call a method of a number whose first argument is already read.
    pub(super) fn numeric_operation(
        &mut self,
        entry: &'static Entry,
        (v, t): Value,
        next: u16,
    ) -> Option<Value> {
        use Op::{Max, Min, Select, ShiftLeft, ShiftRight, Times};
        let ty = self.types.root(t);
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
            ShiftLeft | ShiftRight => {
                let b = self.expr(next)?;
                let bin = if op == ShiftLeft { Bin::Shl } else { Bin::Shr };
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

    fn number(&self, ty: Ty) -> Option<&'static str> {
        Some(match ty {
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
        })
    }

    pub(super) fn numeric_entry(&self, ty: Ty, name: &str) -> Option<&'static Entry> {
        use Op::{Max, Min};
        let owner = self.number(ty)?;
        let shared = if ty == INT {
            crate::standard::lookup(ty::NAT, name)
        } else {
            None
        };
        shared
            .filter(|e| matches!(e.op, Some(Min | Max)))
            .or_else(|| crate::standard::lookup(owner, name))
    }

    fn natural(&mut self, v: Val, ty: Ty) -> Value {
        // A narrower word has the same bits as a natural.
        if ty == U64 || self.types.undecided(ty) {
            self.types.unsigned(ty);
            (self.ssa.binary(Bin::To, v, v, NAT), NAT)
        } else {
            (v, NAT)
        }
    }

    fn numeric_unary(&mut self, op: Op, v: Val, ty: Ty, next: u16) -> Option<Value> {
        use Op::{OfNat, Sqrt, ToNat};
        Some(match op {
            ToNat => self.natural(v, ty),
            OfNat if ty == U64 => (self.ssa.binary(Bin::To, v, v, INT), INT),
            OfNat => {
                if !integer(ty) {
                    self.types.unify(ty, NAT)?;
                }
                (v, INT)
            }
            Op::RotateRight => {
                let n = self.typed(NAT, next)?;
                (self.ssa.host(Host::RotateRight, &[v, n], U32), U32)
            }

            Op::Abs => {
                let zero = self.ssa.int(0);
                let neg = self.ssa.binary(Bin::Lt, v, zero, BOOL);
                let opposite = self.ssa.binary(Bin::Sub, zero, v, INT);
                (self.ssa.select(neg, opposite, v, NAT), NAT)
            }
            Op::IntegerPart => self.integer_part(v, next)?,
            Op::Decimal => {
                let ty = self.types.root(ty);
                (self.interpolation(v, ty, false)?, TEXT)
            }
            Op::IsNegative => {
                let zero = self.ssa.int(0);
                (self.ssa.binary(Bin::Lt, v, zero, BOOL), BOOL)
            }
            Op::Floor => (self.ssa.host(Host::Floor, &[v], F64), F64),
            Sqrt => (self.ssa.binary(Bin::Sqrt, v, v, F64), F64),
            _ => return None,
        })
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
