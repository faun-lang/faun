//! Numbers and the operations that programs are built from. Naturals have no
//! size limit, but most fit in a word, and the library's word types only ask
//! for the low bits of a result.
use crate::lower::{Lower, Typed, Val};
use crate::runtime as rt;
use crate::ssa::{Bin, Class, Cond, End, Inst, Kind, ListOp, NatOp, Routine, Test, id, ix};
use barb::{Definition, FnId, Operation, SequenceOperation};

const SMALL: u64 = (1 << 63) - 1;
const WORD: u128 = 1 << 64;

impl Lower<'_> {
    pub(crate) fn bin(&mut self, op: Bin, a: u32, b: u32) -> u32 {
        if let (Some(x), Some(y)) = (self.ssa.constant(a), self.ssa.constant(b))
            && let Some(n) = fold(op, x, y)
        {
            return self.ssa.num(n);
        }
        self.ssa.push(Kind::Raw, Inst::Bin(op, a, b))
    }

    /// The word of a natural of any size.
    pub(crate) fn nat_word(&mut self, v: Val) -> u32 {
        match v {
            Val::Words(run) => self.words(run)[0],
            Val::Int(w, hi) if hi <= SMALL => w,
            Val::Int(w, _) => self.ssa.push(Kind::Nat, Inst::ToNat(w)),
            Val::N(n) => {
                if let Ok(n) = u64::try_from(n)
                    && n <= SMALL
                {
                    return self.ssa.num(n);
                }
                let limbs = [n as u64, (n >> 64) as u64];
                let limbs = if limbs[1] == 0 { &limbs[..1] } else { &limbs };
                let at = self.image.natural(limbs);
                self.ssa.num(at)
            }
            Val::K(c) => {
                let c = self.consts[ix(c)];
                let ty = self.p.ctor(c.constructor()).owner;
                let at = self.fixed(c, ty)[0];
                self.ssa.num(at)
            }
            Val::Wide(i) => {
                let (op, a, b) = self.wides[ix(i)];
                let a = self.nat_word(a);
                let b = self.nat_word(b);
                self.ssa.push(Kind::Nat, Inst::Nat(op, a, b))
            }
            Val::Float(_) => {
                let w = self.low(v);
                self.ssa.push(Kind::Nat, Inst::ToNat(w))
            }
            Val::Never => self.ssa.num(0),
            v => unreachable!("{v:?} is not a number"),
        }
    }

    /// The low 64 bits of a natural.
    pub(crate) fn low(&mut self, v: Val) -> u32 {
        match v {
            Val::Int(w, _) => w,
            Val::N(n) => self.ssa.num(n as u64),
            Val::Float(w) => self.ssa.push(Kind::Raw, Inst::Bin(Bin::Canon, w, w)),
            Val::Wide(i) => {
                let (op, a, b) = self.wides[ix(i)];
                self.low_of(op, a, b).unwrap_or_else(|| {
                    let w = self.nat_word(v);
                    self.ssa.push(Kind::Raw, Inst::Low(w))
                })
            }
            _ => {
                let w = self.nat_word(v);
                if let Some(n) = self.ssa.constant(w)
                    && n <= SMALL
                {
                    return w;
                }
                self.ssa.push(Kind::Raw, Inst::Low(w))
            }
        }
    }

    fn low_of(&mut self, op: NatOp, a: Val, b: Val) -> Option<u32> {
        let bin = match op {
            NatOp::Add => Bin::Add,
            NatOp::Mul => {
                for (x, y) in [(a, b), (b, a)] {
                    if let Some(count) = self.power(y) {
                        let x = self.low(x);
                        let count = self.count(count);
                        return Some(self.bin(Bin::Shl, x, count));
                    }
                }
                Bin::Mul
            }
            NatOp::Monus if self.least(a) >= self.most(b).unwrap_or(u128::MAX) => Bin::Sub,
            NatOp::And => Bin::And,
            NatOp::Or => Bin::Or,
            NatOp::Xor => Bin::Xor,
            NatOp::Pow if matches!(a, Val::N(2)) => {
                let one = self.ssa.num(1);
                let count = self.count(b);
                return Some(self.bin(Bin::Shl, one, count));
            }
            _ => return None,
        };
        let a = self.low(a);
        let b = self.low(b);
        Some(self.bin(bin, a, b))
    }

    // A number of bits. Anything past 64 acts the same.
    fn count(&mut self, v: Val) -> u32 {
        if let Val::Int(w, _) = v {
            return w;
        }
        self.nat_word(v)
    }

    // The exponent, if the value is a power of two that isn't constant.
    fn power(&self, v: Val) -> Option<Val> {
        if let Val::Wide(i) = v
            && let (NatOp::Pow, Val::N(2), n) = self.wides[ix(i)]
        {
            return Some(n);
        }
        None
    }

    fn most(&self, v: Val) -> Option<u128> {
        match v {
            Val::Int(_, hi) => Some(hi.into()),
            Val::N(n) => Some(n),
            Val::Float(_) => Some(u64::MAX.into()),
            Val::Wide(i) => {
                let (op, a, b) = self.wides[ix(i)];
                match op {
                    NatOp::Add => self.most(a)?.checked_add(self.most(b)?),
                    NatOp::Mul => self.most(a)?.checked_mul(self.most(b)?),
                    NatOp::Monus | NatOp::Div => self.most(a),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn least(&self, v: Val) -> u128 {
        match v {
            Val::N(n) => n,
            Val::Wide(i) => match self.wides[ix(i)] {
                (NatOp::Add, a, b) => self.least(a).saturating_add(self.least(b)),
                _ => 0,
            },
            _ => 0,
        }
    }

    fn wide(&mut self, op: NatOp, a: Val, b: Val) -> Val {
        self.wides.push((op, a, b));
        Val::Wide(id(self.wides.len() - 1))
    }

    /// Apply an operation, keeping results that may need more than a word
    /// symbolic until someone asks for them.
    pub(crate) fn nat(&mut self, op: NatOp, a: Val, b: Val) -> Val {
        if let (Val::N(x), Val::N(y)) = (a, b)
            && let Some(n) = fold_nat(op, x, y)
        {
            return Val::N(n);
        }
        match op {
            NatOp::Add => match (a, b) {
                (v, Val::N(0)) | (Val::N(0), v) => return v,
                _ => {}
            },
            NatOp::Monus | NatOp::Or | NatOp::Xor if matches!(b, Val::N(0)) => return a,
            NatOp::Mul => match (a, b) {
                (v, Val::N(1)) | (Val::N(1), v) => return v,
                _ => {}
            },
            NatOp::Div => return self.divide(a, b),
            NatOp::Mod => return self.modulo(a, b),
            _ => {}
        }
        let (Some(x), Some(y)) = (self.most(a), self.most(b)) else {
            // The low bits of a number fit in a word, whatever its size.
            if op == NatOp::And {
                for (n, other) in [(a, b), (b, a)] {
                    if let Some(hi) = self.most(n)
                        && hi < WORD
                    {
                        let (x, y) = (self.low(n), self.low(other));
                        return Val::Int(self.bin(Bin::And, x, y), hi as u64);
                    }
                }
            }
            return self.wide(op, a, b);
        };
        let (bin, hi) = match op {
            NatOp::Add => (Bin::Add, x.checked_add(y)),
            NatOp::Mul => (Bin::Mul, x.checked_mul(y)),
            NatOp::Monus if y < WORD => (Bin::Monus, Some(x)),
            NatOp::And => (Bin::And, Some(x.min(y))),
            NatOp::Or => (Bin::Or, mask(x.max(y))),
            NatOp::Xor => (Bin::Xor, mask(x.max(y))),
            NatOp::Pow if matches!(a, Val::N(2)) && y < 64 => (Bin::Shl, Some(1 << y)),
            _ => return self.wide(op, a, b),
        };
        let Some(hi) = hi.filter(|&hi| hi < WORD) else {
            return self.wide(op, a, b);
        };
        let one = matches!(op, NatOp::Pow);
        let x = if one { self.ssa.num(1) } else { self.low(a) };
        let y = self.low(b);
        Val::Int(self.bin(bin, x, y), hi as u64)
    }

    fn divide(&mut self, a: Val, b: Val) -> Val {
        let most = self.most(a);
        let fits = most.filter(|&hi| hi < WORD).map(|hi| hi as u64);
        if let (Some(hi), Some(count)) = (fits, self.power(b)) {
            let x = self.low(a);
            let count = self.count(count);
            return Val::Int(self.bin(Bin::Shr, x, count), hi);
        }
        if let Val::N(d) = b {
            match d {
                0 => return Val::N(0),
                1 => return a,
                _ => {}
            }
            if most.is_some_and(|hi| hi < d) {
                return Val::N(0);
            }
            if let Some(v) = self.divide_product(a, d) {
                return v;
            }
            if let Some(hi) = fits {
                let x = self.low(a);
                let d = u64::try_from(d).unwrap();
                return Val::Int(self.divide_by(x, hi, d), hi / d);
            }
        }
        match (fits, self.most(b)) {
            (Some(hi), Some(y)) if y < WORD => {
                let (x, y) = (self.low(a), self.low(b));
                Val::Int(self.bin(Bin::Div, x, y), hi)
            }
            _ => self.wide(NatOp::Div, a, b),
        }
    }

    // The high bits of the product of two words.
    fn divide_product(&mut self, a: Val, d: u128) -> Option<Val> {
        let Val::Wide(i) = a else { return None };
        let (NatOp::Mul, x, y) = self.wides[ix(i)] else {
            return None;
        };
        let (hx, hy) = (self.most(x)?, self.most(y)?);
        let hi = hx.checked_mul(hy)? / d;
        if !d.is_power_of_two() || hx >= WORD || hy >= WORD || hi >= WORD {
            return None;
        }
        let (x, y) = (self.low(x), self.low(y));
        let high = self.bin(Bin::High, x, y);
        let bits = d.trailing_zeros();
        let word = if bits >= 64 {
            let count = self.ssa.num(u64::from(bits - 64));
            self.bin(Bin::Shr, high, count)
        } else {
            let low = self.bin(Bin::Mul, x, y);
            let (down, up) = (
                self.ssa.num(bits.into()),
                self.ssa.num(u64::from(64 - bits)),
            );
            let low = self.bin(Bin::Shr, low, down);
            let high = self.bin(Bin::Shl, high, up);
            self.bin(Bin::Or, low, high)
        };
        Some(Val::Int(word, hi as u64))
    }

    // Multiplying by a rounded reciprocal is exact below 2^63.
    fn divide_by(&mut self, x: u32, hi: u64, d: u64) -> u32 {
        if d.is_power_of_two() {
            let count = self.ssa.num(d.trailing_zeros().into());
            return self.bin(Bin::Shr, x, count);
        }
        if hi > SMALL {
            let d = self.ssa.num(d);
            return self.bin(Bin::Div, x, d);
        }
        let bits = d.ilog2();
        let scale = (1u128 << (64 + bits)).div_ceil(d.into());
        let scale = self.ssa.num(scale as u64);
        let high = self.bin(Bin::High, x, scale);
        let count = self.ssa.num(bits.into());
        self.bin(Bin::Shr, high, count)
    }

    fn modulo(&mut self, a: Val, b: Val) -> Val {
        let most = self.most(a);
        let fits = most.filter(|&hi| hi < WORD).map(|hi| hi as u64);
        if let Val::N(d) = b {
            if d == 0 || most.is_some_and(|hi| hi < d) {
                return a;
            }
            if d.is_power_of_two() && d <= WORD {
                let x = self.low(a);
                if d == WORD {
                    return Val::Int(x, u64::MAX);
                }
                let rest = self.ssa.num(d as u64 - 1);
                return Val::Int(self.bin(Bin::And, x, rest), d as u64 - 1);
            }
            if let Some(hi) = fits {
                let x = self.low(a);
                let n = u64::try_from(d).unwrap();
                let q = self.divide_by(x, hi, n);
                let d = self.ssa.num(n);
                let whole = self.bin(Bin::Mul, q, d);
                return Val::Int(self.bin(Bin::Sub, x, whole), n - 1);
            }
        }
        match (fits, self.most(b)) {
            (Some(hi), Some(y)) if y < WORD => {
                let (x, y) = (self.low(a), self.low(b));
                Val::Int(self.bin(Bin::Rem, x, y), hi)
            }
            _ => self.wide(NatOp::Mod, a, b),
        }
    }

    fn compare(&mut self, a: Val, b: Val, test: Test) -> (Option<bool>, Cond) {
        let none = Cond {
            test,
            class: Class::Word,
            a: 0,
            b: 0,
        };
        if let (Val::N(x), Val::N(y)) = (a, b) {
            let holds = if test == Test::Equal { x == y } else { x < y };
            return (Some(holds), none);
        }
        let word = |s: &Self, v| s.most(v).is_some_and(|hi| hi < WORD);
        let small = |s: &Self, v| s.most(v).is_some_and(|hi| hi <= SMALL.into());
        if word(self, a) && word(self, b) {
            let (a, b) = (self.low(a), self.low(b));
            return (None, Cond { a, b, ..none });
        }
        // A tagged pointer is above every small number.
        let class = if small(self, a) || small(self, b) {
            Class::Word
        } else {
            Class::Nat
        };
        let (a, b) = (self.nat_word(a), self.nat_word(b));
        (
            None,
            Cond {
                class,
                a,
                b,
                ..none
            },
        )
    }

    /// A call that has a value without a call.
    pub(crate) fn primitive(&mut self, f: FnId, args: barb::Range, base: usize) -> Option<Val> {
        if let Some(op) = self.facts.operation(f) {
            let [a, b] = self.p.atoms(args) else {
                return None;
            };
            let (a, b) = (self.local(*a, base).0, self.local(*b, base).0);
            return Some(self.operation(op, a, b));
        }
        if let Some(op) = self.facts.sequence_operation(f) {
            return Some(self.sequence(op, f, args, base));
        }
        if let Definition::External { symbol } = self.p.function(f).definition {
            return Some(self.host(f, self.p.name(symbol).to_owned(), args, base));
        }
        self.float(f, args, base)
    }

    fn operation(&mut self, op: Operation, a: Val, b: Val) -> Val {
        let op = match op {
            Operation::Add => NatOp::Add,
            Operation::Monus => NatOp::Monus,
            Operation::Mul => NatOp::Mul,
            Operation::Div => NatOp::Div,
            Operation::Mod => NatOp::Mod,
            Operation::And => NatOp::And,
            Operation::Or => NatOp::Or,
            Operation::Xor => NatOp::Xor,
            Operation::Pow => NatOp::Pow,
            Operation::Equals { yes, no } | Operation::LessThan { yes, no } => {
                let less = matches!(op, Operation::LessThan { .. });
                let test = if less { Test::Below } else { Test::Equal };
                let (known, cond) = self.compare(a, b, test);
                return match known {
                    Some(true) => Val::Con(yes, crate::ssa::Run::EMPTY),
                    Some(false) => Val::Con(no, crate::ssa::Run::EMPTY),
                    None => Val::Cond(cond, yes, no),
                };
            }
        };
        self.nat(op, a, b)
    }

    // The library's own routines, which hardware computes to the same bits.
    fn float(&mut self, f: FnId, args: barb::Range, base: usize) -> Option<Val> {
        let p = self.p;
        let function = p.function(f);
        if !function.in_library() {
            return None;
        }
        let name = p.name(function.name);
        if name == "F64.round_of_decimal" {
            return self.decimal(p.atoms(args), base);
        }
        let op = match name {
            "F64.add" => Bin::FAdd,
            "F64.sub" => Bin::FSub,
            "F64.mul" => Bin::FMul,
            "F64.div" => Bin::FDiv,
            "F64.sqrt" => Bin::Sqrt,
            "F64.round_of_nat" => Bin::Float,
            "U64.count_ones" => Bin::Popcnt,
            _ => return None,
        };
        let atoms = p.atoms(args);
        let a = self.local(*atoms.first()?, base).0;
        if op == Bin::Float {
            let hi = self.most(a).filter(|&hi| hi <= SMALL.into());
            hi?;
            let w = self.low(a);
            return Some(Val::Float(self.ssa.push(Kind::Raw, Inst::Bin(op, w, w))));
        }
        let x = self.operand(a);
        if op == Bin::Popcnt {
            return Some(Val::Int(self.bin(op, x, x), 64));
        }
        let y = if let Some(&b) = atoms.get(1) {
            let b = self.local(b, base).0;
            self.operand(b)
        } else {
            x
        };
        Some(Val::Float(self.ssa.push(Kind::Raw, Inst::Bin(op, x, y))))
    }

    // A literal such as `1.5`, whose digits and scale are 15 and 1.
    fn decimal(&mut self, atoms: &[barb::Atom], base: usize) -> Option<Val> {
        let &[digits, scale] = atoms else { return None };
        let (Val::N(digits), Val::N(scale)) =
            (self.local(digits, base).0, self.local(scale, base).0)
        else {
            return None;
        };
        let n: f64 = format!("{digits}e-{scale}").parse().ok()?;
        Some(Val::Float(self.ssa.num(n.to_bits())))
    }

    fn operand(&mut self, v: Val) -> u32 {
        if let Val::Float(w) = v {
            w
        } else {
            self.low(v)
        }
    }

    fn list(&mut self, (v, ty): Typed) -> (u32, u32) {
        let run = self.flatten(v, ty);
        let words = self.words(run);
        (words[0], words[1])
    }

    fn sequence(&mut self, op: SequenceOperation, f: FnId, args: barb::Range, base: usize) -> Val {
        let p = self.p;
        let atoms = p.atoms(args);
        let list = self.local(atoms[0], base);
        if op == SequenceOperation::Length {
            let (_, view) = self.list(list);
            return Val::Int(self.length(view), 0xffff_ffff);
        }
        let second = self.local(atoms[1], base);
        match op {
            SequenceOperation::Length => unreachable!("handled above"),
            SequenceOperation::Drop => {
                let (buffer, view) = self.list(list);
                let n = self.count(second.0);
                Val::Rest(buffer, view, n)
            }
            SequenceOperation::Take => {
                let (buffer, view) = self.list(list);
                let n = self.count(second.0);
                let view = self.bin(Bin::Take, view, n);
                self.words_of(&[buffer, view])
            }
            SequenceOperation::Append => self.change(ListOp::Append, list, None, second),
            SequenceOperation::Replace => {
                let x = self.local(atoms[2], base);
                let at = self.count(second.0);
                self.change(ListOp::Replace, list, Some(at), x)
            }
            SequenceOperation::Prepend | SequenceOperation::ReverseOnto => {
                let address = if op == SequenceOperation::Prepend {
                    rt::CONCAT
                } else {
                    rt::REVERSE_ONTO
                };
                let (a, b) = (self.list(list), self.list(second));
                let elem = self.element_of(p.function(f).result);
                let elem = self.ssa.num(elem);
                let run = self.ssa.run(&[a.0, a.1, b.0, b.1, elem]);
                let routine = Routine {
                    address,
                    takes: 0b0101,
                    pure: true,
                };
                let kinds = [Kind::Ptr, Kind::Raw];
                let v = self.ssa.push_many(&kinds, Inst::Host(routine, run, 2));
                self.words_of(&[v, v + 1])
            }
        }
    }

    fn element_of(&mut self, ty: barb::TypeId) -> u64 {
        match self.types.form(ty) {
            crate::types::Form::List { element, .. } => self.types.element(element).0,
            _ => unreachable!("a list"),
        }
    }

    // Routines of the system. The rest are for programs that this compiler
    // doesn't support yet.
    fn host(&mut self, f: FnId, name: String, args: barb::Range, base: usize) -> Val {
        let mut words = self.arguments(f, args, base);
        let address = match name.as_str() {
            "argument_count!" => rt::ARGUMENT_COUNT,
            "argument_byte!" => rt::ARGUMENT_BYTE,
            "exit!" => rt::HOST_EXIT,
            "write!" => rt::HOST_WRITE,
            "read!" => rt::HOST_READ,
            "size!" => rt::HOST_SIZE,
            "open!" => rt::HOST_OPEN,
            "control!" => rt::HOST_CONTROL,
            "close!" => rt::HOST_CLOSE,
            "poll!" => rt::HOST_POLL,
            "wait_readable!" => {
                words.push(self.ssa.num(1));
                words.push(self.ssa.num(u64::MAX));
                rt::HOST_POLL
            }
            // Without tasks, there is nothing to pause and nobody else to ask.
            "shared_words!" | "load!" => return Val::N(0),
            "pause_task!" => {
                let last = self.p.atoms(args).len() - 1;
                let v = self.local(self.p.atoms(args)[last], base);
                return v.0;
            }
            _ => {
                self.error = Some(format!("the host routine {name} is not supported yet"));
                return Val::Never;
            }
        };
        let mut takes = 0;
        if name == "read!" {
            takes = 0b10;
            words.push(self.ssa.num(1 << 32 | 1 << 40));
        }
        let run = self.ssa.run(&words);
        let ty = self.p.function(f).result;
        let layout = self.types.layout(ty);
        let kinds = self.types.kinds(layout).to_vec();
        let routine = Routine {
            address,
            takes,
            pure: false,
        };
        let first = self
            .ssa
            .push_many(&kinds, Inst::Host(routine, run, id(kinds.len())));
        if name == "exit!" {
            self.ssa.end(End::Stop);
            self.ssa.start(&[]);
            return Val::Never;
        }
        self.take(ty, first)
    }
}

fn fold(op: Bin, a: u64, b: u64) -> Option<u64> {
    let shift = u32::try_from(b).unwrap_or(64);
    Some(match op {
        Bin::Add => a.wrapping_add(b),
        Bin::Sub => a.wrapping_sub(b),
        Bin::Monus => a.saturating_sub(b),
        Bin::Mul => a.wrapping_mul(b),
        Bin::High => (u128::from(a) * u128::from(b) >> 64) as u64,
        Bin::And => a & b,
        Bin::Or => a | b,
        Bin::Xor => a ^ b,
        Bin::Shl => a.checked_shl(shift).unwrap_or(0),
        Bin::Shr => a.checked_shr(shift).unwrap_or(0),
        _ => return None,
    })
}

fn fold_nat(op: NatOp, a: u128, b: u128) -> Option<u128> {
    match op {
        NatOp::Add => a.checked_add(b),
        NatOp::Monus => Some(a.saturating_sub(b)),
        NatOp::Mul => a.checked_mul(b),
        NatOp::Div => Some(a.checked_div(b).unwrap_or(0)),
        NatOp::Mod => Some(a.checked_rem(b).unwrap_or(a)),
        NatOp::And => Some(a & b),
        NatOp::Or => Some(a | b),
        NatOp::Xor => Some(a ^ b),
        NatOp::Pow => a.checked_pow(u32::try_from(b).ok()?),
    }
}

/// The largest number with as many bits.
fn mask(n: u128) -> Option<u128> {
    Some(u128::MAX.checked_shr(n.leading_zeros()).unwrap_or(0))
}
