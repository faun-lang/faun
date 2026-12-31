//! Build one function at a time. The builder owns everything that is still
//! undecided. Passes and the back end read the finished [`Ssa`].
mod collect;
mod walk;

use crate::{
    check::{
        BOOL, END_RECORDS, INT, LAST, LISTS, NAT, NATS, NOTHING, NUM, NUMS, PACKED, RECORDS, SMALL,
        STRIDE, Ty, Types, U64, numerals, payload,
    },
    ssa::{Args, Bin, Block, BlockId, End, FunId, Host, Inst, Repr, Ssa, Val, fits, narrow, wide},
};
use std::iter::once;

#[derive(Debug, Default)]
pub(crate) struct Builder {
    ssa: Ssa,
    /// Decimal literals rounded directly to binary32, when the program uses it.
    pub(crate) singles: Vec<(Val, u32)>,
    /// Values whose types the checker still has to decide.
    open: Vec<(Val, Ty)>,
    /// Local constructors in value order. Fields live in the SSA operand array.
    records: Vec<Record>,
    /// Whether a record can come before one with a smaller number.
    moved: bool,
    /// Numbers that a block before theirs can pass on, in order.
    early: Vec<Val>,
    /// The most recently closed, unfiltered map. A `flat_map` can take
    /// its stores if the map itself is the result of the callback.
    pub(crate) mapped: Option<BlockId>,
    /// The last product of an index and a size, and its block.
    word: Option<(Val, u8, BlockId, Val)>,
    /// A list that an operation took, a block after it, and the list's length.
    pub(crate) taken: Option<(Val, BlockId, Val)>,
    /// A successful lookup and the bounds check for its pattern.
    pub(crate) found: Option<(Val, BlockId)>,
    /// How many records need an address.
    needed: usize,
    /// Values whose exact integer type can change an instruction.
    arithmetic: u64,
    /// Loops around the current block.
    pub(crate) loops: u32,
    /// Whether a pattern names the end of a list or something puts an item before one.
    pub(crate) splits: bool,
    /// A partial line in this function may still need to be flushed.
    pub(crate) printing: bool,
}

#[derive(Debug)]
struct Record {
    value: Val,
    fields: Args,
    block: BlockId,
    at: u32,
    needed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Resolution {
    Defer,
    Initializer,
    Final,
}

impl Resolution {
    fn decide(self, types: &mut Types, t: Ty, arithmetic: bool) -> Option<Repr> {
        let ty = types.layout(t);
        if numerals(ty) {
            match self {
                Self::Defer => return None,
                Self::Initializer => {
                    types.fix(t)?;
                }
                Self::Final => {}
            }
            return Some(Repr::of(ty - NUMS + NATS));
        }
        if types.is_never(ty) {
            return Some(Repr::NEVER);
        }
        if ty <= LAST {
            return Some(Repr::of(ty));
        }
        if !types.undecided(ty) {
            // After type checking, only calls that never return lack a type.
            return (self == Self::Final).then_some(Repr::NEVER);
        }
        // Later calls can still make arithmetic signed. Only a constant
        // initializer needs its dependencies settled immediately.
        if arithmetic {
            match self {
                Self::Defer => return None,
                Self::Initializer => {
                    types.unify(ty, NAT)?;
                }
                Self::Final => {}
            }
        }
        Some(Repr::of(NAT))
    }
}

impl Builder {
    /// Open the entry block. Its parameters follow as calls to `value`.
    pub(crate) fn begin(&mut self, constant: bool) {
        let ssa = &mut self.ssa;
        ssa.repr.clear();
        ssa.blocks.clear();
        ssa.code.clear();
        ssa.operands.clear();
        ssa.literals.clear();
        ssa.absent.clear();
        ssa.reserve(64);
        ssa.constant = constant;
        ssa.framed = false;
        self.open.clear();
        self.records.clear();
        self.singles.clear();
        self.moved = false;
        self.early.clear();
        self.mapped = None;
        self.word = None;
        self.taken = None;
        self.found = None;
        self.needed = 0;
        self.arithmetic = 0;
        self.loops = 0;
        self.splits = false;
        self.printing = false;
        self.start();
    }

    /// Take the values so far as the entry block's parameters.
    pub(crate) fn entry(&mut self) -> usize {
        let arity = self.ssa.repr.len();
        self.ssa.blocks[0].params = 0..narrow(arity);
        arity
    }

    /// Return from the last block.
    pub(crate) fn finish(&mut self, results: impl IntoIterator<Item = Val>) {
        let end = End::Return(self.arguments(results));
        let code = narrow(self.ssa.code.len());
        let block = self.current();
        block.end = end;
        block.code.end = code;
        if self.needed != 0 {
            self.emit_records();
        }
        if !self.early.is_empty() {
            self.move_numbers();
        }
        fits(self.ssa.repr.len().max(self.ssa.code.len()));
        fits(self.ssa.operands.len().max(self.ssa.literals.len()));
        fits(self.ssa.blocks.len());
    }

    /// The function, once every type is known. A queued callee can settle a
    /// type after its caller finishes.
    pub(crate) fn resolve(&mut self, types: &mut Types, mode: Resolution) -> Option<&mut Ssa> {
        self.found.is_none().then_some(())?;
        while let Some(&(v, t)) = self.open.last() {
            let slot = &mut self.ssa.repr[v.index()];
            if *slot == Repr::PENDING {
                *slot = mode.decide(types, t, self.arithmetic & v.bit() != 0)?;
            } else if numerals(slot.ty()) {
                let list = mode.decide(types, t, true)?;
                *slot = if slot.is_borrowed() {
                    list.borrowed()
                } else {
                    list
                };
            }
            self.open.pop();
        }
        self.pack(types);
        Some(&mut self.ssa)
    }

    /// Give the lists of records without pointers their own representation.
    fn pack(&mut self, types: &Types) {
        if types.widths.is_empty() {
            return;
        }
        for slot in &mut self.ssa.repr {
            let ty = slot.ty();
            if let RECORDS..=END_RECORDS = payload(ty).unwrap_or(ty)
                && let Some(n) = types.width(payload(ty).unwrap_or(ty) - STRIDE)
            {
                let list = Repr::of(PACKED + Ty::from(n));
                *slot = if slot.is_borrowed() {
                    list.borrowed()
                } else {
                    list
                };
            }
        }
    }

    pub(crate) const fn ssa(&self) -> &Ssa {
        &self.ssa
    }

    /// For passes over a finished function.
    pub(crate) const fn edit(&mut self) -> &mut Ssa {
        &mut self.ssa
    }

    #[inline]
    fn layout(&mut self, value: Val, ty: Ty) -> Repr {
        if ty > LAST {
            self.open.push((value, ty));
            // Every list is a pointer. `resolve` finds the size of the items.
            if ty >= LISTS {
                Repr::of(NUMS)
            } else {
                Repr::PENDING
            }
        } else if ty == NOTHING {
            Repr::NEVER
        } else {
            Repr::of(ty)
        }
    }

    pub(crate) fn refine(&mut self, value: Val, ty: Ty) {
        self.ssa.repr[value.index()] = self.layout(value, ty);
    }

    #[inline]
    pub(crate) fn value(&mut self, ty: Ty) -> Val {
        let value = Val::new(self.ssa.repr.len());
        let repr = self.layout(value, ty);
        self.ssa.repr.push(repr);
        value
    }

    #[inline]
    pub(crate) fn bind(&mut self, inst: Inst, ty: Ty) -> Val {
        // Calls, allocations and control flow use arguments(). A tagged
        // pattern can also read a field through an address.
        if let Inst::Field(v, _) | Inst::Store(_, _, v, _) | Inst::Replace(_, _, v, _) = inst {
            self.require(v);
        }
        let value = self.value(ty);
        let lasts = match inst {
            Inst::Literal(..) => ty <= LAST || ty >= LISTS,
            Inst::Global(_) | Inst::Host(Host::Demand, _) => {
                ty >= LISTS || ty <= LAST && Repr::of(ty).counted()
            }
            _ => false,
        };
        if lasts {
            self.ssa.repr[value.index()] = self.ssa.repr[value.index()].borrowed();
        }
        self.emit(value, inst);
        value
    }

    #[inline]
    fn emit(&mut self, value: Val, inst: Inst) {
        self.ssa.code.push((value, inst));
    }

    #[inline]
    pub(crate) fn binary(&mut self, op: Bin, a: Val, b: Val, ty: Ty) -> Val {
        let result = self.bind(Inst::Binary(op, a, b), ty);
        self.arithmetic |= a.bit() | b.bit() | result.bit();
        result
    }
    #[inline]
    pub(crate) fn int(&mut self, n: i64) -> Val {
        debug_assert!((-SMALL..SMALL).contains(&n));
        self.bind(Inst::Num(n), NUM)
    }

    pub(crate) fn fields(&self, v: Val) -> Option<Args> {
        Some(self.records[self.record_index(v)?].fields)
    }

    fn record_index(&self, v: Val) -> Option<usize> {
        self.records.binary_search_by_key(&v, |r| r.value).ok()
    }

    /// The last few instructions of this block, newest first.
    fn recent(&self) -> impl Iterator<Item = &(Val, Inst)> {
        let start = self.ssa.blocks.last().unwrap().range().start;
        self.ssa.code[start..].iter().rev().take(16)
    }

    #[inline]
    pub(crate) fn field(&mut self, base: Val, index: usize, ty: Ty) -> Val {
        if let Some(args) = self.fields(base) {
            return self.ssa.args(args)[index];
        }
        // Reuse nearby projections in the same block. A record doesn't change.
        for &(v, op) in self.recent() {
            if matches!(op, Inst::Field(x, i) if x == base && wide(i) == index) {
                return v;
            }
        }
        self.bind(Inst::Field(base, narrow(index)), ty)
    }
    pub(crate) fn read(&mut self, base: Val, index: Val, ty: Ty) -> Val {
        self.read_field(base, index, 0, ty)
    }
    pub(crate) fn read_field(&mut self, base: Val, index: Val, field: u8, ty: Ty) -> Val {
        self.bind(Inst::Read(base, index, field), ty)
    }
    pub(crate) fn store(&mut self, base: Val, index: Val, value: Val) -> Val {
        self.store_field(base, index, 0, value)
    }
    pub(crate) fn store_field(&mut self, base: Val, index: Val, field: u8, value: Val) -> Val {
        self.bind(Inst::Store(base, index, value, field), U64)
    }
    /// Write over a field of this type.
    pub(crate) fn replace_field(&mut self, place: (Val, Val, u8), value: Val, ty: Ty) {
        let (base, index, field) = place;
        let inst = if matches!(ty, INT | NAT) {
            Inst::Replace(base, index, value, field)
        } else {
            Inst::Store(base, index, value, field)
        };
        self.bind(inst, U64);
    }

    /// The index of the first word of an item that takes several.
    pub(crate) fn first_word(&mut self, at: Val, words: u8) -> Val {
        if words == 1 {
            return at;
        }
        if let Some((x, n, block, first)) = self.word
            && (x, n, block) == (at, words, self.block())
        {
            return first;
        }
        let n = i64::from(words);
        if let Some(&(v, Inst::Num(i))) = self.ssa.code.last()
            && v == at
        {
            return self.int(i * n);
        }
        // The item is in bounds, so the word index is small too.
        let n = self.int(n);
        let first = self.bind(Inst::Binary(Bin::Mul, at, n), NUM);
        self.word = Some((at, words, self.block(), first));
        first
    }

    // Only uses of the whole record need an address. Fields precede
    // their enclosing record, so nested uses always walk backwards.
    fn require(&mut self, v: Val) {
        let Some(i) = self.record_index(v) else {
            return;
        };
        let r = &mut self.records[i];
        if r.needed {
            return;
        }
        r.needed = true;
        self.needed += 1;
        if i != 0 {
            let fields = r.fields;
            self.require_args(fields);
        }
    }

    fn require_args(&mut self, args: Args) {
        for i in args.range() {
            self.require(self.ssa.operands[i]);
        }
    }

    #[inline]
    pub(crate) fn arguments(&mut self, values: impl IntoIterator<Item = Val>) -> Args {
        let args = self.ssa.arguments(values);
        if !self.records.is_empty() {
            self.require_args(args);
        }
        args
    }

    /// Reuse nearby calls like at(xs, i) in pure code, including the bounds check.
    pub(crate) fn call(&mut self, fun: usize, values: &[Val], ty: Ty, pure: bool) -> Val {
        if pure {
            for &(v, inst) in self.recent() {
                if let Inst::Call(to, args) = inst
                    && to.index() == fun
                    && self.ssa.args(args) == values
                    && self.ssa.repr[v.index()] == Repr::of(ty)
                {
                    return v;
                }
            }
        }
        let args = self.arguments(values.iter().copied());
        self.bind(Inst::Call(FunId::new(fun), args), ty)
    }
    pub(crate) fn host(&mut self, routine: Host, values: &[Val], ty: Ty) -> Val {
        if routine == Host::Concat
            && let Some(inst) = self.ssa.rejoin(values[0], values[1])
        {
            return self.bind(inst, ty);
        }
        self.splits |= routine == Host::Cons;
        self.ssa.framed |= matches!(routine, Host::Frame | Host::Enter | Host::Leave);
        let args = self.arguments(values.iter().copied());
        self.bind(Inst::Host(routine, args), ty)
    }
    /// Swap and set preserve length. Read it from the new list so the
    /// update can take the last reference to the old one.
    pub(crate) fn length(&mut self, mut list: Val) -> Val {
        let start = self.ssa.blocks.last().unwrap().range().start;
        if let Some(&(updated, Inst::Host(Host::Swap | Host::SetWord, args))) =
            self.ssa.code[start..].last()
            && self.ssa.args(args)[0] == list
        {
            list = updated;
        }
        self.bind(Inst::Length(list), U64)
    }

    /// The items of a list after the first `count`, which is at least 1.
    pub(crate) fn suffix(&mut self, list: Val, count: Val, ty: Ty) -> Val {
        self.splits = true;
        self.host(Host::Suffix, &[list, count], ty)
    }
    /// A traversal can use a part directly. Another use may still need a copy.
    /// Return the list, where the part starts, and the length of the part.
    pub(crate) fn part(&mut self, v: Val, named: bool) -> Option<(Val, Val, Val)> {
        let Inst::Host(op @ (Host::Prefix | Host::Suffix | Host::Sublist), args) =
            self.ssa.definition(v)?
        else {
            return None;
        };
        if !named && self.ssa.code.last()?.0 == v {
            self.ssa.code.pop();
        }
        let args = args.range();
        let [list, from] = [0, 1].map(|i| self.ssa.operands[args.start + i]);
        if op == Host::Prefix {
            let start = self.int(0);
            return Some((list, start, from));
        }
        let size = self.length(list);
        if op == Host::Suffix {
            return Some((list, from, self.binary(Bin::Sub, size, from, U64)));
        }
        let count = self.ssa.operands[args.start + 2];
        let start = self.least(from, size);
        let left = self.binary(Bin::Sub, size, start, U64);
        Some((list, start, self.least(count, left)))
    }

    /// A count clipped to a list's length fits in a word.
    pub(crate) fn least(&mut self, a: Val, b: Val) -> Val {
        let test = self.binary(Bin::Lt, a, b, BOOL);
        self.select(test, a, b, NUM)
    }

    /// The value of a number that the program states.
    pub(crate) fn number(&self, v: Val) -> Option<i64> {
        match self.ssa.code.iter().rev().find(|c| c.0 == v)?.1 {
            Inst::Num(n) => Some(n),
            _ => None,
        }
    }
    /// The digits of an integer literal just read, least significant first.
    pub(crate) fn digits(&self, v: Val) -> Option<&[i64]> {
        let (x, i) = self.ssa.code.last()?;
        (*x == v).then_some(())?;
        self.words(i)
    }

    fn words<'a>(&'a self, i: &'a Inst) -> Option<&'a [i64]> {
        match i {
            Inst::Num(n) => Some(std::slice::from_ref(n)),
            &Inst::Numeral(start, end) => Some(&self.ssa.literals[wide(start)..wide(end)]),
            _ => None,
        }
    }

    /// Recover an exact operand after the result outgrew an immediate.
    pub(crate) fn integer(&self, v: Val) -> Option<num_bigint::BigInt> {
        use num_bigint::{BigInt, Sign};
        let inst = &self.ssa.code.iter().rev().find(|c| c.0 == v)?.1;
        if let Inst::Num(n) = inst {
            return Some(BigInt::from(*n));
        }
        let digits = self.words(inst)?.iter().flat_map(|n| n.to_le_bytes());
        Some(BigInt::from_bytes_le(
            Sign::Plus,
            &digits.collect::<Vec<_>>(),
        ))
    }
    pub(crate) fn numeral(&mut self, digits: impl IntoIterator<Item = i64>, ty: Ty) -> Val {
        let start = narrow(self.ssa.literals.len());
        self.ssa.literals.extend(digits);
        // Its bits depend on the type.
        let v = self.bind(Inst::Numeral(start, narrow(self.ssa.literals.len())), ty);
        self.arithmetic |= v.bit();
        v
    }
    pub(crate) fn record(&mut self, fields: impl IntoIterator<Item = Val>, ty: Ty) -> Val {
        let fields = self.ssa.arguments(fields);
        let value = self.value(ty);
        self.records.push(Record {
            value,
            fields,
            block: self.block(),
            at: narrow(self.ssa.code.len()),
            needed: false,
        });
        value
    }

    // A call, jump, store or return can still need the address. Insert those
    // constructors at their definitions. Each instruction moves at most once.
    fn emit_records(&mut self) {
        let mut n = self.needed;
        self.records.retain(|r| r.needed);
        if self.moved {
            self.records.sort_by_key(|r| (r.block.index(), r.at));
        }
        let s = &mut self.ssa;
        let mut end = s.code.len();
        let mut block = s.blocks.len() - 1;
        s.code.resize(end + n, (Val::NONE, Inst::Num(0)));
        s.blocks[block].code.end += narrow(n);
        for r in self.records.iter().rev() {
            while block > r.block.index() {
                s.blocks[block].code.start += narrow(n);
                block -= 1;
                s.blocks[block].code.end += narrow(n);
            }
            let at = wide(r.at);
            s.code.copy_within(at..end, at + n);
            n -= 1;
            s.code[at + n] = (r.value, Inst::Record(r.fields));
            end = at;
        }
    }

    /// Where the next instruction and the next record go, for `move_to_arm`.
    pub(crate) const fn arm_mark(&self) -> (usize, usize) {
        (self.ssa.code.len(), self.records.len())
    }

    /// Move everything since `arm_mark` to the end of the arm before the one that
    /// starts at `no`.
    pub(crate) fn move_to_arm(&mut self, mark: (usize, usize), no: BlockId) {
        if mark == self.arm_mark() {
            return;
        }
        let (code, records) = mark;
        let arm = no.index() - 1;
        let end = wide(self.ssa.blocks[arm].code.end);
        let n = self.ssa.code.len() - code;
        self.ssa.code[end..].rotate_right(n);
        let n = narrow(n);
        self.ssa.blocks[arm].code.end += n;
        for block in &mut self.ssa.blocks[no.index()..] {
            block.code.start += n;
            block.code.end += n;
        }
        for (i, r) in self.records.iter_mut().enumerate() {
            if i >= records {
                r.at = r.at - narrow(code) + narrow(end);
                r.block = BlockId::new(arm);
            } else if r.block.index() > arm {
                r.at += n;
            }
        }
        self.moved = true;
    }

    /// A number that a block before this one can pass on.
    pub(crate) fn early(&mut self, n: i64, ty: Ty) -> Val {
        let v = self.bind(Inst::Num(n), ty);
        self.early.push(v);
        v
    }

    /// Define the early numbers at the start of the function.
    fn move_numbers(&mut self) {
        let early = |c: &&(Val, Inst)| self.early.binary_search(&c.0).is_ok();
        let old = std::mem::take(&mut self.ssa.code);
        let mut code = Vec::with_capacity(old.len());
        code.extend(old.iter().filter(early));
        for (i, block) in self.ssa.blocks.iter_mut().enumerate() {
            let start = if i == 0 { 0 } else { code.len() };
            code.extend(old[block.range()].iter().filter(|c| !early(c)));
            block.code = narrow(start)..narrow(code.len());
        }
        self.ssa.code = code;
    }

    /// The function and arguments of the call that produced a value.
    pub(crate) fn call_args(&self, v: Val) -> Option<(usize, &[Val])> {
        let &(out, Inst::Call(fun, args)) = self.ssa.code.iter().rev().find(|c| c.0 <= v)? else {
            return None;
        };
        (out == v).then(|| (fun.index(), self.ssa.args(args)))
    }

    pub(crate) fn literal(&mut self, words: impl IntoIterator<Item = i64>, ty: Ty) -> Val {
        let start = narrow(self.ssa.literals.len());
        self.ssa.literals.extend(words);
        self.bind(Inst::Literal(start, narrow(self.ssa.literals.len())), ty)
    }

    /// Repeat the literal that made a value.
    pub(crate) fn literal_again(&mut self, v: Val, ty: Ty) -> Option<Val> {
        let inst = self.ssa.code.iter().rev().find(|c| c.0 == v)?.1;
        matches!(inst, Inst::Literal(..)).then(|| self.bind(inst, ty))
    }

    pub(crate) const fn mark(&self) -> usize {
        self.ssa.code.len()
    }

    /// Turn the code since `mark` into one literal list if it is exactly
    /// the numbers in `values`.
    pub(crate) fn literals(&mut self, mark: usize, values: &[Val], ty: Ty) -> Option<Val> {
        // A record can have a value number between two literals.
        if self.records.last().is_some_and(|r| wide(r.at) > mark) {
            return None;
        }
        let ssa = &mut self.ssa;
        let start = narrow(ssa.literals.len());
        let code = &ssa.code[mark..];
        let number = |(c, x): (&(Val, Inst), &Val)| c.0 == *x && matches!(c.1, Inst::Num(_));
        if code.len() != values.len() || !code.iter().zip(values).all(number) {
            return None;
        }
        ssa.literals.extend(code.iter().filter_map(|c| match c.1 {
            Inst::Num(n) => Some(n),
            _ => None,
        }));
        ssa.code.truncate(mark);
        ssa.repr.truncate(ssa.repr.len() - values.len());
        let end = narrow(ssa.literals.len());
        Some(self.bind(Inst::Literal(start, end), ty))
    }

    /// A sum used only as a list index need not be boxed. The two natural
    /// operands fit in 63 bits each and any large sum is out of range.
    /// Scan back to each operand's first use or definition in this block.
    /// A product still checks for machine overflow.
    pub(crate) fn index(&mut self, mark: usize, index: Val) {
        let s = &mut self.ssa;
        let mark = self.records.last().map_or(mark, |r| mark.max(wide(r.at)));
        let start = mark.max(s.blocks.last().unwrap().range().start);
        let [prior @ .., (sum, Inst::Binary(Bin::Add, a, b))] = &s.code[start..] else {
            return;
        };
        if *sum != index {
            return;
        }
        s.repr[index.index()] = Repr::WORD;
        for target in [*a, *b] {
            let natural = |v: Val| s.repr[v.index()].exact() || s.repr[v.index()] == Repr::PENDING;
            for &(v, op) in prior.iter().rev() {
                if v == target
                    && let Inst::Binary(Bin::Mul, x, y) = op
                    && (natural(x) || natural(y))
                {
                    s.repr[v.index()] = Repr::WORD;
                    break;
                }
                let mut used = v == target;
                op.inputs(&s.operands, |x| used |= x == target);
                if used {
                    break;
                }
            }
        }
    }

    /// Reserve the width and product before checking the body of `flat_map`.
    pub(crate) fn flat_capacity(&mut self) {
        self.int(1);
        self.bind(Inst::Num(0), NAT);
    }

    /// A map returned immediately by a `flat_map` fills one row of the
    /// final array. Its allocation becomes the row's starting index.
    pub(crate) fn flat_row(&mut self, header: BlockId, outer: Val, row: Val) -> Option<Val> {
        let inner = self.mapped.take()?.index();
        let f = &self.ssa;
        if row <= outer
            || inner + 3 != f.blocks.len()
            || f.blocks.last()?.range().start != f.code.len()
        {
            return None;
        }
        let pre = f.blocks[inner - 1].range().end - 1;
        let (list, Inst::Host(Host::Array, args)) = f.code[pre] else {
            return None; // Mapping over an input in place.
        };
        let index = f.blocks[inner].params().next()?;
        // loop_end follows the store with the increment.
        let store = f.code.len() - 3;
        let (slot, Inst::Store(base, at, x, 0)) = f.code[store] else {
            return None;
        };
        if (list, base, at) != (row, row, index) {
            return None;
        }
        let n = self.number(f.args(args)[0])?;
        (0..SMALL).contains(&n).then_some(())?;
        let (dst, width, size) = self.resize_rows(header, n);
        self.ssa.code[pre].1 = Inst::Binary(Bin::Mul, outer, width);
        self.refine(row, U64);
        if n == 8
            && let Some(word) = self.bytes(index, x)
        {
            self.ssa.blocks.truncate(inner);
            self.ssa.code.truncate(pre + 1);
            self.bind(Inst::StoreBytes(dst, row, word), U64);
        } else {
            self.ssa.code[store].1 = Inst::Binary(Bin::Add, row, index);
            self.ssa.blocks.pop();
            self.store(dst, slot, x);
            self.start();
        }
        Some(size)
    }

    fn resize_rows(&mut self, header: BlockId, n: i64) -> (Val, Val, Val) {
        let f = &mut self.ssa;
        let before = f.blocks[header.index() - 1].range();
        let [
            ..,
            (width, w),
            (size, product),
            (dst, Inst::Host(Host::Array, args)),
        ] = &mut f.code[before]
        else {
            unreachable!()
        };
        let length = &mut f.operands[args.range().start];
        *w = Inst::Num(n);
        *product = Inst::Binary(Bin::Mul, *length, *width);
        *length = *size;
        (*dst, *width, *size)
    }

    /// The bytes of a word, from its low end to its high end.
    fn bytes(&self, index: Val, x: Val) -> Option<Val> {
        let f = &self.ssa;
        let body = f.blocks[f.blocks.len() - 2].range();
        let &[
            (eight, Inst::Num(8)),
            (bits, Inst::Binary(Bin::Mul, a, b)),
            (shifted, Inst::Binary(Bin::Shr, word, by)),
            (byte, Inst::Binary(Bin::To, from, _)),
            _,
            _,
            _,
        ] = &f.code[body]
        else {
            return None;
        };
        (([a, b] == [eight, index] || [a, b] == [index, eight])
            && (by, from, byte) == (bits, shifted, x)
            && word < index
            && f.repr[word.index()] == Repr::WORD
            && f.repr[shifted.index()] == Repr::WORD
            && f.repr[x.index()] == Repr::U8)
            .then_some(word)
    }

    /// Read each item from the private list that will receive its replacement.
    /// Other uses still name the original, so a captured list gets copied.
    pub(crate) fn map_over(&mut self, header: BlockId, source: Val, end: usize, packed: bool) {
        let before = &self.ssa.blocks[header.index() - 1];
        let (dst, inst) = &mut self.ssa.code[before.range().end - 1];
        let Inst::Host(Host::Array, args) = *inst else {
            unreachable!()
        };
        self.ssa.operands[args.range().start] = source;
        *inst = Inst::Host(Host::Private, args);
        let dst = *dst;
        let start = self.ssa.blocks[header.index()].range().end;
        for (_, inst) in &mut self.ssa.code[start..end] {
            if let Inst::Read(base, at, _) = inst {
                debug_assert_eq!(*base, source);
                if packed {
                    *base = dst;
                } else {
                    *inst = Inst::MoveItem(dst, *at);
                }
            }
        }
    }

    /// Remove a value from the end of the block before `header`.
    pub(crate) fn remove_last(&mut self, header: BlockId, v: Val) {
        let before = &mut self.ssa.blocks[header.index() - 1];
        before.code.end -= 1;
        debug_assert_eq!(self.ssa.code[wide(before.code.end)].0, v);
    }

    fn current(&mut self) -> &mut Block {
        self.ssa.blocks.last_mut().unwrap()
    }

    /// Start a block that takes no parameters.
    #[inline]
    pub(crate) fn start(&mut self) -> BlockId {
        self.open_block(0)
    }

    // The last `params` values become the parameters.
    #[inline]
    fn open_block(&mut self, params: u32) -> BlockId {
        let code = narrow(self.ssa.code.len());
        let values = narrow(self.ssa.repr.len());
        if let Some(prev) = self.ssa.blocks.last_mut() {
            prev.code.end = code;
        }
        self.ssa.blocks.push(Block {
            params: values - params..values,
            code: code..code,
            end: End::Return(Args::default()),
        });
        BlockId::new(self.ssa.blocks.len() - 1)
    }

    /// Join two arms that start at `yes` and `no`. The first arm ends where
    /// the second starts, and the test comes just before the first. Without a
    /// test, the blocks before the arms already branch to them.
    /// Return the first result. Any others follow it.
    #[inline]
    pub(crate) fn join(
        &mut self,
        test: Val,
        (yes, a): (BlockId, impl IntoIterator<Item = Val>),
        (no, b): (BlockId, impl IntoIterator<Item = Val>),
        types: impl IntoIterator<Item = Ty>,
    ) -> Val {
        let (a, b) = (self.arguments(a), self.arguments(b));
        let mut types = types.into_iter().peekable();
        if a.len() == 1
            && test != Val::NONE
            && let Some(&ty) = types.peek()
            && ty <= LAST
            && let Some(v) = self.extreme(test, yes, [a, b], ty)
        {
            return v;
        }
        let result = Val::new(self.ssa.repr.len());
        for ty in types {
            self.value(ty);
        }
        debug_assert_eq!(a.len(), self.ssa.repr.len() - result.index());
        let right = self.ssa.blocks.len() - 1;
        debug_assert_eq!(a.len(), b.len());
        let join = self.open_block(narrow(a.len()));
        if test != Val::NONE {
            self.ssa.blocks[yes.index() - 1].end = End::Branch(test, yes, no);
        }
        let left = no.index() - 1;
        self.ssa.blocks[left].end = End::Jump(join, a);
        self.ssa.blocks[right].end = End::Jump(join, b);
        result
    }

    /// Take back two arms that only choose the smaller or larger operand of the
    /// test, as in `if a < b then a else b`. Return the arithmetic that does it.
    fn extreme(&mut self, test: Val, yes: BlockId, arms: [Args; 2], ty: Ty) -> Option<Val> {
        let arms = arms.map(|args| self.ssa.args(args)[0]);
        let first = yes.index().checked_sub(1)?;
        let [block, left, right] = self.ssa.blocks.get(first..)? else {
            return None;
        };
        let end = self.ssa.code.len();
        let (v, Inst::Binary(op, x, y)) = *self.ssa.code.last()? else {
            return None;
        };
        let less = match op {
            Bin::Lt | Bin::Le => true,
            Bin::Gt | Bin::Ge => false,
            _ => return None,
        };
        let repr = Repr::of(ty);
        let fits = |v: Val| [repr, Repr::NUMERAL].contains(&self.ssa.repr[v.index()]);
        if v != test
            || test.index() + 1 != self.ssa.repr.len()
            || [&left.code, &right.code]
                .iter()
                .any(|c| wide(c.start) != end)
            || wide(block.code.end) != end
            || ![[x, y], [y, x]].contains(&arms)
            || !(repr.exact() || repr.wraps())
            || !fits(x)
            || !fits(y)
        {
            return None;
        }
        self.ssa.blocks.truncate(first + 1);
        self.ssa.code.pop();
        self.ssa.repr.pop();
        let op = if less == (arms[0] == x) {
            Bin::Min
        } else {
            Bin::Max
        };
        Some(self.binary(op, x, y, ty))
    }

    /// A conservative set of values read by the completed blocks since `first`.
    pub(crate) fn inputs_since(&self, first: BlockId) -> u64 {
        let mut used = 0;
        self.ssa
            .inputs(first.index(), self.block().index() - 1, |v| used |= v.bit());
        used
    }

    /// The block that the next instruction goes to.
    pub(crate) const fn block(&self) -> BlockId {
        BlockId::new(self.ssa.blocks.len() - 1)
    }

    /// Go on only if a test succeeds. Return the block that ends with it, for
    /// `otherwise` or `certain`.
    pub(crate) fn check(&mut self, test: Val) -> BlockId {
        let block = self.block();
        let next = self.start();
        self.ssa.blocks[block.index()].end = End::Branch(test, next, next);
        block
    }

    /// Start the block that follows any of these failed checks. Return the
    /// first block after the current one.
    pub(crate) fn otherwise(&mut self, failed: impl Iterator<Item = BlockId>) -> BlockId {
        let first = BlockId::new(self.ssa.blocks.len());
        for block in failed {
            let edge = self.start();
            let End::Branch(_, _, no) = &mut self.ssa.blocks[block.index()].end else {
                unreachable!("a check ends its block")
            };
            *no = edge;
        }
        // A block has either one branch to it or any number of jumps.
        if self.ssa.blocks.len() > first.index() + 1 {
            let next = self.start();
            for edge in &mut self.ssa.blocks[first.index()..next.index()] {
                edge.end = End::Jump(next, Args::default());
            }
        }
        first
    }

    /// Remove a check that can't fail.
    pub(crate) fn certain(&mut self, block: BlockId) {
        let ssa = &mut self.ssa;
        let block = &mut ssa.blocks[block.index()];
        let End::Branch(test, next, _) = block.end else {
            unreachable!("a check ends its block")
        };
        block.end = End::Jump(next, Args::default());
        if let Some((&(v, Inst::Binary(_, _, n)), before)) = ssa.code[block.range()].split_last()
            && v == test
        {
            let number = matches!(before.last(), Some(&(x, Inst::Num(_))) if x == n);
            block.code.end -= 1 + u32::from(number);
        }
    }

    /// End the current block by leaving with some values. A record among them
    /// needs an address only if the exit meets others.
    pub(crate) fn exit(&mut self, values: impl IntoIterator<Item = Val>) -> BlockId {
        let args = self.ssa.arguments(values);
        let block = self.block();
        self.ssa.blocks[block.index()].end = End::Jump(block, args);
        block
    }

    /// Pass another value from an exit.
    pub(crate) fn exit_with(&mut self, exit: BlockId, value: Val) {
        let End::Jump(_, args) = self.ssa.blocks[exit.index()].end else {
            unreachable!("an exit ends its block")
        };
        let args = self.ssa.args(args).to_vec();
        self.ssa.blocks[exit.index()].end =
            End::Jump(exit, self.ssa.arguments(args.into_iter().chain([value])));
    }

    /// Start the block where these exits meet. Return its first parameter.
    pub(crate) fn meet(&mut self, exits: &[BlockId], types: impl IntoIterator<Item = Ty>) -> Val {
        let result = Val::new(self.ssa.repr.len());
        for ty in types {
            self.value(ty);
        }
        let join = self.open_block(narrow(self.ssa.repr.len() - result.index()));
        for exit in exits {
            let End::Jump(to, args) = &mut self.ssa.blocks[exit.index()].end else {
                unreachable!("an exit ends its block")
            };
            *to = join;
            let args = *args;
            self.require_args(args);
        }
        result
    }

    // A freshly constructed fallback only needs an address on a miss.
    pub(crate) fn sink_record(&mut self, value: Val) {
        let block = self.block();
        if let Some(r) = self.records.last_mut()
            && r.value == value
            && r.block.index() + 1 == block.index()
            && wide(r.at) + 1 == self.ssa.code.len()
        {
            r.block = block;
            r.at += 1;
        }
    }

    pub(crate) fn select(&mut self, test: Val, yes: Val, no: Val, ty: Ty) -> Val {
        self.branch(test, ty, |_, take| if take { yes } else { no })
    }

    pub(crate) fn branch(
        &mut self,
        test: Val,
        ty: Ty,
        mut arm: impl FnMut(&mut Self, bool) -> Val,
    ) -> Val {
        let yes = self.start();
        let a = arm(self, true);
        let no = self.start();
        let b = arm(self, false);
        self.join(test, (yes, [a]), (no, [b]), [ty])
    }

    /// Loop while the index is below `bound`. Return the header and the
    /// index. The carried values follow the index.
    pub(crate) fn loop_start(
        &mut self,
        bound: Val,
        zero: Val,
        carried: impl IntoIterator<Item = (Val, Ty)> + Clone,
    ) -> (BlockId, Val) {
        self.loops += 1;
        let args = self.arguments(once(zero).chain(carried.clone().into_iter().map(|c| c.0)));
        self.current().end = End::Jump(BlockId::new(self.ssa.blocks.len()), args);
        let index = self.value(U64);
        for (_, ty) in carried {
            self.value(ty);
        }
        let header = self.open_block(narrow(args.len()));
        let test = self.binary(Bin::Lt, index, bound, BOOL);
        let body = self.start();
        // The end of the loop sets the exit.
        self.ssa.blocks[header.index()].end = End::Branch(test, body, header);
        (header, index)
    }

    /// In n.times(seed, |s| s + term), a pure term independent of s
    /// need only run once. Keep the entry test in case n is zero.
    pub(crate) fn repeat_sum(
        &mut self,
        header: BlockId,
        n: Val,
        state: Val,
        result: Val,
    ) -> Option<Val> {
        let End::Branch(test, body, _) = self.ssa.blocks[header.index()].end else {
            return None;
        };
        if self.block() != body {
            return None;
        }
        let start = self.current().range().start;
        let (&(v, Inst::Binary(Bin::Add, a, b)), before) = self.ssa.code[start..].split_last()?
        else {
            return None;
        };
        let term = if a == state {
            b
        } else if b == state {
            a
        } else {
            return None;
        };
        if v != result || term == state {
            return None;
        }
        for &(_, inst) in before {
            let mut varies = false;
            inst.inputs(&self.ssa.operands, |x| varies |= x == state);
            if varies {
                return None;
            }
        }
        self.ssa.code.last_mut()?.1 = Inst::Binary(Bin::Mul, n, term);
        let total = self.binary(Bin::Add, state, result, NAT);
        let empty = self.start();
        self.loops -= 1;
        Some(self.join(test, (body, [total]), (empty, [state]), [NAT]))
    }

    pub(crate) fn loop_end(
        &mut self,
        header: BlockId,
        index: Val,
        carried: impl IntoIterator<Item = Val>,
    ) {
        let one = self.int(1);
        let next = self.binary(Bin::Add, index, one, U64);
        self.loop_jump(header, next, carried);
    }

    pub(crate) fn loop_jump(
        &mut self,
        header: BlockId,
        next: Val,
        carried: impl IntoIterator<Item = Val>,
    ) {
        let args = self.arguments(once(next).chain(carried));
        self.current().end = End::Jump(header, args);
        let done = self.start();
        let End::Branch(_, _, exit) = &mut self.ssa.blocks[header.index()].end else {
            unreachable!()
        };
        *exit = done;
        self.loops -= 1;
    }
}
