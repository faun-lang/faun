//! Build one function at a time. The builder owns everything that is still
//! undecided. Passes and the back end read the finished [`Ssa`].
mod owned;
mod walk;

use crate::{
    check::{BOOL, LAST, NAT, NUM, SMALL, Ty, Types, U64, numerals, scalar},
    front::Data,
    ssa::{Args, Bin, Block, BlockId, End, FunId, Host, Inst, Repr, Ssa, Val, fits, narrow, wide},
};
use std::iter::once;

#[derive(Debug, Default)]
pub(crate) struct Builder {
    ssa: Ssa,
    /// Values whose types the checker still has to decide.
    open: Vec<(Val, Ty)>,
    /// Local constructors in value order. Fields live in the SSA operand array.
    records: Vec<Record>,
    /// How many of them need an address.
    needed: usize,
    /// Values whose exact integer type can change an instruction.
    arithmetic: u64,
    edits: owned::Edits,
    /// Whether the program has a recursive type.
    pub(crate) trees: bool,
    /// Loops around the current block.
    pub(crate) loops: u32,
    /// Whether a pattern names the end of a list.
    pub(crate) suffixes: bool,
}

#[derive(Debug)]
struct Record {
    value: Val,
    fields: Args,
    block: BlockId,
    at: u32,
    mask: i64,
    needed: bool,
    /// One bit per field that a later use reads back from the record.
    reads: u16,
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
        ssa.sources.clear();
        ssa.operands.clear();
        ssa.literals.clear();
        ssa.constant = constant;
        self.open.clear();
        self.records.clear();
        self.needed = 0;
        self.arithmetic = 0;
        self.loops = 0;
        self.suffixes = false;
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
        fits(self.ssa.repr.len().max(self.ssa.code.len()));
        fits(self.ssa.operands.len().max(self.ssa.literals.len()));
        fits(self.ssa.blocks.len());
    }

    /// The function, once every type is known. A queued callee can settle a
    /// type after its caller finishes. Recursive values get reference counts.
    pub(crate) fn resolve(&mut self, types: &mut Types, mode: Resolution) -> Option<&mut Ssa> {
        while let Some(&(v, t)) = self.open.last() {
            let slot = &mut self.ssa.repr[v.index()];
            if *slot == Repr::PENDING {
                *slot = mode.decide(types, t, self.arithmetic & v.bit() != 0)?;
            } else if numerals(slot.ty()) {
                let item = mode.decide(types, t, true)?;
                *slot = Repr::of(slot.ty() - NUM + item.ty());
            }
            self.open.pop();
        }
        if self.trees {
            owned::insert(&mut self.ssa, &mut self.edits);
        }
        Some(&mut self.ssa)
    }

    pub(crate) const fn ssa(&self) -> &Ssa {
        &self.ssa
    }

    /// For passes over a finished function.
    pub(crate) const fn edit(&mut self) -> &mut Ssa {
        &mut self.ssa
    }

    /// The type of the numerals in a list decides their size.
    pub(crate) fn list(&mut self, value: Val, item: Ty) {
        if numerals(self.ssa.repr[value.index()].ty()) {
            self.open.push((value, item));
        }
    }

    /// A field that is read back from a record has the items stored there.
    pub(crate) fn list_reads(&mut self) {
        for r in self.records.iter().filter(|r| r.reads != 0) {
            for (n, i) in r.fields.pointers(r.mask).enumerate() {
                let (read, x) = (r.value + (n + 1), self.ssa.args(r.fields)[i]);
                if r.reads >> i & 1 != 0
                    && numerals(self.ssa.repr[read.index()].ty())
                    && let Some(&(_, item)) = self.open.iter().find(|o| o.0 == x)
                {
                    self.open.push((read, item));
                }
            }
        }
    }

    #[inline]
    fn layout(&mut self, value: Val, ty: Ty) -> Repr {
        if ty > LAST {
            self.open.push((value, ty));
            Repr::PENDING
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
        if let Inst::Field(v, _) | Inst::Store(_, _, v) = inst {
            self.require(v);
        }
        let value = self.value(ty);
        self.emit(value, inst);
        value
    }

    #[inline]
    fn emit(&mut self, value: Val, inst: Inst) {
        let s = &mut self.ssa;
        if match inst {
            Inst::Call(..) | Inst::Literal(..) => true,
            Inst::Field(..) | Inst::Read(..) | Inst::Global(_) | Inst::Num(_) => {
                !scalar(s.repr[value.index()].ty())
            }
            _ => false,
        } {
            s.sources.push(narrow(s.code.len()));
        }
        s.code.push((value, inst));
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

    #[inline]
    pub(crate) fn field(&mut self, base: Val, index: usize, ty: Ty) -> Val {
        if let Some(args) = self.fields(base) {
            return self.ssa.args(args)[index];
        }
        // Reuse nearby projections in the same block. A record doesn't change.
        let start = self.ssa.blocks.last().unwrap().range().start;
        for &(v, op) in self.ssa.code[start..].iter().rev().take(16) {
            if matches!(op, Inst::Field(x, i) if x == base && wide(i) == index) {
                return v;
            }
        }
        self.bind(Inst::Field(base, narrow(index)), ty)
    }
    pub(crate) fn read(&mut self, base: Val, index: Val, ty: Ty) -> Val {
        self.bind(Inst::Read(base, index), ty)
    }
    pub(crate) fn store(&mut self, base: Val, index: Val, value: Val) -> Val {
        self.bind(Inst::Store(base, index, value), U64)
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
        if r.mask != 0 {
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
    fn arguments(&mut self, values: impl IntoIterator<Item = Val>) -> Args {
        let args = self.ssa.arguments(values);
        if !self.records.is_empty() {
            self.require_args(args);
        }
        args
    }

    pub(crate) fn call(&mut self, fun: usize, values: &[Val], ty: Ty) -> Val {
        let args = self.arguments(values.iter().copied());
        self.bind(Inst::Call(FunId::new(fun), args), ty)
    }
    pub(crate) fn host(&mut self, routine: Host, values: &[Val], ty: Ty) -> Val {
        let args = self.arguments(values.iter().copied());
        self.bind(Inst::Host(routine, args), ty)
    }
    /// The items of a list after the first `count`, which is at least 1.
    pub(crate) fn suffix(&mut self, list: Val, count: Val, ty: Ty) -> Val {
        self.suffixes = true;
        self.host(Host::Suffix, &[list, count], ty)
    }
    pub(crate) fn checkpoint(&mut self) -> Val {
        self.host(Host::Checkpoint, &[], U64)
    }

    /// Call another routine before a loop than the one that saves a checkpoint.
    pub(crate) fn start_with(&mut self, mark: Val, routine: Host) {
        let mut code = self.ssa.code.iter_mut().rev();
        if let Some((_, inst)) = code.find(|c| c.0 == mark) {
            *inst = Inst::Host(routine, Args::default());
        }
    }

    /// The value of a number that the program states.
    pub(crate) fn number(&self, v: Val) -> Option<i64> {
        match self.ssa.code.iter().rev().find(|c| c.0 == v)?.1 {
            Inst::Num(n) => Some(n),
            _ => None,
        }
    }
    /// The low digit of a large numeral.
    pub(crate) fn low_digit(&self, v: Val) -> Option<i64> {
        match self.ssa.code.last()? {
            &(x, Inst::Numeral(start, _)) if x == v => Some(self.ssa.literals[wide(start)]),
            _ => None,
        }
    }
    pub(crate) fn numeral(&mut self, digits: impl IntoIterator<Item = i64>, ty: Ty) -> Val {
        let start = narrow(self.ssa.literals.len());
        self.ssa.literals.extend(digits);
        // Its bits depend on the type.
        let v = self.bind(Inst::Numeral(start, narrow(self.ssa.literals.len())), ty);
        self.arithmetic |= v.bit();
        v
    }
    pub(crate) fn record(
        &mut self,
        fields: impl IntoIterator<Item = Val>,
        mask: i64,
        ty: Ty,
    ) -> Val {
        let fields = self.ssa.arguments(fields);
        let value = self.value(ty);
        // Number potential reads of the record's pointers here, before
        // the parameters of any following loop. Only used reads get code.
        if mask != 0 && !self.trees {
            for _ in fields.pointers(mask) {
                self.ssa.repr.push(Repr::WORD);
            }
        }
        self.records.push(Record {
            value,
            fields,
            block: self.block(),
            at: narrow(self.ssa.code.len()),
            mask,
            needed: false,
            reads: 0,
        });
        value
    }

    /// After `next = {clauses, *solver}`, use `next.clauses` for `clauses`.
    /// The update can then take the list when it is the last use of `next`.
    /// Start with the last constructor so each still has its original operands
    /// when we look for later uses of them.
    fn read_fields(&mut self) -> usize {
        let s = &mut self.ssa;
        let mut count = 0;
        let mut end = self.records.len();
        for (i, b) in s.blocks.iter().enumerate().rev() {
            let mut value = |x, rs: &mut [Record], args: &[Val]| {
                field_read(x, rs, args, &mut s.repr, &s.blocks[..=i], &mut count)
            };
            if let End::Jump(_, a) | End::Return(a) = b.end {
                rename_args(a, &mut s.operands, &mut self.records[..end], &mut value);
            }
            for j in (b.range().start..=b.range().end).rev() {
                while end > 0
                    && self.records[end - 1].block.index() == i
                    && wide(self.records[end - 1].at) == j
                {
                    end -= 1;
                    let fields = self.records[end].fields;
                    let prior = &mut self.records[..end];
                    rename_args(fields, &mut s.operands, prior, &mut value);
                }
                if end == 0 {
                    return count;
                }
                if j > b.range().start {
                    let inst = &mut s.code[j - 1].1;
                    let prior = &mut self.records[..end];
                    if let Some(a) = inst.args() {
                        rename_args(*a, &mut s.operands, prior, &mut value);
                    } else {
                        inst.rename(|x| value(x, prior, &s.operands));
                    }
                }
            }
        }
        count
    }

    // A call, jump, store or return can still need the address. Insert those
    // constructors at their definitions. Each instruction moves at most once.
    fn emit_records(&mut self) {
        let mut n = self.needed;
        self.records.retain(|r| r.needed);
        if !self.trees && self.records.iter().any(|r| r.mask != 0) {
            n += self.read_fields();
        }
        let s = &mut self.ssa;
        let mut end = s.code.len();
        let mut sources = s.sources.len();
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
            while sources > 0 && s.sources[sources - 1] >= r.at {
                sources -= 1;
                s.sources[sources] += narrow(n);
            }
            s.code.copy_within(at..end, at + n);
            n -= 1 + wide(r.reads.count_ones());
            let mask = narrow(s.literals.len());
            s.literals.push(r.mask);
            s.code[at + n] = (r.value, Inst::Record(r.fields, mask));
            let mut next = at + n + 1;
            for (j, i) in r.fields.pointers(r.mask).enumerate() {
                if r.reads >> i & 1 != 0 {
                    s.sources.push(narrow(next));
                    s.code[next] = (r.value + (j + 1), Inst::Field(r.value, narrow(i)));
                    next += 1;
                }
            }
            end = at;
        }
    }

    pub(crate) fn alloc(&mut self, fields: &[Val], mask: u8, ty: Ty) -> Val {
        let args = self.arguments(fields.iter().copied());
        self.bind(Inst::Alloc(args, mask), ty)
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

    /// Read a node's fields, then give up its reference.
    pub(crate) fn unpack(&mut self, data: Data<'_>) {
        let node = Val::new(0);
        for index in 0..usize::from(data.fields) {
            self.field(node, index, data.field(index));
        }
        self.ssa.code.push((Val::NONE, Inst::Recycle(node)));
    }

    pub(crate) const fn mark(&self) -> usize {
        self.ssa.code.len()
    }

    /// Turn the code since `mark` into one literal list if it is exactly
    /// the numbers in `values`.
    pub(crate) fn pack(&mut self, mark: usize, values: &[Val], ty: Ty) -> Option<Val> {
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
        while ssa.sources.last().is_some_and(|&i| wide(i) >= mark) {
            ssa.sources.pop();
        }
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
        let result = Val::new(self.ssa.repr.len());
        for ty in types {
            self.value(ty);
        }
        debug_assert_eq!(a.len(), self.ssa.repr.len() - result.index());
        self.join_args(test, (yes, a), (no, b));
        result
    }

    pub(crate) fn join_record(
        &mut self,
        test: Val,
        (yes, a): (BlockId, Args),
        (no, b): (BlockId, Args),
        types: impl IntoIterator<Item = Ty>,
        ty: Ty,
    ) -> Val {
        let mut result = [Val::NONE; 14];
        let mut left = result;
        let mut right = result;
        let mut count = 0;
        for (i, t) in types.into_iter().enumerate() {
            let x = self.ssa.args(a)[i];
            let y = self.ssa.args(b)[i];
            result[i] = if x == y {
                x
            } else {
                left[count] = x;
                right[count] = y;
                count += 1;
                self.value(t)
            };
        }
        let width = a.len();
        let mut changed = |args, values: &[Val]| {
            if count == width {
                args
            } else {
                self.ssa.arguments(values[..count].iter().copied())
            }
        };
        let (a, b) = (changed(a, &left), changed(b, &right));
        self.join_args(test, (yes, a), (no, b));
        self.record(result[..width].iter().copied(), 0, ty)
    }

    fn join_args(&mut self, test: Val, (yes, a): (BlockId, Args), (no, b): (BlockId, Args)) {
        let right = self.ssa.blocks.len() - 1;
        debug_assert_eq!(a.len(), b.len());
        let join = self.open_block(narrow(a.len()));
        if test != Val::NONE {
            self.ssa.blocks[yes.index() - 1].end = End::Branch(test, yes, no);
        }
        let left = no.index() - 1;
        self.ssa.blocks[left].end = End::Jump(join, a);
        self.ssa.blocks[right].end = End::Jump(join, b);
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

    /// End the current block by leaving with some values.
    pub(crate) fn exit(&mut self, values: impl IntoIterator<Item = Val>) -> BlockId {
        let args = self.arguments(values);
        let block = self.block();
        self.ssa.blocks[block.index()].end = End::Jump(block, args);
        block
    }

    /// Start the block where these exits meet. Return its first parameter.
    pub(crate) fn meet(&mut self, exits: &[BlockId], types: impl IntoIterator<Item = Ty>) -> Val {
        let result = Val::new(self.ssa.repr.len());
        for ty in types {
            self.value(ty);
        }
        let join = self.open_block(narrow(self.ssa.repr.len() - result.index()));
        for exit in exits {
            let End::Jump(to, _) = &mut self.ssa.blocks[exit.index()].end else {
                unreachable!("an exit ends its block")
            };
            *to = join;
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

/// The most recent record that still has `x` on every path to this block.
fn field_read(
    x: Val,
    records: &mut [Record],
    operands: &[Val],
    repr: &mut [Repr],
    blocks: &[Block],
    count: &mut usize,
) -> Val {
    let i = blocks.len() - 1;
    if x == Val::NONE || repr[x.index()] == Repr::PENDING {
        return x;
    }
    for r in records.iter_mut().rev().filter(|r| r.mask != 0) {
        let fields = &operands[r.fields.range()];
        let mut pointers = r.fields.pointers(r.mask).enumerate();
        if let Some((n, slot)) = pointers.find(|&(_, slot)| fields[slot] == x)
            && (r.block.index() == i || !bypass(blocks, r.block.index(), i))
        {
            let read = r.value + (n + 1);
            if r.reads >> slot & 1 == 0 {
                r.reads |= 1 << slot;
                *count += 1;
                repr[read.index()] = repr[x.index()];
            }
            return read;
        }
    }
    x
}

fn rename_args(
    args: Args,
    operands: &mut [Val],
    records: &mut [Record],
    value: &mut impl FnMut(Val, &mut [Record], &[Val]) -> Val,
) {
    for i in args.range() {
        operands[i] = value(operands[i], records, operands);
    }
}

/// A jump from before the constructor can skip it.
fn bypass(blocks: &[Block], start: usize, end: usize) -> bool {
    let skips = |to: BlockId| start < to.index() && to.index() <= end;
    blocks[..start].iter().any(|b| match b.end {
        End::Jump(to, _) => skips(to),
        End::Branch(_, a, b) => skips(a) || skips(b),
        End::Return(_) => false,
    })
}
