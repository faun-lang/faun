//! Write the code of each function. Each value has a local of its own, except that a
//! constant is written where it's used.
use crate::encode::{
    ADD, BR, BR_IF, Body, CALL, CONST_DOUBLE, DROP, F64, FLOOR, FROM_BITS, GLOBAL_GET, GLOBAL_SET,
    I64, IF, IS_ZERO_32, LESS, LOAD, LOAD_DOUBLE, RETURN, RETURN_CALL, ROTATE_32, SECOND, STACK,
    SUB, TO_BITS, UNREACHABLE, WRAP,
};
use crate::flow::Flow;
use crate::helpers::Helper;
use crate::runtime::{Callee, GLOBALS};
use faun_tiny::Emitter;
use faun_tiny::range::{Range, Tested};
use faun_tiny::ssa::{
    Args, Bin, BlockId, Constants, End, FunId, Host, Inst, Repr, Ssa, Tagged, Val, narrow,
    returned_call, wide,
};
use std::iter::Peekable;

/// Each place where `split_prefix` gives a list needs this much memory on the stack.
const SPLIT: i64 = 72;
/// The least address that a function can use for that.
const STACK_END: i64 = crate::module::STACK_END + 4096;

#[derive(Clone, Copy)]
pub(crate) struct Value {
    ty: Repr,
    pub(crate) range: Range,
    /// What the value is, if it's a constant.
    pub(crate) known: Option<i64>,
    uses: u32,
    /// The number of its local plus one, or 0.
    local: u32,
}

/// Where the code of a function is, and its type.
#[derive(Default, Clone)]
pub(crate) struct Function {
    pub(crate) code: std::ops::Range<u32>,
    pub(crate) calls: std::ops::Range<u32>,
    /// The types of its parameters in `Code::types`, and those of its locals after them.
    pub(crate) params: std::ops::Range<u32>,
    pub(crate) locals: std::ops::Range<u32>,
    /// How many words it returns, as its own code or a caller says.
    pub(crate) results: u32,
}

#[derive(Default)]
pub(crate) struct Code {
    pub(crate) helpers: &'static [Helper],
    pub(crate) body: Body,
    flow: Flow,
    /// Every function by its number, and the order in which they arrived.
    pub(crate) functions: Vec<Function>,
    pub(crate) order: Vec<FunId>,
    pub(crate) constants: Vec<FunId>,
    pub(crate) types: Vec<u8>,
    pub(crate) data: Vec<u8>,
    /// The system calls that the program makes, as a bit for each number.
    pub(crate) system: u32,
    pub(crate) tagged: Tagged,
    pub(crate) values: Vec<Value>,
    /// Where the types of this function's locals start, and its parameters.
    locals: usize,
    arity: usize,
    /// Bounds that hold here, with the wider ones that they replace.
    open: Vec<(Tested, Range)>,
    /// The local, plus one, that the last `set` made. Nothing has read it if that is also
    /// the last code.
    new: u32,
    /// The memory on the stack: its local, its size and how much is used.
    frame: (u32, i64, i64),
    pub(crate) image: Vec<u8>,
}

impl Emitter for Code {
    fn function(&mut self, id: FunId, f: &Ssa) {
        self.order.push(id);
        if f.constant {
            self.constants.push(id);
        }
        self.reserve(id);
        let start = [self.types.len(), self.body.out.len(), self.body.calls.len()].map(narrow);
        self.arity = f.arity();
        let params = f.repr[..f.arity()].iter().map(|&ty| local_type(ty));
        self.types.extend(params);
        self.locals = self.types.len();
        self.prepare(f);
        self.blocks(id, f);
        let end = [self.types.len(), self.body.out.len(), self.body.calls.len()].map(narrow);
        let locals = narrow(self.locals);
        let function = &mut self.functions[id.index()];
        function.params = start[0]..locals;
        function.locals = locals..end[0];
        function.code = start[1]..end[1];
        function.calls = start[2]..end[2];
    }

    fn tagged(&mut self, types: &Tagged) {
        self.tagged = *types;
    }

    fn finish(&mut self) -> &[u8] {
        self.link()
    }
}

fn local_type(ty: Repr) -> u8 {
    if ty.float() { F64 } else { I64 }
}

/// Whether nothing else happens when the result isn't needed.
fn removable(inst: Inst) -> bool {
    !matches!(
        inst,
        Inst::Store(..)
            | Inst::StoreBytes(..)
            | Inst::Replace(..)
            | Inst::Call(..)
            | Inst::Effect(..)
            | Inst::ReleaseRest(..)
            | Inst::Renew(..)
            | Inst::TakeField(..)
            | Inst::TakeItem(..)
            | Inst::Vacate(..)
            | Inst::Result(_)
    ) && !matches!(inst, Inst::Host(op, _) if op != Host::Demand)
}

/// The call to this function at the end of a block, whose results it returns.
fn again(id: FunId, f: &Ssa, block: usize) -> Option<(usize, Args)> {
    let (at, inst) = last_call(f, block)?;
    match inst {
        Inst::Call(to, args) if to == id => Some((at, args)),
        _ => None,
    }
}

/// Whether a block only returns its parameters. Those that jump to it do that instead.
fn is_exit(f: &Ssa, block: usize) -> bool {
    let block = &f.blocks[block];
    matches!(block.end, End::Return(_)) && block.params().next().is_some() && f.forwards(block)
}

/// What the function returns at the end of a block.
fn returned(f: &Ssa, block: usize) -> Option<&[Val]> {
    match f.blocks[block].end {
        End::Return(results) => Some(f.args(results)),
        End::Jump(to, args) if is_exit(f, to.index()) => Some(f.args(args)),
        _ => None,
    }
}

/// A call at the end of a block whose results the function returns.
fn last_call(f: &Ssa, block: usize) -> Option<(usize, Inst)> {
    let code = &f.code[f.blocks[block].range()];
    let at = returned_call(code, returned(f, block)?)?;
    let (v, inst) = code[at];
    let returns = matches!(inst, Inst::Call(..)) && f.repr[v.index()] != Repr::NEVER;
    returns.then_some((at, inst))
}

impl Code {
    pub(crate) fn new(helpers: &'static [Helper], source: usize) -> Self {
        let mut code = Self {
            helpers,
            ..Self::default()
        };
        code.body.out.reserve(1024 + 4 * source);
        code
    }

    fn reserve(&mut self, id: FunId) {
        if self.functions.len() <= id.index() {
            self.functions.resize(id.index() + 1, Function::default());
        }
    }

    /// Count the uses of each value and find the blocks.
    fn prepare(&mut self, f: &Ssa) {
        self.values.clear();
        let values = f.repr.iter().zip(&f.ranges).enumerate();
        self.values.extend(values.map(|(i, (ty, &range))| Value {
            ty: ty.unborrowed(),
            range,
            known: None,
            uses: 0,
            local: if i < f.arity() { narrow(i + 1) } else { 0 },
        }));
        self.open.clear();
        self.frame = (0, 0, 0);
        self.flow.begin(f.blocks.len());
        for (i, block) in f.blocks.iter().enumerate().rev() {
            self.count_end(f, i);
            for &(v, inst) in f.code[block.range()].iter().rev() {
                if let Inst::Num(n) = inst {
                    self.values[v.index()].known = Some(n);
                } else if !removable(inst) || self.values[v.index()].uses != 0 {
                    let uses = self.reads(f, inst);
                    inst.inputs(&f.operands, |x| self.values[x.index()].uses += uses);
                }
                if matches!(inst, Inst::Host(Host::SplitPrefix, _)) {
                    self.frame.1 += SPLIT;
                }
            }
        }
        self.flow.arrange();
    }

    /// How often the code for an instruction reads its inputs. It tests a number after it
    /// writes that.
    fn reads(&self, f: &Ssa, inst: Inst) -> u32 {
        let mut large = matches!(inst, Inst::Replace(..));
        if matches!(inst, Inst::Store(..) | Inst::Record(_) | Inst::Refill(..)) {
            inst.inputs(&f.operands, |x| large |= !self.small(x));
        }
        1 + u32::from(large)
    }

    fn count_end(&mut self, f: &Ssa, i: usize) {
        match f.blocks[i].end {
            End::Return(args) => {
                let args = f.args(args).iter();
                args.for_each(|x| self.values[x.index()].uses += 1);
            }
            End::Branch(v, yes, no) => {
                self.values[v.index()].uses += 1;
                for to in [yes, no].map(BlockId::index) {
                    if to != i + 1 {
                        self.flow.jump(i, to);
                    }
                }
            }
            End::Jump(to, args) => {
                if to.index() != i + 1 && !is_exit(f, to.index()) {
                    self.flow.jump(i, to.index());
                }
                // The code above hasn't been counted yet.
                let all = to.index() <= i;
                for (p, x) in f.blocks[to.index()].params().zip(f.args(args)) {
                    if all || self.values[p.index()].uses != 0 {
                        self.values[x.index()].uses += 1;
                    }
                }
            }
        }
    }

    fn blocks(&mut self, id: FunId, f: &Ssa) {
        self.enter_frame();
        if (0..f.blocks.len()).any(|i| again(id, f, i).is_some()) {
            self.flow.repeat(&mut self.body.out);
        }
        let mut tested = f.tested.iter().peekable();
        for (i, block) in f.blocks.iter().enumerate() {
            self.flow.arrive(i, &mut self.body.out);
            if is_exit(f, i) {
                continue;
            }
            if f.unreached(i) {
                self.body.op(UNREACHABLE);
                continue;
            }
            self.bound(narrow(i), &mut tested);
            let code = &f.code[block.range()];
            let call = last_call(f, i);
            for at in 0..call.map_or(code.len(), |c| c.0) {
                self.instruction(f, i, code, at);
            }
            if let Some((_, inst)) = call {
                self.tail_call(id, f, inst, returned(f, i).unwrap().len());
            } else {
                self.end(id, f, i);
            }
        }
        let open = self.flow.finish(&mut self.body.out);
        let last = f.blocks.len() - 1;
        if open || is_exit(f, last) || !matches!(f.blocks[last].end, End::Return(_)) {
            self.body.op(UNREACHABLE);
        }
    }

    /// Use the bounds that tests give to values in a block.
    fn bound<'a>(&mut self, here: u32, tested: &mut Peekable<impl Iterator<Item = &'a Tested>>) {
        while let Some((t, range)) = self.open.pop_if(|t| here >= t.0.blocks.end) {
            self.values[t.v.index()].range = range;
        }
        while let Some(t) = tested.next_if(|t| t.blocks.start <= here) {
            if here < t.blocks.end {
                let range = &mut self.values[t.v.index()].range;
                let wider = std::mem::replace(range, t.range);
                self.open.push((t.clone(), wider));
            }
        }
    }

    fn end(&mut self, id: FunId, f: &Ssa, i: usize) {
        if let Some(results) = returned(f, i) {
            self.functions[id.index()].results = narrow(results.len());
            for &v in results {
                self.push_word(v);
            }
            self.leave_frame();
            return self.body.op(RETURN);
        }
        match f.blocks[i].end {
            End::Return(_) => unreachable!(),
            End::Branch(v, yes, no) => {
                self.push(v);
                self.body.answer();
                let (yes, no) = (yes.index(), no.index());
                let (first, second) = if yes == i + 1 {
                    self.body.op(IS_ZERO_32);
                    (no, yes)
                } else {
                    (yes, no)
                };
                self.body.with(BR_IF, self.flow.depth(i, first));
                if second != i + 1 {
                    self.body.with(BR, self.flow.depth(i, second));
                }
            }
            End::Jump(to, args) => {
                self.pass(f.blocks[to.index()].params(), f.args(args));
                if to.index() != i + 1 {
                    self.body.with(BR, self.flow.depth(i, to.index()));
                }
            }
        }
    }

    /// Give parameters their next values, as if all changed at once.
    fn pass(&mut self, params: impl Iterator<Item = Val>, args: &[Val]) {
        let moves = params.zip(args.iter().copied());
        let mut moves: Vec<_> = moves
            .filter(|&(p, v)| p != v && self.values[p.index()].uses != 0)
            .collect();
        // Start with what was just computed, which then needs no local.
        let just = |m: &(Val, Val)| {
            let local = self.values[m.1.index()].local;
            local != 0 && self.body.has_just_set(local - 1)
        };
        if let Some(i) = moves.iter().position(just) {
            moves.swap(0, i);
        }
        for &(p, v) in &moves {
            self.push_as(v, self.values[p.index()].ty.float());
        }
        for &(p, _) in moves.iter().rev() {
            self.set(p);
        }
    }

    fn tail_call(&mut self, id: FunId, f: &Ssa, inst: Inst, results: usize) {
        let Inst::Call(to, args) = inst else {
            unreachable!()
        };
        let args = f.args(args);
        if to == id {
            let params = (0..args.len()).map(Val::new);
            // A parameter that nothing else reads can count as one here.
            self.pass(params, args);
            return self.body.with(BR, self.flow.outermost());
        }
        for &x in args {
            self.push(x);
        }
        self.leave_frame();
        self.expect(id, results);
        self.expect(to, results);
        self.body.call(RETURN_CALL, Callee(to.index()));
    }

    /// Note how many results a function has. One that never returns can't say it.
    fn expect(&mut self, to: FunId, results: usize) {
        self.reserve(to);
        let count = &mut self.functions[to.index()].results;
        *count = (*count).max(narrow(results));
    }

    fn enter_frame(&mut self) {
        if self.frame.1 == 0 {
            return;
        }
        self.frame.0 = self.new_local(I64);
        self.body.ops(&[GLOBAL_GET, STACK]);
        self.body.number(self.frame.1);
        self.body.op(SUB);
        self.body.set(self.frame.0);
        self.body.get(self.frame.0);
        self.body.number(STACK_END);
        self.body.ops(&[
            LESS,
            IF,
            crate::encode::EMPTY,
            UNREACHABLE,
            crate::encode::END,
        ]);
        self.body.get(self.frame.0);
        self.body.ops(&[GLOBAL_SET, STACK]);
    }

    fn leave_frame(&mut self) {
        if self.frame.1 != 0 {
            self.body.get(self.frame.0);
            self.body.number(self.frame.1);
            self.body.ops(&[ADD, GLOBAL_SET, STACK]);
        }
    }

    fn new_local(&mut self, ty: u8) -> u32 {
        self.types.push(ty);
        narrow(self.types.len() - 1 - self.locals + self.arity)
    }

    /// The local of a value.
    pub(crate) fn local(&mut self, v: Val) -> u32 {
        let Value { ty, local, .. } = self.values[v.index()];
        if local != 0 {
            return local - 1;
        }
        let local = self.new_local(local_type(ty));
        self.values[v.index()].local = local + 1;
        local
    }

    /// Set a value to what is on the stack, which has its type.
    pub(crate) fn set(&mut self, v: Val) {
        if v == Val::NONE || self.values[v.index()].uses == 0 {
            return self.body.op(DROP);
        }
        let is_new = self.values[v.index()].local == 0;
        let local = self.local(v);
        self.new = if is_new { local + 1 } else { 0 };
        self.body.set(local);
    }

    /// Set a value to a word on the stack.
    pub(crate) fn set_word(&mut self, v: Val) {
        if v != Val::NONE && self.float(v) {
            self.body.op(FROM_BITS);
        }
        self.set(v);
    }

    /// Push a value that the instruction reads again.
    pub(crate) fn keep(&mut self, v: Val) {
        if self.values[v.index()].known.is_some() {
            return self.push(v);
        }
        let local = self.local(v);
        self.body.get(local);
    }

    /// Push a value that the instruction doesn't read again.
    pub(crate) fn push(&mut self, v: Val) {
        let Value {
            ty, known, uses, ..
        } = self.values[v.index()];
        match known {
            Some(n) if ty.float() => {
                self.body.op(CONST_DOUBLE);
                self.body.ops(&n.to_le_bytes());
            }
            Some(n) => self.body.number(n),
            None if uses == 1 => {
                let local = self.local(v);
                if self.body.take(local) && self.new == local + 1 {
                    self.types.pop();
                    self.values[v.index()].local = 0;
                }
            }
            None => self.keep(v),
        }
    }

    /// Push a value as a word or as a double.
    fn push_as(&mut self, v: Val, float: bool) {
        match (self.values[v.index()].known, self.float(v)) {
            (Some(n), true) if !float => self.body.number(n),
            (Some(n), false) if float => {
                self.body.op(CONST_DOUBLE);
                self.body.ops(&n.to_le_bytes());
            }
            (_, is) => {
                self.push(v);
                if is != float {
                    self.body.op(if is { TO_BITS } else { FROM_BITS });
                }
            }
        }
    }

    pub(crate) fn push_word(&mut self, v: Val) {
        self.push_as(v, false);
    }

    /// The same for a value that the instruction reads again.
    pub(crate) fn keep_word(&mut self, v: Val) {
        if let Some(n) = self.values[v.index()].known {
            return self.body.number(n);
        }
        self.keep(v);
        if self.float(v) {
            self.body.op(TO_BITS);
        }
    }

    pub(crate) fn ty(&self, v: Val) -> Repr {
        self.values[v.index()].ty
    }

    pub(crate) fn float(&self, v: Val) -> bool {
        self.ty(v).float()
    }

    pub(crate) fn known(&self, v: Val) -> Option<i64> {
        self.values[v.index()].known
    }

    /// Whether a value can't be a pointer to a large number.
    pub(crate) fn small(&self, v: Val) -> bool {
        !self.ty(v).number() || self.values[v.index()].range.small()
    }

    fn instruction(&mut self, f: &Ssa, block: usize, code: &[(Val, Inst)], at: usize) {
        let (v, inst) = code[at];
        if removable(inst) && self.values[v.index()].uses == 0 {
            return;
        }
        match inst {
            // The call before a result has set it.
            Inst::Num(_) | Inst::Result(_) => (),
            Inst::Words(..) => unreachable!(),
            Inst::Binary(Bin::Or, a, b) if self.known(a).is_some() && self.known(b).is_some() => {
                // The number of a system call and its flags.
                let known = self.known(a).zip(self.known(b)).map(|(a, b)| a | b);
                self.values[v.index()].known = known;
            }
            Inst::Binary(op, a, b) => self.arithmetic(f, block, op, [a, b], v),
            Inst::Call(to, args) => self.call_function(f, to, args, &code[at..]),
            Inst::Host(op, args) => {
                self.host(op, v, f.args(args), f.constants(code[at]));
                if let Some((second, Inst::Result(_))) = code.get(at + 1) {
                    self.body.ops(&[GLOBAL_GET, SECOND]);
                    self.set_word(*second);
                }
            }
            Inst::Global(slot) => {
                let op = if self.float(v) { LOAD_DOUBLE } else { LOAD };
                self.body.load_heap(op, GLOBALS + 8 * (i32::from(slot) - 1));
                self.set(v);
            }
            Inst::Argc => {
                self.body.call(CALL, Host::SystemStart.into());
                self.body.load(LOAD, 8, 0);
                self.set(v);
            }
            Inst::Move(x) => {
                self.push_as(x, self.float(v));
                self.set(v);
            }
            Inst::Literal(first, end) | Inst::Numeral(first, end) => {
                self.literal(v, inst, &f.literals[wide(first)..wide(end)]);
            }
            _ => self.data_instruction(f, v, inst),
        }
    }

    fn call_function(&mut self, f: &Ssa, to: FunId, args: Args, code: &[(Val, Inst)]) {
        for &x in f.args(args) {
            self.push(x);
        }
        self.body.call(CALL, Callee(to.index()));
        let v = code[0].0;
        if v != Val::NONE && self.ty(v) == Repr::NEVER {
            self.reserve(to);
            return self.body.op(UNREACHABLE);
        }
        let is_result = |c: &&(Val, Inst)| matches!(c.1, Inst::Result(_));
        let count = 1 + code[1..].iter().take_while(is_result).count();
        self.expect(to, count);
        for c in code[..count].iter().rev() {
            self.set_word(c.0);
        }
    }

    /// Call a helper with words, then zeros for the arguments that it has besides those.
    pub(crate) fn helper(&mut self, callee: impl Into<Callee>, args: &[Val], more: &[i64]) {
        let callee = callee.into();
        for &x in args {
            self.push_word(x);
        }
        self.finish_helper(callee, args.len(), more);
    }

    /// The same once some arguments are there.
    pub(crate) fn finish_helper(&mut self, callee: impl Into<Callee>, count: usize, more: &[i64]) {
        let callee = callee.into();
        let arity = usize::from(self.helpers[callee.routine().unwrap()].arity);
        debug_assert!(count + more.len() <= arity, "{callee:?}");
        let zeros = arity - count - more.len();
        for &n in more.iter().chain(std::iter::repeat_n(&0, zeros)) {
            self.body.number(n);
        }
        self.body.call(CALL, callee);
    }

    pub(crate) fn host(&mut self, op: Host, v: Val, args: &[Val], constants: Constants) {
        let more = constants.into_iter().flatten().map(i64::from);
        match (op, args) {
            (Host::Floor, &[x]) => {
                self.push_as(x, true);
                self.body.op(FLOOR);
                return self.set(v);
            }
            (Host::RotateRight, &[x, n]) => {
                for x in [x, n] {
                    self.push(x);
                    self.body.op(WRAP);
                }
                self.body.op(ROTATE_32);
                self.body.extend();
            }
            (Host::SplitPrefix, _) => {
                for &x in args {
                    self.push_word(x);
                }
                self.body.get(self.frame.0);
                self.body.number(self.frame.2);
                self.body.op(ADD);
                self.frame.2 += SPLIT;
                self.finish_helper(op, args.len() + 1, &[]);
            }
            (Host::Frame | Host::Enter | Host::Leave, _) => {
                return self.body.op(UNREACHABLE); // WASI has no tasks.
            }
            // The second argument of the helper is the one that others have there.
            (Host::Private, &[list]) => {
                self.push_word(list);
                self.body.number(0);
                self.finish_helper(op, 2, &more.collect::<Vec<_>>());
            }
            _ => {
                self.note_system_call(op, args);
                self.helper(op, args, &more.collect::<Vec<_>>());
            }
        }
        self.set_word(v);
    }

    fn note_system_call(&mut self, op: Host, args: &[Val]) {
        let number = match op {
            Host::SystemCall => args[0],
            Host::SystemRead => args[2],
            _ => return,
        };
        let number = self.known(number).expect("the library knows its calls");
        self.system |= 1 << (number & 0xffff);
    }
}
