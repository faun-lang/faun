//! Private calling convention: first five arguments in registers, results in rax and r14, argc at [r15].
//! Each value gets its own register or frame slot. The caller saves live registers.

mod carry;
mod float;

use crate::elf::{BASE, HEADERS, headers};
use crate::{Bin, End, Inst, Ssa, wide};

const REGS: [u8; 11] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13];
const ARGS: usize = 5;
const HEAP_WORDS: i32 = 8;

// The last 256 function numbers refer to the tables in host.s and heap.s.
pub(crate) const ARG_NAT: usize = 0xffff_ff00;
const HEAP: usize = ARG_NAT + 128;
pub(crate) const PRINT_NAT: usize = ARG_NAT + 1;
pub(crate) const PRINT_INT: usize = ARG_NAT + 2;
pub(crate) const PRINT_TEXT: usize = ARG_NAT + 3;
pub(crate) const REPEAT: usize = ARG_NAT + 4;
pub(crate) const SET: usize = ARG_NAT + 5;
pub(crate) const GET: usize = ARG_NAT + 6;
pub(crate) const COUNT: usize = ARG_NAT + 7;

const FILL: usize = ARG_NAT + 8;
pub(crate) const WRITE_BYTES: usize = ARG_NAT + 16;
pub(crate) const FROM_ASCII: usize = ARG_NAT + 30;
pub(crate) const PRINT_FIXED: usize = ARG_NAT + 9;

#[derive(Default)]
pub(crate) struct Code {
    out: Vec<u8>,
    constants: Vec<usize>,
    starts: Vec<u32>,
    calls: Vec<u32>,
    labels: Vec<usize>,
    links: Vec<(usize, usize)>,
    returns: Vec<bool>,
    shared: Vec<usize>,
    last: [usize; REGS.len()],
    data: Vec<u8>,
    literals: Vec<u32>,
    arity: usize,
    frame: bool,
    rax: Option<usize>,
    xmm: Vec<u8>,
    induction: usize,
}

fn patch(out: &mut [u8], at: usize, target: usize) {
    let delta = target.wrapping_sub(at + 4);
    out[at..at + 4].copy_from_slice(&delta.to_le_bytes()[..4]);
}

fn word(bytes: &[u8], at: usize) -> usize {
    wide(u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()))
}

fn field_offset(index: usize) -> u8 {
    u8::try_from(8 + 8 * index).unwrap()
}

impl Code {
    pub(crate) fn new() -> Self {
        Self {
            out: vec![0; HEADERS],
            ..Self::default()
        }
    }

    fn startup(&mut self) {
        self.out.extend([0x49, 0x89, 0xe7]); // mov r15,rsp
        for _ in 0..HEAP_WORDS {
            self.out.extend([0x6a, 0]); // heap state below argc
        }
        // A constant is emitted after the constants it reads.
        for id in std::mem::take(&mut self.constants) {
            self.external(0xe8, id);
            self.out.push(0x50); // push rax
            self.external(0xe8, ARG_NAT + 51); // freeze
        }
        self.external(0xe8, 0);
        // A nonzero live node count at exit is a compiler bug.
        self.out
            .extend([0x49, 0x83, 0x7f, 0xe0, 0, 0x74, 2, 0x0f, 0x0b]);
        self.out.extend([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
    }

    // Resolve local branches now. Calls can refer to functions whose
    // signatures are known but whose bodies are still being checked.
    pub(crate) fn push(&mut self, id: usize, f: &Ssa) {
        if self.starts.len() <= id {
            self.starts.resize(id + 1, 0);
        }
        if f.constant {
            self.constants.push(id);
        }
        self.starts[id] = self.out.len().try_into().unwrap();
        self.xmm.clear();
        self.induction = 0;
        if matches!(f.arity, 1 | 3) && self.carry(id, f).is_some() {
            return;
        }
        let limit = self.analyze(id, f);
        self.function(id, f, 0, limit);
        for (at, target) in self.links.drain(..) {
            patch(&mut self.out, at, self.labels[target]);
        }
        self.labels.clear();
    }

    pub(crate) const fn count(&self) -> usize {
        self.starts.len()
    }

    pub(crate) fn finish(mut self) -> Vec<u8> {
        const HOST_CODE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/host.bin"));
        const HEAP_CODE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/heap.bin"));
        let entry = self.out.len();
        self.startup();
        let mut host = None;
        let mut heap = None;
        for at in self.calls {
            let at = wide(at);
            let target = word(&self.out, at);
            let address = if target < ARG_NAT {
                wide(self.starts[target])
            } else {
                let (pos, code, first, skip) = if target < HEAP {
                    (&mut host, HOST_CODE, ARG_NAT, 0)
                } else {
                    (&mut heap, HEAP_CODE, HEAP, 16)
                };
                let base = pos.get_or_insert_with(|| {
                    let start = self.out.len() - skip;
                    self.out.extend_from_slice(&code[skip..]);
                    start
                });
                *base + word(code, 4 * (target - first))
            };
            patch(&mut self.out, at, address);
        }
        // Keep literal lists in the read-only image. Each LEA points to the
        // length word, so passing a list takes one register.
        for at in self.literals {
            let at = wide(at);
            let target = self.out.len() + word(&self.out, at);
            patch(&mut self.out, at, target);
        }
        self.out.extend(self.data);
        headers(&mut self.out, BASE + entry);
        self.out
    }

    fn alloc(&mut self, fields: &[usize], mask: u8) {
        self.external(0xe8, HEAP);
        self.out.extend([0x49, 0x89, 0xc6]); // r14 = cell
        self.out.extend([0x48, 0xc7, 0x00, 1, 0, 0, 0]); // one reference
        self.out.extend([0xc6, 0x40, 4, mask]);
        for (index, &field) in fields.iter().enumerate() {
            self.slot(0x8b, field);
            self.out.extend([0x49, 0x89, 0x46, field_offset(index)]);
        }
        self.out.extend([0x4c, 0x89, 0xf0]); // rax = cell
    }

    fn external(&mut self, opcode: u8, target: usize) {
        // Store an unresolved target directly in the displacement until patching.
        let at = self.out.len() + 1;
        let delta = match self.starts.get(target) {
            Some(&start) if start != 0 => wide(start).wrapping_sub(at + 4),
            _ => {
                self.calls.push(at.try_into().unwrap());
                target
            }
        };
        let [a, b, c, d, ..] = delta.to_le_bytes();
        self.out.extend([opcode, a, b, c, d]);
    }

    fn link(&mut self, opcode: u8, target: usize) {
        self.links.push((self.out.len() + 1, target));
        self.out.extend([opcode, 0, 0, 0, 0]);
    }

    fn register(&self, value: usize) -> Option<u8> {
        if value >= ARGS && value < self.arity {
            return None;
        }
        if self.induction >= REGS.len() {
            if value == self.induction {
                return REGS.last().copied();
            }
            if value == REGS.len() - 1 {
                return None;
            }
        }
        REGS.get(value).copied()
    }

    // Arguments start above the saved rbp and return address, locals below rbp.
    // Only the two-operand multiply (0x0f 0xaf) has an extended opcode.
    fn slot(&mut self, opcode: u8, value: usize) {
        if let Some(r) = self.float_reg(value) {
            self.movq(if opcode == 0x89 { 0x6e } else { 0x7e }, r);
            return;
        }
        if let Some(r) = self.register(value) {
            let rex = 0x48 | (r >> 3);
            let modrm = 0xc0 | (r & 7);
            if opcode == 0xaf {
                self.out.extend([rex, 0x0f, opcode, modrm]);
            } else {
                self.out.extend([rex, opcode, modrm]);
            }
            return;
        }
        let offset = if value < self.arity {
            16 + 8 * i32::try_from(value - ARGS).unwrap()
        } else {
            -8 * i32::try_from(value + 1 - self.arity).unwrap()
        };
        self.out.push(0x48);
        if opcode == 0xaf {
            self.out.push(0x0f);
        }
        self.out.push(opcode);
        if let Ok(short) = i8::try_from(offset) {
            self.out.extend([0x45, short.to_le_bytes()[0]]);
        } else {
            self.out.push(0x85);
            self.out.extend(offset.to_le_bytes());
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Instruction selection and lookahead share one pass over the block."
    )]
    // Expand small recursive functions up to four levels before making a call.
    fn function(&mut self, id: usize, f: &Ssa, depth: usize, limit: usize) {
        self.arity = f.arity;
        self.frame = f.arity > ARGS || f.values > REGS.len();
        if self.frame {
            self.out.extend([0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec]); // frame
            self.out
                .extend(&(8 * (f.values - f.arity)).to_le_bytes()[..4]);
        }
        let start = self.labels.len();
        let finish = start + f.blocks.len();
        self.labels.resize(finish + 1, 0);

        'blocks: for (index, block) in f.blocks.iter().enumerate() {
            let returns = self.returns[index];
            let code = &f.code[block.range()];
            self.labels[start + index] = self.out.len();
            // An empty join forwarding its input was bypassed by destination().
            // An empty filter rejection already holds the right accumulator.
            if matches!(block.end, End::Jump(..) | End::Return(_))
                && block.code.is_empty()
                && block.param == Some(block.end.operand())
            {
                continue;
            }
            if !returns
                && block.code.is_empty()
                && let End::Jump(to, v) = block.end
                && let (target, slot) = destination(f, to)
                && v == slot
                && falls_through(f, index, target, slot)
            {
                continue;
            }
            let operand = block.end.operand();
            let second = match block.end {
                End::ReturnPair(_, b) | End::Pair(_, _, b) if returns => Some(b),
                _ => None,
            };
            let in_rax = second.is_none() && code.last().is_some_and(|(v, _)| *v == operand);
            self.rax = None;
            // An adjacent instruction can consume an immediate, flags or rax
            // directly when no other user needs this value.
            let mut immediate = None;
            let mut branch = 0;
            for (i, (value, inst)) in code.iter().enumerate() {
                let once = self.shared.get(*value) == Some(&1);
                let last = in_rax && *value == operand;
                let next = code.get(i + 1).map(|(_, inst)| inst);
                match inst {
                    Inst::Retain(v) | Inst::Release(v) | Inst::Recycle(v) => {
                        self.slot(0x8b, *v);
                        self.external(0xe8, HEAP + inst.operation());
                        self.rax = None;
                        continue;
                    }
                    Inst::Field(base, field) => {
                        self.slot(0x8b, *base);
                        self.out
                            .extend([0x48, 0x8b, 0x40, field_offset(wide(*field))]);
                    }
                    Inst::Alloc(fields, mask) => self.alloc(fields.get(&f.operands), *mask),
                    Inst::Literal(first, end) => {
                        self.out.extend([0x48, 0x8d, 0x05]); // lea rax,[rip+disp32]
                        let words = &f.literals[wide(*first)..wide(*end)];
                        self.data.extend((-1i64).to_le_bytes()); // read-only list
                        self.literals.push(self.out.len().try_into().unwrap());
                        self.out.extend((self.data.len() as u32).to_le_bytes());
                        self.data.extend(words.len().to_le_bytes());
                        for word in words {
                            self.data.extend(word.to_le_bytes());
                        }
                    }
                    Inst::Length(ptr) => {
                        self.slot(0x8b, *ptr);
                        self.out.extend([0x48, 0x8b, 0]); // mov rax,[rax]
                    }
                    Inst::Read(ptr, index) => {
                        self.slot(0x8b, wide(*index));
                        self.out.extend([0x49, 0x89, 0xc6]); // mov r14,rax
                        self.slot(0x8b, wide(*ptr));
                        self.out.extend([0x4a, 0x8b, 0x44, 0xf0, 8]); // mov rax,[rax+r14*8+8]
                    }
                    Inst::Store(ptr, index, item) => {
                        self.slot(0x8b, wide(*index));
                        self.out.extend([0x49, 0x89, 0xc6]);
                        self.slot(0x8b, wide(*ptr));
                        self.out.extend([0x4e, 0x8d, 0x74, 0xf0, 8]); // lea r14,[rax+r14*8+8]
                        self.slot(0x8b, wide(*item));
                        self.out.extend([0x49, 0x89, 0x06]);
                        self.rax = None;
                        continue;
                    }
                    Inst::Num(_) if !last && self.float_reg(*value).is_some() => continue,
                    Inst::Num(n) => {
                        if let Some(Inst::Binary(op, _, b)) = next
                            && !op.floating()
                            && !matches!(
                                op,
                                Bin::Div
                                    | Bin::Rem
                                    | Bin::UDiv
                                    | Bin::URem
                                    | Bin::Xor
                                    | Bin::And
                                    | Bin::Or
                            )
                            && once
                            && wide(*b) == *value
                            && let Ok(n) = i32::try_from(*n)
                        {
                            immediate = Some(n);
                            continue;
                        }
                        self.number(*n);
                    }
                    Inst::Global(slot) => {
                        self.out.extend([0x49, 0x8b, 0x87]); // mov rax,[r15+disp32]
                        self.out
                            .extend((-8 * (HEAP_WORDS + i32::from(*slot))).to_le_bytes());
                    }
                    Inst::Argc => self.out.extend([0x49, 0x8b, 0x07]),
                    Inst::Binary(op, a, b) if op.floating() => {
                        if once
                            && last
                            && matches!(block.end, End::Branch(..))
                            && let Bin::FCompare(code @ (1 | 2 | 5 | 6)) = *op
                        {
                            let (x, y) = if code > 4 { (*a, *b) } else { (*b, *a) };
                            let left = self.input(wide(x), 0);
                            let right = self.input(wide(y), 1);
                            self.sse(0x2e, left, right); // ucomisd
                            branch = if code & 1 != 0 { 0x86 } else { 0x82 };
                            break;
                        }
                        if self.float(*op, wide(*a), wide(*b), *value, last) {
                            self.rax = None;
                            continue;
                        }
                    }
                    // Division leaves its other result in r14. Adjacent / and %
                    // with the same operands need only one divide.
                    Inst::Binary(op @ (Bin::Div | Bin::Rem | Bin::UDiv | Bin::URem), a, b)
                        if i > 0
                            && matches!(code[i-1].1, Inst::Binary(prev,x,y)
                            if (x,y)==(*a,*b) && matches!((prev,op),
                                (Bin::Div,Bin::Rem) | (Bin::Rem,Bin::Div)
                                | (Bin::UDiv,Bin::URem) | (Bin::URem,Bin::UDiv))) =>
                    {
                        self.out.extend([0x49, 0x96]); // xchg rax,r14
                    }
                    Inst::Binary(op, a, b) => {
                        let cc = self.binary(*op, wide(*a), wide(*b), immediate.take());
                        if cc != 0 {
                            if once && last && matches!(block.end, End::Branch(..)) {
                                branch = cc ^ 0x11; // setcc to the opposite near jump
                                break;
                            }
                            self.out.extend([0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
                        }
                    }
                    Inst::Second => self.out.extend([0x4c, 0x89, 0xf0]), // mov rax,r14
                    Inst::Call(fun, args) => {
                        let args = args.get(&f.operands);
                        let pair = second == Some(*value + 1)
                            && *value == operand
                            && matches!(next, Some(Inst::Second))
                            && i + 2 == code.len();
                        let tail = returns
                            && (last || pair)
                            && args.len() <= f.arity
                            && (depth == 0 || *fun == id);
                        let mut saved = [0; REGS.len()];
                        let mut count = 0;
                        if !tail {
                            for (v, &last) in self.last.iter().take(*value).enumerate() {
                                if last > *value && (v < ARGS || v >= self.arity) {
                                    saved[count] = REGS[v];
                                    count += 1;
                                }
                            }
                        }
                        let inline = (!tail && !self.frame && *fun == id && depth < limit)
                            .then_some((f, depth + 1, limit));
                        self.call(
                            *fun,
                            args,
                            tail,
                            (*fun == id).then_some(start),
                            &saved[..count],
                            inline,
                        );
                        if tail {
                            continue 'blocks;
                        }
                    }
                }
                self.rax = Some(*value);
                let reuse = matches!(next, Some(Inst::Call(_,args)) if args.get(&f.operands)==std::slice::from_ref(value))
                    || matches!(next,Some(Inst::Binary(Bin::Add|Bin::Mul,_,b)) if wide(*b)==*value);
                if !once || (!reuse && !last) {
                    self.slot(0x89, *value);
                }
            }
            if let Some(v) = second {
                self.slot(0x8b, v);
                self.out.extend([0x49, 0x89, 0xc6]); // mov r14,rax
            }
            if !in_rax {
                self.slot(0x8b, operand);
            }
            if depth > 0 && returns {
                self.link(0xe9, finish);
            } else {
                self.end(f, index, start, returns, branch);
            }
        }
        if self
            .links
            .last()
            .is_some_and(|&(at, target)| target == finish && at + 4 == self.out.len())
        {
            self.links.pop();
            self.out.truncate(self.out.len() - 5);
        }
        self.labels[finish] = self.out.len();
    }

    fn end(&mut self, f: &Ssa, index: usize, start: usize, returns: bool, mut branch: u8) {
        match f.blocks[index].end {
            End::Branch(_, yes, no) => {
                if branch == 0 {
                    self.out.extend([0x48, 0x85, 0xc0]);
                    branch = 0x84;
                }
                self.out.push(0x0f);
                self.link(branch, start + no);
                if yes != index + 1 {
                    self.link(0xe9, start + yes);
                }
            }
            End::Pair(header, _, total) if !returns => {
                self.loop_edge(f, index, start, header, total)
            }
            End::Triple(header, _, a, b) => {
                // Read both fields before overwriting either one (a swap is legal).
                let first = f.blocks[header].param.unwrap();
                if let (Some(x), Some(y), Some(next_x), Some(next_y)) = (
                    self.float_reg(first + 1),
                    self.float_reg(first + 2),
                    self.float_reg(a),
                    self.float_reg(b),
                ) && next_y != x
                {
                    self.sse(0x28, x, next_x);
                    self.sse(0x28, y, next_y);
                } else {
                    self.out.push(0x50);
                    self.slot(0x8b, a);
                    self.out.extend([0x49, 0x89, 0xc6]); // r14 = a
                    self.slot(0x8b, b);
                    self.slot(0x89, first + 2);
                    self.out.extend([0x4c, 0x89, 0xf0]);
                    self.slot(0x89, first + 1);
                    self.out.push(0x58);
                }
                self.loop_edge(f, index, start, header, first + 1);
            }
            End::Jump(to, value) if !returns => {
                let (target, slot) = destination(f, to);
                if value != slot {
                    self.slot(0x89, slot);
                }
                if !falls_through(f, index, target, slot) {
                    self.link(0xe9, start + target);
                }
            }
            _ => {
                if self.frame {
                    self.out.push(0xc9);
                }
                self.out.push(0xc3);
            }
        }
    }

    fn loop_edge(&mut self, f: &Ssa, index: usize, start: usize, header: usize, total: usize) {
        let first = f.blocks[header].param.expect("loop header parameters");
        if total == first {
            self.out.push(0x50);
            self.slot(0x8b, first);
            self.slot(0x89, first + 1);
            self.out.push(0x58);
        }
        self.slot(0x89, first);
        // Incoming jumps already put a final join's result in the
        // accumulator. The increment only reads the index.
        let copy = total != first && total != first + 1 && !forwards(f, index, header, total);
        if copy {
            self.slot(0x8b, total);
            self.slot(0x89, first + 1);
        }
        if header > index + 1 {
            self.link(0xe9, start + header);
        } else if header < index {
            // Rotate the loop. On the back edge the incremented
            // index is still in rax and the exit follows the latch.
            let [(_, Inst::Binary(Bin::Lt, _, bound))] = f.code[f.blocks[header].range()] else {
                unreachable!("expected a counted loop");
            };
            if copy {
                self.slot(0x8b, first);
            }
            self.slot(0x3b, wide(bound));
            self.out.push(0x0f);
            self.link(0x8c, start + header + 1);
        }
    }

    fn save(&mut self, reg: u8, opcode: u8) {
        if reg >= 8 {
            self.out.push(0x41);
        }
        self.out.push(opcode | (reg & 7));
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Argument placement and register restoration follow the calling convention together."
    )]
    fn call(
        &mut self,
        fun: usize,
        args: &[usize],
        tail: bool,
        restart: Option<usize>,
        saved: &[u8],
        inline: Option<(&Ssa, usize, usize)>,
    ) {
        if !tail {
            for &r in saved {
                self.save(r, 0x50);
            }
        }
        if args.len() <= ARGS && args.iter().enumerate().all(|(i, &v)| v >= i) {
            for (i, &arg) in args.iter().enumerate() {
                if arg != i || (i == 0 && self.rax == Some(arg)) {
                    if !self.xmm.is_empty()
                        && let (Some(a), Some(b)) = (self.float_reg(i), self.float_reg(arg))
                    {
                        self.sse(0x28, a, b);
                        continue;
                    }
                    if self.rax != Some(arg) {
                        self.slot(0x8b, arg);
                        self.rax = Some(arg);
                    }
                    self.slot(0x89, i);
                }
            }
        } else {
            for &arg in args.iter().rev() {
                self.slot(0x8b, arg);
                self.out.push(0x50);
            }
            for i in 0..if tail {
                args.len()
            } else {
                args.len().min(ARGS)
            } {
                self.out.push(0x58);
                self.slot(0x89, i);
            }
        }
        if tail {
            if restart.is_none() && self.frame {
                self.out.push(0xc9);
            }
            if let Some(start) = restart {
                self.link(0xe9, start);
            } else {
                self.external(0xe9, fun);
            }
        } else {
            if let Some((body, depth, limit)) = inline {
                self.function(fun, body, depth, limit);
            } else {
                self.external(0xe8, fun);
            }
            if args.len() > ARGS {
                self.out.extend([0x48, 0x81, 0xc4]);
                self.out
                    .extend(&(8 * (args.len() - ARGS)).to_le_bytes()[..4]);
            }
            for &r in saved.iter().rev() {
                self.save(r, 0x58);
            }
        }
    }

    fn number(&mut self, n: i64) {
        self.out.extend([0x48, 0xb8]);
        self.out.extend(n.to_le_bytes());
    }

    fn immediate(&mut self, op: Bin, n: i32) {
        if matches!(op, Bin::Mul) && matches!(n, 2 | 3 | 5 | 9) {
            // x * (1 + scale) as lea rax,[rax + rax*scale].
            let scale = (n - 1).trailing_zeros().to_le_bytes()[0];
            self.out.extend([0x48, 0x8d, 0x04, scale << 6]);
            return;
        }
        if let Ok(small) = i8::try_from(n) {
            let byte = small.to_le_bytes()[0];
            match op {
                Bin::Add => self.out.extend([0x48, 0x83, 0xc0, byte]),
                Bin::Sub | Bin::NatSub => self.out.extend([0x48, 0x83, 0xe8, byte]),
                Bin::Mul => self.out.extend([0x48, 0x6b, 0xc0, byte]),
                _ => self.out.extend([0x48, 0x83, 0xf8, byte]),
            }
            return;
        }
        match op {
            Bin::Add => self.out.extend([0x48, 0x05]),
            Bin::Sub | Bin::NatSub => self.out.extend([0x48, 0x2d]),
            Bin::Mul => self.out.extend([0x48, 0x69, 0xc0]),
            _ => self.out.extend([0x48, 0x3d]),
        }
        self.out.extend(n.to_le_bytes());
    }

    fn binary(&mut self, op: Bin, a: usize, b: usize, imm: Option<i32>) -> u8 {
        if matches!(op, Bin::Div | Bin::Rem | Bin::UDiv | Bin::URem) {
            self.slot(0x8b, b);
            self.out.extend([0x49, 0x89, 0xc6]); // r14 = divisor
            self.slot(0x8b, a);
            let signed = matches!(op, Bin::Div | Bin::Rem);
            self.external(0xe8, ARG_NAT + if signed { 10 } else { 11 });
            if matches!(op, Bin::Rem | Bin::URem) {
                self.out.extend([0x49, 0x96]);
            }
            return 0;
        }
        if matches!(op, Bin::Shl | Bin::Shr) {
            let shift = if op == Bin::Shl { 0xe0 } else { 0xe8 };
            if let Some(n) = imm {
                self.slot(0x8b, a);
                if (0..64).contains(&n) {
                    self.out.extend([0x48, 0xc1, shift, n.to_le_bytes()[0]]);
                } else {
                    self.out.extend([0x31, 0xc0]);
                }
            } else {
                self.slot(0x8b, b);
                self.out.extend([0x49, 0x89, 0xc6]); // r14 = amount
                self.slot(0x8b, a);
                self.out.extend([
                    0x51, 0x4c, 0x89, 0xf1, 0x48, 0xd3, shift, 0x48, 0x83, 0xf9, 64, 0x72, 2, 0x31,
                    0xc0, 0x59,
                ]);
            }
            return 0;
        }
        let cc = match op {
            Bin::Eq => 0x94,
            Bin::Ne => 0x95,
            Bin::Lt => 0x9c,
            Bin::Le => 0x9e,
            Bin::Gt => 0x9f,
            Bin::Ge => 0x9d,
            Bin::Ult => 0x92,
            Bin::Ugt => 0x97,
            Bin::Ule => 0x96,
            Bin::Uge => 0x93,
            _ => 0,
        };
        let flip = self.rax == Some(b) && matches!(op, Bin::Add | Bin::Mul);
        if !flip && self.rax != Some(a) {
            self.slot(0x8b, a);
        }
        if let Some(n) = imm {
            self.immediate(op, n);
        } else {
            let code = match op {
                Bin::And => 0x23,
                Bin::Or => 0x0b,
                Bin::Xor => 0x33,
                Bin::Add => 3,
                Bin::Sub | Bin::NatSub => 0x2b,
                Bin::Mul => 0xaf,
                _ => 0x3b,
            };
            self.slot(code, if flip { a } else { b });
        }
        if op == Bin::NatSub {
            self.out.extend([0x73, 2, 0x31, 0xc0]); // jnc +2; xor eax,eax
        }
        cc
    }
}

impl End {
    const fn operand(&self) -> usize {
        match *self {
            Self::Return(v)
            | Self::ReturnPair(v, _)
            | Self::Jump(_, v)
            | Self::Pair(_, v, _)
            | Self::Triple(_, v, ..)
            | Self::Branch(v, ..) => v,
        }
    }
}

impl Inst {
    const fn operation(&self) -> usize {
        match self {
            Self::Retain(_) => 1,
            Self::Release(_) => 2,
            Self::Recycle(_) => 3,
            _ => unreachable!(),
        }
    }

    pub(crate) fn inputs(&self, operands: &[usize], mut mark: impl FnMut(usize)) {
        match self {
            Self::Store(a, b, c) => [*a, *b, *c].into_iter().for_each(|x| mark(wide(x))),
            Self::Read(a, b) | Self::Binary(_, a, b) => {
                mark(wide(*a));
                mark(wide(*b));
            }
            Self::Call(_, args) | Self::Alloc(args, _) => {
                args.get(operands).iter().copied().for_each(mark)
            }
            Self::Length(v)
            | Self::Retain(v)
            | Self::Release(v)
            | Self::Recycle(v)
            | Self::Field(v, _) => mark(*v),
            _ => {}
        }
    }
}

impl Code {
    // Compute tail positions backwards. On a back edge, preserve every
    // register across calls. A shared value needs its own slot.
    fn analyze(&mut self, id: usize, f: &Ssa) -> usize {
        self.returns.resize(f.blocks.len(), false);
        let mut looping = false;
        for (i, b) in f.blocks.iter().enumerate().rev() {
            self.returns[i] = match b.end {
                End::Return(_) | End::ReturnPair(..) => true,
                End::Branch(..) => false,
                End::Pair(to, ..) | End::Triple(to, ..) => {
                    if to < i && f.arity <= ARGS {
                        self.induction = f.blocks[to].param.unwrap();
                    }
                    looping |= to < i;
                    let join = &f.blocks[to];
                    to > i
                        && self.returns[to]
                        && join.code.is_empty()
                        && matches!(join.end, End::ReturnPair(a, b) | End::Pair(_, a, b)
                            if join.param == Some(a) && b == a + 1)
                }
                End::Jump(to, _) => {
                    let join = &f.blocks[to];
                    self.returns[to]
                        && matches!(join.end, End::Return(_) | End::Jump(..))
                        && join.code.is_empty()
                        && join.param == Some(join.end.operand())
                }
            };
        }
        self.shared.clear();
        self.shared.resize(f.values, 0);
        self.last.fill(if looping { usize::MAX } else { 0 });
        let (depth, mask) = Self::scan(id, f, &self.returns, |v, pos| {
            self.shared[v] += 1;
            if !looping && let Some(slot) = self.last.get_mut(v) {
                *slot = pos;
            }
        });
        if mask != 0 {
            self.float_params(f, mask);
        }
        depth
    }

    fn scan(
        id: usize,
        f: &Ssa,
        returns: &[bool],
        mut mark: impl FnMut(usize, usize),
    ) -> (usize, u64) {
        // Expanding a recursive constructor would duplicate the allocation path.
        let mut depth = 4;
        let mut calls = 0;
        let mut at = f.arity;
        let mut leaf = f.arity <= ARGS && f.values <= 64;
        let mut mask = 0;
        let mut available = u64::MAX;
        for (block, &tail) in f.blocks.iter().zip(returns) {
            let code = &f.code[block.range()];
            for (v, inst) in code {
                let v = *v;
                match inst {
                    Inst::Field(..) | Inst::Alloc(..) => depth = 0,
                    Inst::Call(target, _) => {
                        if *target == id {
                            calls += 1;
                        }
                        if *target >= ARG_NAT && *target != COUNT {
                            // Host helpers preserve XMM. Leave the outgoing argument slots in GPRs.
                            available = u64::MAX << ARGS;
                        } else {
                            leaf &= *target == id
                                && tail
                                && v == block.end.operand()
                                && code.last().is_some_and(|last| last.0 == v);
                        }
                    }
                    Inst::Binary(op, a, b) if leaf && op.floating() => {
                        if *op != Bin::Float {
                            mask |= 1 << a | 1 << b;
                        }
                        if !matches!(op, Bin::FCompare(_)) {
                            mask |= 1 << v;
                        }
                    }
                    _ => {}
                }
                if v != usize::MAX {
                    at = v + 1;
                }
                inst.inputs(&f.operands, |n| {
                    mark(n, if v == usize::MAX { at } else { v })
                });
            }
            mark(block.end.operand(), at);
            match block.end {
                End::ReturnPair(_, total) | End::Pair(_, _, total) => mark(total, at),
                End::Triple(_, _, a, b) => {
                    mark(a, at);
                    mark(b, at);
                }
                _ => {}
            }
        }
        (
            if calls > 2 { depth.min(1) } else { depth },
            if leaf { mask & available } else { 0 },
        )
    }
}

fn forwards(f: &Ssa, index: usize, header: usize, total: usize) -> bool {
    let block = &f.blocks[index];
    header < index && block.param == Some(total) && block.code.len() == 2
}

// Follow joins that only forward a value. The loop's last join feeds
// its sum straight back to the header, so both can use the same slot.
fn destination(f: &Ssa, mut target: usize) -> (usize, usize) {
    loop {
        let block = &f.blocks[target];
        let param = block.param.expect("join parameter");
        match block.end {
            End::Jump(next, v) if block.code.is_empty() && param == v => target = next,
            End::Pair(header, _, total) if forwards(f, target, header, total) => {
                return (target, f.blocks[header].param.unwrap() + 1);
            }
            _ => return (target, param),
        }
    }
}

// No jump is needed when the following blocks only pass the same
// accumulator to the same loop latch. Each label then lands on the latch.
fn falls_through(f: &Ssa, index: usize, target: usize, slot: usize) -> bool {
    f.blocks[index + 1..target].iter().all(|b| {
        matches!(b.end,End::Jump(to,v) if b.code.is_empty()
            && (b.param==Some(v) || v==slot) && destination(f,to)==(target,slot))
    })
}
