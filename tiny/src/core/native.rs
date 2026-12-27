//! Generate x86-64 code one function at a time.
//! Private calling convention: first five arguments in registers, results in
//! rax and r14, argc at [r15]. The caller saves live registers.

mod alloc;
mod carry;
pub(crate) mod host;
mod select;
mod x86;

use crate::Ssa;
use crate::elf::{BASE, HEADERS, headers};
use crate::ssa::{End, Inst, id as word, ix};
use alloc::{Lives, Loc};
use std::mem::take;

// The registers for values, starting with the arguments.
const REGS: [u8; 11] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13];
const ARGS: usize = 5;
// The saved rbp and the return address.
const FRAME: i32 = 16;

/// Machine code for some of a program's functions, with every address that
/// depends on another function still open.
#[derive(Default)]
pub(crate) struct Part {
    out: Vec<u8>,
    words: Vec<i64>,         // literal lists and doubles
    starts: Vec<(u32, u32)>, // function, offset
    calls: Vec<(u32, u32)>,  // offset, target
    heap: Vec<(usize, usize)>,
    data: Vec<(usize, u32)>, // offset, index in words
}

/// The generator. Compiling a function reads nothing but its SSA, so each
/// worker can own one of these.
#[derive(Default)]
pub(crate) struct Code {
    out: Vec<u8>,
    words: Vec<i64>,         // literal lists and doubles
    starts: Vec<(u32, u32)>, // function, offset
    calls: Vec<(u32, u32)>,  // offset, target
    heap: Vec<(usize, usize)>,
    data: Vec<(usize, u32)>, // offset, index in words
    // The rest is scratch space for one function.
    lives: Lives,
    labels: Vec<usize>,
    links: Vec<(usize, usize)>,
    returns: Vec<bool>,
    last: Vec<usize>, // each block's last instruction that is not a constant
    alias: Vec<u32>,
    moves: Vec<(Loc, Loc)>,
    busy: [u32; 32],
    frame: bool,
    copies: usize,
}

impl Part {
    pub(crate) const fn count(&self) -> usize {
        self.starts.len()
    }
}

fn patch(out: &mut [u8], at: usize, target: usize) {
    let delta = target.wrapping_sub(at + 4);
    out[at..at + 4].copy_from_slice(&delta.to_le_bytes()[..4]);
}

fn offset(table: &[u8], index: usize) -> usize {
    let start = 4 * index;
    ix(u32::from_le_bytes(
        table[start..start + 4].try_into().unwrap(),
    ))
}

impl Code {
    pub(crate) fn push(&mut self, id: usize, f: &Ssa) {
        self.starts.push((word(id), word(self.out.len())));
        self.frame = false;
        self.busy = [0; 32];
        if matches!(f.arity, 1 | 3) && self.carry(id, f).is_some() {
            return;
        }
        self.tail_positions(f);
        self.allocate(f);
        self.thread(f);
        self.copies = copies(id, f);
        self.body(f, id, 0);
        for (at, label) in self.links.drain(..) {
            patch(&mut self.out, at, self.labels[label]);
        }
        self.labels.clear();
    }

    /// Hand over the finished code and start another part.
    pub(crate) fn take(&mut self) -> Part {
        Part {
            out: take(&mut self.out),
            words: take(&mut self.words),
            starts: take(&mut self.starts),
            calls: take(&mut self.calls),
            heap: take(&mut self.heap),
            data: take(&mut self.data),
        }
    }

    fn helper(&mut self, op: usize) {
        self.heap.push((self.out.len() + 1, op));
        self.out.extend([0xe8, 0, 0, 0, 0]);
    }

    fn external(&mut self, opcode: u8, target: usize) {
        self.calls.push((word(self.out.len() + 1), word(target)));
        self.out.extend([opcode, 0, 0, 0, 0]);
    }

    // A block returns directly if it ends the function or its join does.
    fn tail_positions(&mut self, f: &Ssa) {
        self.returns.clear();
        self.returns.resize(f.blocks.len(), false);
        for (i, b) in f.blocks.iter().enumerate().rev() {
            self.returns[i] = match b.end {
                End::Return(_) | End::ReturnPair(..) => true,
                End::Pair(to, ..) | End::Jump(to, _) => {
                    ix(to) > i && self.returns[ix(to)] && f.passes_on(ix(to))
                }
                End::Branch(..) | End::Triple(..) => false,
            };
        }
    }
}

// How many times a recursive function expands inside itself before it calls.
fn copies(id: usize, f: &Ssa) -> usize {
    let mut calls = 0;
    for &(_, inst) in f.all() {
        match inst {
            // Copies of a constructor would duplicate the allocation path.
            Inst::Field(..) | Inst::Alloc(..) => return 0,
            Inst::Call(target, _) => calls += usize::from(ix(target) == id),
            _ => {}
        }
    }
    match (calls, f.all().len()) {
        (0..=2, 0..=32) => 4,
        (_, 0..=32) => 1,
        _ => 0,
    }
}

/// Join the parts into an executable. Every part after the first moves, and
/// each open address is relative, so only the open ones change.
pub(crate) fn link(parts: &[Part], entry: usize) -> Vec<u8> {
    let size: usize = parts.iter().map(|p| p.out.len() + 8 * p.words.len()).sum();
    let mut out = Vec::with_capacity(HEADERS + size + 8192);
    out.resize(HEADERS, 0);
    out.extend([0x49, 0x89, 0xe7]); // mov r15,rsp
    for _ in 0..6 {
        out.extend([0x6a, 0]); // heap state below argc
    }
    let first = out.len() + 1;
    out.extend([0xe8, 0, 0, 0, 0]);
    // A nonzero live node count at exit is a compiler bug.
    out.extend([0x49, 0x83, 0x7f, 0xe0, 0, 0x74, 2, 0x0f, 0x0b]);
    out.extend([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)

    let mut starts = Vec::new();
    let mut bases = Vec::with_capacity(parts.len());
    for part in parts {
        let base = out.len();
        bases.push(base);
        out.extend(&part.out);
        for &(id, at) in &part.starts {
            if starts.len() <= ix(id) {
                starts.resize(ix(id) + 1, 0);
            }
            starts[ix(id)] = base + ix(at);
        }
    }
    patch(&mut out, first, starts[entry]);
    if parts.iter().any(|p| !p.heap.is_empty()) {
        let helpers = include_bytes!(concat!(env!("OUT_DIR"), "/heap.bin"));
        let start = out.len();
        for (part, base) in parts.iter().zip(&bases) {
            for &(at, op) in &part.heap {
                patch(&mut out, base + at, start + offset(helpers, op) - 16);
            }
        }
        out.extend(&helpers[16..]);
    }
    let helpers = include_bytes!(concat!(env!("OUT_DIR"), "/host.bin"));
    let mut start = None;
    for (part, base) in parts.iter().zip(&bases) {
        for &(at, target) in &part.calls {
            let address = match ix(target).checked_sub(host::ARG_NAT) {
                None => starts[ix(target)],
                Some(entry) => {
                    let start = *start.get_or_insert_with(|| {
                        let start = out.len();
                        out.extend(helpers);
                        start
                    });
                    start + offset(helpers, entry)
                }
            };
            patch(&mut out, base + ix(at), address);
        }
    }
    // Keep literals in the read-only image. A list's address is that of its
    // length word, so passing a list takes one register.
    for (part, base) in parts.iter().zip(&bases) {
        out.resize(out.len().next_multiple_of(8), 0);
        for &(at, index) in &part.data {
            let target = out.len() + 8 * ix(index);
            patch(&mut out, base + at, target);
        }
        out.extend(part.words.iter().flat_map(|n| n.to_le_bytes()));
    }
    headers(&mut out, BASE + HEADERS);
    out
}
