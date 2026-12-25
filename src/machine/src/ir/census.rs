//! Instruments a program so that it writes an [`Event`] each time its heap
//! hands out, takes back or extends a block.
//!
//! Releases include direct returns from regions and cell runs. The caller of
//! the allocator records an acquisition, so its fast and slow paths write the
//! same event.

pub mod code;

use super::natural::SizeWord;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, Builder, Class, Exit, FunctionId, Offset, Op, Program, Relation, Returns, Terminator,
    ValueId, Width,
};
use crate::targets::{Accepted, Legalized, Target};
use Class::{Address as A, Word as W};

/// What an instrumented program writes. Each event is five little-endian
/// words: its kind, then its fields in order, then zeros.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The program has ended. No event follows it.
    End,
    /// `site` is an index into the names that [`prepare`] returns.
    Acquire {
        site: u64,
        block: u64,
        requested: u64,
        granted: u64,
    },
    Release {
        block: u64,
    },
    /// `extended` is the block's new address, or `None` if the heap couldn't
    /// extend it.
    Extend {
        block: u64,
        extended: Option<u64>,
        requested: u64,
        granted: u64,
    },
    /// The heap took `bytes` from the system to divide into blocks.
    Arena {
        bytes: u64,
    },
}

const END: u64 = 0;
const ACQUIRE: u64 = 1;
const RELEASE: u64 = 2;
const EXTEND: u64 = 3;
const ARENA: u64 = 4;

impl Event {
    pub const WORDS: usize = 5;
    pub const BYTES: usize = 8 * Self::WORDS;

    /// Reads one event. Returns `None` if no program writes these bytes.
    #[must_use]
    pub fn decode(bytes: &[u8; Self::BYTES]) -> Option<Self> {
        let mut words = [0; Self::WORDS];
        for (word, bytes) in words.iter_mut().zip(bytes.as_chunks().0) {
            *word = u64::from_le_bytes(*bytes);
        }
        Some(match words {
            [END, 0, 0, 0, 0] => Self::End,
            [ACQUIRE, site, block, requested, granted] => Self::Acquire {
                site,
                block,
                requested,
                granted,
            },
            [RELEASE, block, 0, 0, 0] => Self::Release { block },
            [EXTEND, block, extended, requested, granted] => Self::Extend {
                block,
                extended: (extended != 0).then_some(extended),
                requested,
                granted,
            },
            [ARENA, bytes, 0, 0, 0] => Self::Arena { bytes },
            _ => return None,
        })
    }
}

/// The size from which a block has a mapping of its own.
pub const MAPPED: u64 = super::natural::LARGE_BYTES;
/// A mapping is a whole number of pages.
pub const PAGE: u64 = super::natural::PAGE;
const BUFFER: u64 = 4000;

/// Prepare an x86-64 Linux program and its table of physical request sites.
///
/// # Errors
/// Returns target preparation or validation errors.
pub fn prepare(
    target: &dyn Target,
    mut program: Program,
    fd: u64,
) -> Result<(Accepted<'_>, Vec<String>), String> {
    if target.name() != "x86_64-linux" {
        return Err("census requires x86_64-linux".into());
    }
    let emit = writer(&mut program, fd);
    program.census = Some(emit);
    let watch: super::Watch<'_> = &mut |_, _| {};
    let mut legalized = Legalized::of(target, &program, None, &mut *watch)?;
    let (program, sites) = instrument(&legalized.program, emit);
    legalized.program = program;
    Ok((legalized.optimize(watch)?, sites))
}

fn instrument(source: &Program, emit: FunctionId) -> (Program, Vec<String>) {
    let mut pass = Census {
        caller: source.entry(),
        sites: Vec::new(),
        emit,
    };
    let out = rewrite::rebuild(source, &mut pass);
    (out, pass.sites)
}

// A batch of events fits in Linux PIPE_BUF.
fn writer(p: &mut Program, fd: u64) -> FunctionId {
    let write = p.external("write!", &[W, A, W], Returns::Values(&[W]));
    let exit = p.external("exit!", &[W], Returns::Never);
    let buffer = p.global(&[0; 4008]);
    let record = p.declare("census.record", &[W; Event::WORDS], &[]);
    p.define(record, |b, args| {
        let base = b.address_of(buffer);
        let used = b.load(Width::Word, base, Offset::Words(0));
        let start = b.convert(W, base);
        let pos = b.binary(Binary::Add, start, used);
        let at = b.convert(A, pos);
        for (i, &arg) in (1..).zip(args) {
            b.store(Width::Word, at, Offset::Words(i), arg);
        }
        let bytes = b.constant(W, 40);
        let next = b.binary(Binary::Add, used, bytes);
        let limit = b.constant(W, BUFFER);
        let full = b.compare(Relation::Equal, next, limit);
        let zero = b.constant(W, 0);
        let end = b.compare(Relation::Equal, args[0], zero);
        let flush = b.binary(Binary::Or, full, end);
        b.exit_unless(flush, |b| {
            b.store(Width::Word, base, Offset::Words(0), next);
            b.ret(&[]);
        });
        let fd = b.constant(W, fd);
        let eight = b.constant(W, 8);
        let first = b.binary(Binary::Add, start, eight);
        let data = b.convert(A, first);
        let sent = b.call_one(write, &[fd, data, next]);
        let ok = b.compare(Relation::Equal, sent, next);
        b.exit_unless(ok, |b| {
            let status = b.constant(W, 125);
            b.call(exit, &[status]);
        });
        b.store(Width::Word, base, Offset::Words(0), zero);
        b.ret(&[]);
    });
    record
}

impl Builder<'_> {
    pub(super) fn census_free(&mut self, block: ValueId) {
        if let Some(emit) = self.census() {
            let kind = self.constant(W, RELEASE);
            let ptr = self.convert(W, block);
            let zero = self.constant(W, 0);
            let size = self.load(Width::Word, block, Offset::Words(0));
            // Static input and temporary buffers have a zero block size.
            self.when(size, |b| {
                b.call(emit, &[kind, ptr, zero, zero, zero]);
            });
        }
    }
    pub(super) fn census_arena(&mut self, bytes: ValueId) {
        if let Some(emit) = self.census() {
            let kind = self.constant(W, ARENA);
            let zero = self.constant(W, 0);
            self.call(emit, &[kind, bytes, zero, zero, zero]);
        }
    }
}

/// A routine that never returns ends the program, so a census is written
/// before it is called.
fn ends_program(function: &super::model::Function) -> bool {
    function.external().is_some() && function.returns == Returns::Never
}

struct Census {
    caller: FunctionId,
    sites: Vec<String>,
    emit: FunctionId,
}

impl Census {
    fn finish(&self, b: &mut Builder) {
        let zero = b.constant(W, END);
        b.call(self.emit, &[zero; Event::WORDS]);
    }

    fn call(
        &mut self,
        r: &Rebuild,
        b: &mut Builder,
        f: FunctionId,
        args: super::Range,
    ) -> Option<Vec<ValueId>> {
        let p = r.source();
        let function = p.function(f);
        let name = p.name(function.name);
        if ends_program(function) && self.caller != self.emit {
            self.finish(b);
        }
        // Runtime helpers are declared during legalization, after the writer.
        if f.index() <= self.emit.index() {
            return None;
        }
        let caller = p.name(p.function(self.caller).name);
        match name {
            "nat.extend" => {
                let args = r.args(args);
                let block = b.call_one(f, &args);
                self.extension(b, &args, block);
                Some(vec![block])
            }
            // Attribute workspace misses to the caller of seq.small.
            "nat.allocate" if caller == "seq.small" => None,
            "nat.allocate" | "nat.cell" | "seq.small" => {
                let args = r.args(args);
                let values = b.call(f, &args);
                let site = self.site(b, caller);
                let mask = (name == "nat.cell").then(|| match p.kept_heap.map(|h| h.sizes) {
                    Some(SizeWord::Shared { size }) => size,
                    _ => u64::MAX,
                });
                self.acquisition(
                    b,
                    Request {
                        site,
                        mask,
                        cap: args[0],
                        block: values[0],
                    },
                );
                Some(values)
            }
            _ => None,
        }
    }

    fn site(&mut self, b: &mut Builder, caller: &str) -> ValueId {
        let id = u64::try_from(self.sites.len()).expect("site index fits a word");
        self.sites.push(caller.to_owned());
        b.constant(W, id)
    }

    fn extension(&self, b: &mut Builder, args: &[ValueId], block: ValueId) {
        let old = b.convert(W, args[0]);
        let header = b.constant(W, 24);
        let requested = b.binary(Binary::Add, header, args[1]);
        let granted = b.if_(
            block,
            &[W],
            |b| {
                let at = b.convert(A, block);
                let size = b.load(Width::Word, at, Offset::Words(0));
                b.yield_(&[size]);
            },
            |b| {
                let zero = b.constant(W, 0);
                b.yield_(&[zero]);
            },
        )[0];
        let kind = b.constant(W, EXTEND);
        b.call(self.emit, &[kind, old, block, requested, granted]);
    }

    fn acquisition(&self, b: &mut Builder, request: Request) {
        let Request {
            site,
            block,
            mask,
            cap,
        } = request;
        let ptr = b.convert(W, block);
        let granted = b.load(Width::Word, block, Offset::Words(0));
        let (requested, granted) = if let Some(mask) = mask {
            let mask = b.constant(W, mask);
            (
                b.binary(Binary::And, mask, cap),
                b.binary(Binary::And, granted, mask),
            )
        } else {
            let header = b.constant(W, 24);
            (b.binary(Binary::Add, header, cap), granted)
        };
        let kind = b.constant(W, ACQUIRE);
        b.when(granted, |b| {
            b.call(self.emit, &[kind, site, ptr, requested, granted]);
        });
    }
}

#[derive(Clone, Copy)]
struct Request {
    site: ValueId,
    block: ValueId,
    mask: Option<u64>,
    cap: ValueId,
}

impl Pass for Census {
    fn enter(
        &mut self,
        _: &Rebuild,
        _: &mut Builder,
        function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        self.caller = function;
        params.to_vec()
    }
    fn op(&mut self, r: &Rebuild, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Call { function, args, .. } = op
            && let Some(value) = self.call(r, b, function, args)
        {
            r.stand(results, &value);
            return true;
        }
        false
    }
    fn exit(&mut self, r: &Rebuild, b: &mut Builder, t: Terminator) -> bool {
        if let Exit::TailCall(f) = t.exit
            && let Some(value) = self.call(r, b, f, t.values)
        {
            b.ret(&value);
            return true;
        }
        if t.exit == Exit::Return && self.caller == r.source().entry() {
            self.finish(b);
        }
        false
    }
}
