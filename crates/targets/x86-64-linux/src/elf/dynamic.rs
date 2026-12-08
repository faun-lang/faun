//! Loader metadata for the one `NoGFX` probe import. All pointers in the
//! tables are image-relative; the ELF loader fills the writable Faun slot.

use super::{ALIGN, EHDR_LEN, Layout, PAGE, PHDR_LEN, READ, Segment, WRITE, as64};
use faun_core::ir::{DataId, Origin, Program};
use faun_core::targets::bytes::{Bytes, len32};

pub(super) const HEADERS: usize = 4; // PHDR, INTERP, DYNAMIC, metadata LOAD
const INTERP: &[u8] = b"/lib64/ld-linux-x86-64.so.2\0";
const SONAME: &[u8] = b"libfaun_nogfx.so\0";
const ORIGIN: &[u8] = b"$ORIGIN\0";
const SYMBOL: &[u8] = b"faun_nogfx_submit_probe\0";
const SYMBOL_SIZE: u64 = 24;
const RELOCATION_SIZE: u64 = 24;

pub(super) struct Tail {
    offset: usize,
    bytes: Vec<u8>,
}

impl Tail {
    pub(super) const fn end(&self) -> usize {
        self.offset + self.bytes.len()
    }

    pub(super) fn write(self, out: &mut Bytes, after_globals: usize) {
        out.bytes(&vec![0; self.offset - after_globals]);
        out.bytes(&self.bytes);
    }
}

pub(super) fn attach(layout: &mut Layout, program: &Program, slot: DataId, end: usize) -> Tail {
    let offset = end.next_multiple_of(PAGE);
    let base = (layout.globals_at + program.globals().len()).next_multiple_of(PAGE);
    let span = program.datum(slot);
    assert_eq!(span.origin, Origin::Globals);
    let relocation = layout.globals_at + usize::try_from(span.start).expect("slot offset");

    let tables = Tables::new(base, relocation);
    // The interpreter is named before the loadable segments, and the loader
    // uses PT_PHDR to compute the bias of this position-independent image.
    layout.segments.insert(
        0,
        segment(
            6,
            READ,
            usize::from(EHDR_LEN),
            usize::from(EHDR_LEN),
            (layout.segments.len() + HEADERS) * usize::from(PHDR_LEN),
        ),
    );
    layout
        .segments
        .insert(1, segment(3, READ, offset, base, INTERP.len()));
    layout
        .segments
        .push(segment(1, READ | WRITE, offset, base, tables.bytes.len()));
    layout.segments.push(segment(
        2,
        READ | WRITE,
        offset + tables.dynamic,
        base + tables.dynamic,
        tables.bytes.len() - tables.dynamic,
    ));
    Tail {
        offset,
        bytes: tables.bytes,
    }
}

fn segment(kind: u32, flags: u32, offset: usize, base: usize, size: usize) -> Segment {
    Segment {
        kind,
        flags,
        start: len32(offset),
        vaddr: len32(base),
        file_len: len32(size),
        memory_len: len32(size),
    }
}

struct Tables {
    bytes: Vec<u8>,
    dynamic: usize,
}

impl Tables {
    fn new(base: usize, relocation: usize) -> Self {
        let mut out = Bytes::default();
        out.bytes(INTERP);
        let strings = INTERP.len();
        out.byte(0);
        let needed = 1;
        out.bytes(SONAME);
        let origin = needed + SONAME.len();
        out.bytes(ORIGIN);
        let name = origin + ORIGIN.len();
        out.bytes(SYMBOL);
        let string_len = name + SYMBOL.len();
        let symbols = padded(&mut out, strings + string_len);
        out.bytes(&[0; 24]); // local null symbol
        out.le32(len32(name));
        out.byte(0x12); // global function
        out.byte(0);
        out.le16(0); // undefined
        out.le64(0);
        out.le64(0);
        let hash = symbols + 48;
        for word in [1, 2, 1, 0, 0] {
            out.le32(word);
        }
        let rela = padded(&mut out, hash + 20);
        out.le64(as64(relocation));
        out.le64((1 << 32) | 6); // symbol 1, R_X86_64_GLOB_DAT
        out.le64(0);
        let dynamic = rela + 24;
        entries(
            &mut out,
            base,
            [hash, strings, symbols, rela],
            [needed, origin, string_len],
        );
        Self {
            bytes: out.finish(),
            dynamic,
        }
    }
}

fn entries(
    out: &mut Bytes,
    base: usize,
    [hash, strings, symbols, rela]: [usize; 4],
    [needed, origin, string_len]: [usize; 3],
) {
    for (tag, value) in [
        (1, as64(needed)), // DT_NEEDED
        (4, as64(base + hash)),
        (5, as64(base + strings)),
        (6, as64(base + symbols)),
        (7, as64(base + rela)),
        (8, RELOCATION_SIZE),
        (9, RELOCATION_SIZE),
        (10, as64(string_len)),
        (11, SYMBOL_SIZE),
        (29, as64(origin)),         // DT_RUNPATH
        (0x6fff_fffb, 0x0800_0001), // DT_FLAGS_1: PIE | NOW
        (0, 0),
    ] {
        out.le64(tag);
        out.le64(value);
    }
}

fn padded(out: &mut Bytes, at: usize) -> usize {
    let aligned = at.next_multiple_of(ALIGN);
    out.bytes(&[0; ALIGN][..aligned - at]);
    aligned
}
