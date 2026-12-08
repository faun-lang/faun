//! A dyld-loaded Mach-O. Ordinary images load libSystem without importing
//! symbols; the `NoGFX` spike adds one eagerly bound pointer in writable data.
//!
//! Apple Silicon requires every executable page to be signed. The
//! signature in `__LINKEDIT` is a minimal ad-hoc SHA-256 code directory,
//! not a library dependency or a developer identity.

use faun_core::ir::{Origin, Program};
use faun_core::targets::SymbolTable;
use faun_core::targets::bytes::{Bytes, len32};
use sha2::{Digest, Sha256};

use crate::encode::{Code, Reloc, address_pair};

const BASE: u64 = 0x1_0000_0000;
const PAGE: usize = 0x4000;
const HASH_PAGE: usize = 0x1000;

const HEADER_SIZE: usize = 32;
const COMMANDS: u32 = 13;
const COMMANDS_SIZE: usize = 72 // __PAGEZERO
    + 72 + 80 * 2 // __TEXT, its two sections
    + 72 // __DATA
    + 72 // __LINKEDIT
    + 48 // LC_DYLD_INFO_ONLY
    + 32 // LC_LOAD_DYLINKER
    + 56 // LC_LOAD_DYLIB
    + 24 // LC_BUILD_VERSION
    + 16 // LC_SOURCE_VERSION
    + 24 // LC_MAIN
    + 24 // LC_SYMTAB
    + 80 // LC_DYSYMTAB
    + 16; // LC_CODE_SIGNATURE
const CODE_OFFSET: usize = HEADER_SIZE + COMMANDS_SIZE;
const NOGFX_PATH: &[u8] = b"@executable_path/libfaun_nogfx.dylib\0";
const NOGFX_SYMBOL: &[u8] = b"_faun_nogfx_submit_probe\0";
const NOGFX_COMMAND_SIZE: usize = (24 + NOGFX_PATH.len()).next_multiple_of(8);

const IDENTIFIER: &[u8] = b"faun-aarch64-macos\0";
const CODE_DIRECTORY_FIXED: usize = 48;
const SUPERBLOB_HEADER: usize = 20;

/// The fields are file offsets. For `__TEXT` and `__DATA`, an address is
/// [`BASE`] plus its offset.
struct Layout {
    code: usize,
    data: usize,
    text: usize,
    globals: usize,
    globals_size: usize,
    linkedit: usize,
    import: Option<usize>,
    bind: Vec<u8>,
    symbols: usize,
    names: usize,
    signature: usize,
}

impl Layout {
    fn new(code: &Code, program: &Program, table: &Symbols) -> Self {
        let dynamic = !code.nogfx.is_empty();
        let code_offset = CODE_OFFSET + if dynamic { 80 + NOGFX_COMMAND_SIZE } else { 0 };
        let code_end = code_offset + code.words.len() * 4;
        let data = code_end.next_multiple_of(16);
        let text = (data + program.data().len()).next_multiple_of(PAGE);
        let globals_prefix = if dynamic { 16 } else { 0 };
        let globals_size = (program.globals().len() + globals_prefix)
            .next_multiple_of(PAGE)
            .max(PAGE);
        let linkedit = text + globals_size;
        let import = dynamic.then_some(text);
        let bind = if dynamic { bind_nogfx() } else { Vec::new() };
        let symbols = (linkedit + bind.len()).next_multiple_of(8);
        let names = symbols + table.entries.len();
        Self {
            code: code_offset,
            data,
            text,
            globals: text + globals_prefix,
            globals_size,
            linkedit,
            import,
            bind,
            symbols,
            names,
            // The existing signer hashes whole 4 KiB pages. Cover the final
            // page of dynamic metadata without changing ordinary images.
            signature: (names + table.names.len()).next_multiple_of(if dynamic {
                HASH_PAGE
            } else {
                16
            }),
        }
    }
}

/// A profiler and a debugger name the code by these symbols.
#[derive(Default)]
struct Symbols {
    entries: Vec<u8>,
    names: Vec<u8>,
    locals: u32,
    count: u32,
}

impl Symbols {
    fn new(code: &Code, program: &Program, requested: SymbolTable) -> Self {
        let mut table = Self::default();
        if requested == SymbolTable::Omitted && code.nogfx.is_empty() {
            return table;
        }
        table.names.push(0);
        if requested != SymbolTable::Omitted {
            table.add_locals(code, program);
        }
        if !code.nogfx.is_empty() {
            let offset = len32(table.names.len());
            table.names.extend_from_slice(NOGFX_SYMBOL);
            table.entries.extend_from_slice(&offset.to_le_bytes());
            table.entries.extend_from_slice(&[1, 0]); // N_UNDF | N_EXT, NO_SECT
            table.entries.extend_from_slice(&0x0200u16.to_le_bytes()); // dylib ordinal 2
            table.entries.extend_from_slice(&0u64.to_le_bytes());
            table.count += 1;
        }
        table
    }

    fn add_locals(&mut self, code: &Code, program: &Program) {
        let code_offset = CODE_OFFSET
            + if code.nogfx.is_empty() {
                0
            } else {
                80 + NOGFX_COMMAND_SIZE
            };
        let mut starts: Vec<(String, usize)> = Vec::new();
        if code.functions.first().is_none_or(|entry| entry.word > 0) {
            starts.push(("start".to_owned(), 0));
        }
        starts.extend(code.functions.iter().map(|entry| {
            (
                program
                    .name(program.function(entry.function).name)
                    .to_owned(),
                entry.word,
            )
        }));
        for (name, at) in starts {
            let offset = u32::try_from(self.names.len()).expect("small");
            self.names.push(b'_');
            self.names.extend_from_slice(name.as_bytes());
            self.names.push(0);
            self.entries.extend_from_slice(&offset.to_le_bytes());
            self.entries.push(0x0E); // N_SECT, local
            self.entries.push(1); // __text
            self.entries.extend_from_slice(&0u16.to_le_bytes());
            let address = BASE + u64::try_from(code_offset + at * 4).expect("small");
            self.entries.extend_from_slice(&address.to_le_bytes());
            self.locals += 1;
            self.count += 1;
        }
    }
}

pub(crate) fn image(code: &Code, program: &Program, symbols: SymbolTable) -> Vec<u8> {
    let table = Symbols::new(code, program, symbols);
    let layout = Layout::new(code, program, &table);
    let signature_size = signature_size(layout.signature);
    let mut out = Bytes::default();
    load_commands(&mut out, &layout, code, program, &table, signature_size);

    debug_assert_eq!(out.len(), layout.code);
    for word in relocated_words(code, program, &layout) {
        out.le32(word);
    }
    let mut bytes = out.finish();
    bytes.resize(layout.data, 0);
    bytes.extend_from_slice(program.data());
    bytes.resize(layout.globals, 0);
    bytes.extend_from_slice(program.globals());
    bytes.resize(layout.linkedit, 0);
    bytes.extend_from_slice(&layout.bind);
    bytes.resize(layout.symbols, 0);
    bytes.extend_from_slice(&table.entries);
    bytes.extend_from_slice(&table.names);
    bytes.resize(layout.signature, 0);
    let signature = signature(&bytes);
    debug_assert_eq!(signature.len(), signature_size);
    bytes.extend(signature);
    bytes
}

fn relocated_words(code: &Code, program: &Program, layout: &Layout) -> Vec<u32> {
    let mut words = code.words.clone();
    for &Reloc { word: at, data } in &code.relocs {
        let from = BASE + u64::try_from(layout.code + at * 4).expect("small");
        let span = program.datum(data);
        let start = match span.origin {
            Origin::Data => layout.data,
            Origin::Globals => layout.globals,
        };
        let to = BASE + u64::try_from(start).expect("small") + u64::from(span.start);
        let reg = words[at] & 0x1F;
        let [adrp, add] = address_pair(reg, from, to);
        words[at] = adrp;
        words[at + 1] = add;
    }
    for &at in &code.nogfx {
        let from = BASE + u64::try_from(layout.code + 4 * at).expect("small");
        let to = BASE + u64::try_from(layout.import.expect("slot for an import")).expect("small");
        let [adrp, _add] = address_pair(16, from, to);
        words[at] = adrp;
        let slot = u32::try_from((to & 0xFFF) / 8).expect("page offset");
        words[at + 1] = 0xF940_0210 | (slot << 10); // ldr x16, [x16, #slot*8]
    }
    words
}

#[expect(clippy::too_many_lines, reason = "one call per load command")]
fn load_commands(
    out: &mut Bytes,
    layout: &Layout,
    code: &Code,
    program: &Program,
    table: &Symbols,
    signature_size: usize,
) {
    let size = |n: usize| u64::try_from(n).expect("small");
    header(out, layout.code);
    segment(out, "__PAGEZERO", 0, BASE, 0, 0, 0, 0, 0);
    segment(
        out,
        "__TEXT",
        BASE,
        size(layout.text),
        0,
        size(layout.text),
        5,
        5,
        2,
    );
    section(
        out,
        "__TEXT",
        "__text",
        layout.code,
        code.words.len() * 4,
        2,
        0x8000_0400,
    );
    section(
        out,
        "__TEXT",
        "__const",
        layout.data,
        program.data().len(),
        3,
        0,
    );
    segment(
        out,
        "__DATA",
        BASE + size(layout.text),
        size(layout.globals_size),
        size(layout.text),
        size(layout.globals_size),
        3,
        3,
        u32::from(layout.import.is_some()),
    );
    if let Some(slot) = layout.import {
        section(out, "__DATA", "__faun_import", slot, 8, 3, 0);
    }
    segment(
        out,
        "__LINKEDIT",
        BASE + size(layout.linkedit),
        size((layout.signature - layout.linkedit + signature_size).next_multiple_of(PAGE)),
        size(layout.linkedit),
        size(layout.signature - layout.linkedit + signature_size),
        1,
        1,
        0,
    );
    dyld_info(out, layout);
    dylinker(out);
    load_dylib(out, b"/usr/lib/libSystem.B.dylib\0");
    if layout.import.is_some() {
        load_dylib(out, NOGFX_PATH);
    }
    build_version(out);
    source_version(out);
    main_command(out, layout.code);
    symtab(out, layout, table);
    dysymtab(out, table);
    code_signature_command(out, layout.signature, signature_size);
}

fn header(out: &mut Bytes, code: usize) {
    out.le32(0xFEED_FACF); // MH_MAGIC_64
    out.le32(0x0100_000C); // CPU_TYPE_ARM64
    out.le32(0); // CPU_SUBTYPE_ARM64_ALL
    out.le32(2); // MH_EXECUTE
    out.le32(COMMANDS + u32::from(code != CODE_OFFSET));
    out.le32(len32(code - HEADER_SIZE));
    out.le32(0x0020_0085); // NOUNDEFS | DYLDLINK | TWOLEVEL | PIE
    out.le32(0);
}

#[expect(
    clippy::too_many_arguments,
    reason = "the fields are the segment command"
)]
fn segment(
    out: &mut Bytes,
    name: &str,
    vmaddr: u64,
    vmsize: u64,
    fileoff: u64,
    filesize: u64,
    maxprot: u32,
    initprot: u32,
    sections: u32,
) {
    out.le32(0x19); // LC_SEGMENT_64
    out.le32(72 + 80 * sections);
    fixed_name(out, name);
    out.le64(vmaddr);
    out.le64(vmsize);
    out.le64(fileoff);
    out.le64(filesize);
    out.le32(maxprot);
    out.le32(initprot);
    out.le32(sections);
    out.le32(0);
}

fn section(
    out: &mut Bytes,
    segment: &str,
    name: &str,
    address: usize,
    size: usize,
    alignment: u32,
    flags: u32,
) {
    fixed_name(out, name);
    fixed_name(out, segment);
    out.le64(BASE + u64::try_from(address).expect("small"));
    out.le64(u64::try_from(size).expect("small"));
    out.le32(u32::try_from(address).expect("small"));
    out.le32(alignment);
    out.le32(0); // reloff
    out.le32(0); // nreloc
    out.le32(flags);
    out.le32(0);
    out.le32(0);
    out.le32(0);
}

fn dyld_info(out: &mut Bytes, layout: &Layout) {
    out.le32(0x8000_0022); // LC_DYLD_INFO_ONLY
    out.le32(48);
    out.bytes(&[0; 8]); // no rebases
    out.le32(if layout.bind.is_empty() {
        0
    } else {
        len32(layout.linkedit)
    });
    out.le32(len32(layout.bind.len()));
    out.bytes(&[0; 24]); // no weak binds, lazy binds, or exports
}

/// Regular binds are applied before `LC_MAIN`. Ordinals are one-based over
/// `LC_LOAD_DYLIB`; segment indices are zero-based and include __PAGEZERO.
fn bind_nogfx() -> Vec<u8> {
    let mut bind = vec![0x12, 0x40]; // SET_DYLIB_ORDINAL_IMM 2; SET_SYMBOL_TRAILING_FLAGS_IMM 0
    bind.extend_from_slice(NOGFX_SYMBOL);
    // Bind a pointer at the first eight bytes of __DATA (segment 2, offset 0).
    bind.extend([0x51, 0x72, 0x00, 0x90, 0x00]);
    bind.resize(bind.len().next_multiple_of(8), 0);
    bind
}

fn dylinker(out: &mut Bytes) {
    out.le32(0xE); // LC_LOAD_DYLINKER
    out.le32(32);
    out.le32(12);
    out.bytes(b"/usr/lib/dyld\0");
    out.bytes(&[0; 6]);
}

fn load_dylib(out: &mut Bytes, path: &[u8]) {
    out.le32(0xC); // LC_LOAD_DYLIB
    let command_size = (24 + path.len()).next_multiple_of(8);
    out.le32(len32(command_size));
    out.le32(24);
    out.le32(0);
    out.le32(1 << 16);
    out.le32(1 << 16);
    out.bytes(path);
    out.bytes(&[0; 7][..command_size - 24 - path.len()]);
}

fn build_version(out: &mut Bytes) {
    out.le32(0x32); // LC_BUILD_VERSION
    out.le32(24);
    out.le32(1); // PLATFORM_MACOS
    out.le32(0x000B_0000); // macOS 11.0, the first Apple Silicon release
    out.le32(0x000B_0000);
    out.le32(0); // no tool records
}

fn source_version(out: &mut Bytes) {
    out.le32(0x2A); // LC_SOURCE_VERSION
    out.le32(16);
    out.le64(0);
}

fn main_command(out: &mut Bytes, code: usize) {
    out.le32(0x8000_0028); // LC_MAIN
    out.le32(24);
    out.le64(u64::try_from(code).expect("small"));
    out.le64(0); // default stack
}

fn symtab(out: &mut Bytes, layout: &Layout, table: &Symbols) {
    out.le32(0x2); // LC_SYMTAB
    out.le32(24);
    let present = table.count > 0;
    out.le32(if present { len32(layout.symbols) } else { 0 });
    out.le32(table.count);
    out.le32(if present { len32(layout.names) } else { 0 });
    out.le32(len32(table.names.len()));
}

fn dysymtab(out: &mut Bytes, table: &Symbols) {
    let locals = table.locals;
    out.le32(0xB); // LC_DYSYMTAB
    out.le32(80);
    out.le32(0); // ilocalsym
    out.le32(locals);
    out.le32(locals); // iextdefsym
    out.le32(0);
    out.le32(locals); // iundefsym
    out.le32(table.count - locals);
    out.bytes(&[0; 48]);
}

fn code_signature_command(out: &mut Bytes, offset: usize, size: usize) {
    out.le32(0x1D); // LC_CODE_SIGNATURE
    out.le32(16);
    out.le32(len32(offset));
    out.le32(len32(size));
}

fn fixed_name(out: &mut Bytes, name: &str) {
    assert!(name.len() <= 16);
    out.bytes(name.as_bytes());
    out.bytes(&[0; 16][..16 - name.len()]);
}

const fn signature_size(signed: usize) -> usize {
    SUPERBLOB_HEADER + CODE_DIRECTORY_FIXED + IDENTIFIER.len() + signed / HASH_PAGE * 32
}

fn signature(signed: &[u8]) -> Vec<u8> {
    let slots = signed.len() / HASH_PAGE;
    let directory_size = CODE_DIRECTORY_FIXED + IDENTIFIER.len() + slots * 32;
    let hash_offset = CODE_DIRECTORY_FIXED + IDENTIFIER.len();
    let mut out = Vec::with_capacity(SUPERBLOB_HEADER + directory_size);
    let be32 = |out: &mut Vec<u8>, value: usize| {
        out.extend_from_slice(&u32::try_from(value).expect("small").to_be_bytes());
    };

    out.extend_from_slice(&0xFADE_0CC0u32.to_be_bytes()); // embedded signature
    be32(&mut out, SUPERBLOB_HEADER + directory_size);
    be32(&mut out, 1); // one blob
    be32(&mut out, 0); // CSSLOT_CODEDIRECTORY
    be32(&mut out, SUPERBLOB_HEADER);

    out.extend_from_slice(&0xFADE_0C02u32.to_be_bytes()); // code directory
    be32(&mut out, directory_size);
    out.extend_from_slice(&0x0002_0100u32.to_be_bytes());
    out.extend_from_slice(&2u32.to_be_bytes()); // CS_ADHOC
    be32(&mut out, hash_offset);
    be32(&mut out, CODE_DIRECTORY_FIXED);
    be32(&mut out, 0); // special slots
    be32(&mut out, slots);
    be32(&mut out, signed.len());
    out.extend_from_slice(&[32, 2, 0, 12]); // SHA-256, 4 KiB hash pages
    be32(&mut out, 0); // spare2
    be32(&mut out, 0); // scatter offset
    out.extend_from_slice(IDENTIFIER);
    for page in signed.chunks_exact(HASH_PAGE) {
        out.extend_from_slice(&Sha256::digest(page));
    }
    out
}

#[cfg(test)]
mod tests {
    use faun_core::programs;
    use faun_core::targets::Target;

    use crate::Aarch64Macos;

    /// The 13 load commands include the code signature and the dyld entry point.
    #[test]
    fn emits_arm64_macho_header() {
        let image = Aarch64Macos
            .compile_machine_ir(&programs::hello_world())
            .unwrap();
        assert_eq!(&image[..4], &0xFEED_FACFu32.to_le_bytes());
        assert_eq!(&image[4..8], &0x0100_000Cu32.to_le_bytes());
        assert_eq!(&image[16..20], &13u32.to_le_bytes());
    }
}
