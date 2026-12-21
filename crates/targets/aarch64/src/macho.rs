//! A dyld-loaded Mach-O with a libSystem load command and no imported symbols.
//!
//! Apple Silicon requires every executable page to be signed. The
//! signature in `__LINKEDIT` is a minimal ad-hoc SHA-256 code directory,
//! not a library dependency or a developer identity.

use faun_machine::ir::{Origin, Program};
use faun_machine::targets::SymbolTable;
use faun_machine::targets::bytes::{Bytes, len32};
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
pub(crate) const CODE_OFFSET: usize = HEADER_SIZE + COMMANDS_SIZE;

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
    /// `__DATA` in memory, which the kernel fills with zeros past the file.
    globals_size: usize,
    /// `__DATA` in the file: the pages up to the last global byte that is
    /// not zero.
    written: usize,
    linkedit: usize,
    /// `__LINKEDIT` in memory, past all of `__DATA`, from [`BASE`].
    linkedit_address: usize,
    symbols: usize,
    names: usize,
    signature: usize,
}

impl Layout {
    fn new(code: &Code, program: &Program, table: &Symbols) -> Self {
        let code_end = CODE_OFFSET + code.words.len() * 4;
        let data = code_end.next_multiple_of(16);
        let text = (data + program.data().len()).next_multiple_of(PAGE);
        let globals_size = program.globals().len().next_multiple_of(PAGE).max(PAGE);
        let written = program
            .globals()
            .iter()
            .rposition(|&byte| byte != 0)
            .map_or(0, |at| (at + 1).next_multiple_of(PAGE));
        let linkedit = text + written;
        let names = linkedit + table.entries.len();
        Self {
            code: CODE_OFFSET,
            data,
            text,
            globals: text,
            globals_size,
            written,
            linkedit,
            linkedit_address: text + globals_size,
            symbols: linkedit,
            names,
            signature: (names + table.names.len()).next_multiple_of(16),
        }
    }
}

/// A profiler and a debugger name the code by these symbols.
#[derive(Default)]
struct Symbols {
    entries: Vec<u8>,
    names: Vec<u8>,
    count: u32,
}

impl Symbols {
    fn new(code: &Code, program: &Program, requested: SymbolTable) -> Self {
        let mut table = Self::default();
        if requested == SymbolTable::Omitted {
            return table;
        }
        table.names.push(0);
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
            let offset = u32::try_from(table.names.len()).expect("small");
            table.names.push(b'_');
            table.names.extend_from_slice(name.as_bytes());
            table.names.push(0);
            table.entries.extend_from_slice(&offset.to_le_bytes());
            table.entries.push(0x0E); // N_SECT, local
            table.entries.push(1); // __text
            table.entries.extend_from_slice(&0u16.to_le_bytes());
            let address = BASE + u64::try_from(CODE_OFFSET + at * 4).expect("small");
            table.entries.extend_from_slice(&address.to_le_bytes());
            table.count += 1;
        }
        table
    }
}

pub(crate) fn image(code: &Code, program: &Program, symbols: SymbolTable) -> Vec<u8> {
    let table = Symbols::new(code, program, symbols);
    let layout = Layout::new(code, program, &table);
    let signature_size = signature_size(layout.signature);
    let mut out = Bytes::default();
    load_commands(&mut out, &layout, code, program, &table, signature_size);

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
    debug_assert_eq!(out.len(), CODE_OFFSET);
    for word in words {
        out.le32(word);
    }
    let mut bytes = out.finish();
    bytes.resize(layout.data, 0);
    bytes.extend_from_slice(program.data());
    bytes.resize(layout.text, 0);
    let globals = program.globals();
    bytes.extend_from_slice(&globals[..layout.written.min(globals.len())]);
    bytes.resize(layout.linkedit, 0);
    bytes.extend_from_slice(&table.entries);
    bytes.extend_from_slice(&table.names);
    bytes.resize(layout.signature, 0);
    let signature = signature(&bytes);
    debug_assert_eq!(signature.len(), signature_size);
    bytes.extend(signature);
    bytes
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
    header(out);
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
        "__text",
        layout.code,
        code.words.len() * 4,
        2,
        0x8000_0400,
    );
    section(out, "__const", layout.data, program.data().len(), 3, 0);
    segment(
        out,
        "__DATA",
        BASE + size(layout.globals),
        size(layout.globals_size),
        size(layout.globals),
        size(layout.written),
        3,
        3,
        0,
    );
    segment(
        out,
        "__LINKEDIT",
        BASE + size(layout.linkedit_address),
        size((layout.signature - layout.linkedit + signature_size).next_multiple_of(PAGE)),
        size(layout.linkedit),
        size(layout.signature - layout.linkedit + signature_size),
        1,
        1,
        0,
    );
    dyld_info(out);
    dylinker(out);
    libsystem(out);
    build_version(out);
    source_version(out);
    main_command(out);
    symtab(out, layout, table);
    dysymtab(out, table.count);
    code_signature_command(out, layout.signature, signature_size);
}

fn header(out: &mut Bytes) {
    out.le32(0xFEED_FACF); // MH_MAGIC_64
    out.le32(0x0100_000C); // CPU_TYPE_ARM64
    out.le32(0); // CPU_SUBTYPE_ARM64_ALL
    out.le32(2); // MH_EXECUTE
    out.le32(COMMANDS);
    out.le32(u32::try_from(COMMANDS_SIZE).expect("small"));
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

fn section(out: &mut Bytes, name: &str, address: usize, size: usize, alignment: u32, flags: u32) {
    fixed_name(out, name);
    fixed_name(out, "__TEXT");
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

fn dyld_info(out: &mut Bytes) {
    out.le32(0x8000_0022); // LC_DYLD_INFO_ONLY
    out.le32(48);
    out.bytes(&[0; 40]); // no rebases, binds, lazy binds, or exports
}

fn dylinker(out: &mut Bytes) {
    out.le32(0xE); // LC_LOAD_DYLINKER
    out.le32(32);
    out.le32(12);
    out.bytes(b"/usr/lib/dyld\0");
    out.bytes(&[0; 6]);
}

fn libsystem(out: &mut Bytes) {
    out.le32(0xC); // LC_LOAD_DYLIB
    out.le32(56);
    out.le32(24);
    out.le32(0);
    out.le32(1 << 16);
    out.le32(1 << 16);
    out.bytes(b"/usr/lib/libSystem.B.dylib\0");
    out.bytes(&[0; 5]);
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

fn main_command(out: &mut Bytes) {
    out.le32(0x8000_0028); // LC_MAIN
    out.le32(24);
    out.le64(u64::try_from(CODE_OFFSET).expect("small"));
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

/// Every symbol is local: nothing is exported, and nothing undefined.
fn dysymtab(out: &mut Bytes, locals: u32) {
    out.le32(0xB); // LC_DYSYMTAB
    out.le32(80);
    out.le32(0); // ilocalsym
    out.le32(locals);
    out.le32(locals); // iextdefsym
    out.le32(0);
    out.le32(locals); // iundefsym
    out.le32(0);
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
    for page in signed.as_chunks::<HASH_PAGE>().0 {
        out.extend_from_slice(&Sha256::digest(page));
    }
    out
}

#[cfg(test)]
mod tests {
    use faun_machine::programs;
    use faun_machine::targets::Target;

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

    /// Each `LC_SEGMENT_64`'s name, address, memory size, file offset and
    /// file size, and where `LC_CODE_SIGNATURE` says the signature lies.
    fn commands(image: &[u8]) -> (Vec<(String, [u64; 4])>, [u64; 2]) {
        let word = |at: usize| u64::from(u32::from_le_bytes(image[at..at + 4].try_into().unwrap()));
        let double = |at: usize| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
        let (mut segments, mut signature) = (Vec::new(), [0; 2]);
        let mut at = 32;
        for _ in 0..word(16) {
            match word(at) {
                0x19 => {
                    let name = String::from_utf8_lossy(&image[at + 8..at + 24]);
                    let fields = [24, 32, 40, 48].map(|field| double(at + field));
                    segments.push((name.trim_end_matches('\0').to_owned(), fields));
                }
                0x1D => signature = [word(at + 8), word(at + 12)],
                _ => {}
            }
            at += usize::try_from(word(at + 4)).unwrap();
        }
        (segments, signature)
    }

    #[test]
    fn leaves_zeroed_globals_out_of_the_file() {
        let mut program = programs::branches_on_a_flag_it_read();
        program.global(&vec![0; 100_000]);
        let image = Aarch64Macos.emit(&program);
        let (segments, [signed, signature]) = commands(&image);
        let names: Vec<&str> = segments.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["__PAGEZERO", "__TEXT", "__DATA", "__LINKEDIT"]);
        let [_, text, data, linkedit] = [0, 1, 2, 3].map(|at| segments[at].1);
        let page = 0x4000;
        // vmaddr, vmsize, fileoff, filesize
        assert_eq!(data[0], text[0] + text[1]);
        assert_eq!(data[1], 100_008u64.next_multiple_of(page));
        assert_eq!((data[2], data[3]), (text[3], page));
        assert_eq!(linkedit[0], data[0] + data[1]);
        assert_eq!(linkedit[2], data[2] + data[3]);
        assert_eq!(linkedit[2] + linkedit[3], signed + signature);
        assert_eq!(usize::try_from(signed + signature).unwrap(), image.len());
        assert!(image.len() < 100_000);
    }

    #[test]
    fn maps_no_file_for_a_program_without_globals() {
        let image = Aarch64Macos.emit(&programs::hello_world());
        let (segments, [signed, signature]) = commands(&image);
        let [_, text, data, linkedit] = [0, 1, 2, 3].map(|at| segments[at].1);
        assert_eq!((data[1], data[2], data[3]), (0x4000, text[3], 0));
        assert_eq!((linkedit[0], linkedit[2]), (data[0] + data[1], data[2]));
        assert_eq!(usize::try_from(signed + signature).unwrap(), image.len());
    }
}
