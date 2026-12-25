//! A dyld-loaded Mach-O that loads libSystem, and the libraries of any
//! functions it imports, which dyld binds into a table in `__DATA`.
//!
//! Apple Silicon requires every executable page to be signed. The
//! signature in `__LINKEDIT` is a minimal ad-hoc SHA-256 code directory,
//! not a library dependency or a developer identity.

use faun_machine::ir::{DataId, Origin, Program};
use faun_machine::targets::SymbolTable;
use faun_machine::targets::bytes::{Bytes, len32};
use sha2::{Digest, Sha256};

use crate::encode::{Code, Reloc, address_pair};
use crate::import::{Imports, Library};

const BASE: u64 = 0x1_0000_0000;
const PAGE: usize = 0x4000;
const HASH_PAGE: usize = 0x1000;

const HEADER_SIZE: usize = 32;
/// The commands every image has, each library it loads aside.
const COMMANDS: u32 = 12;
const COMMANDS_SIZE: usize = 72 // __PAGEZERO
    + 72 + 80 * 2 // __TEXT, its two sections
    + 72 // __DATA
    + 72 // __LINKEDIT
    + 48 // LC_DYLD_INFO_ONLY
    + 32 // LC_LOAD_DYLINKER
    + 24 // LC_BUILD_VERSION
    + 16 // LC_SOURCE_VERSION
    + 24 // LC_MAIN
    + 24 // LC_SYMTAB
    + 80 // LC_DYSYMTAB
    + 16; // LC_CODE_SIGNATURE

/// Every load command's size is a multiple of eight, so the code is aligned
/// to eight, as its literals need, whichever libraries are loaded.
pub(crate) const CODE_ALIGNMENT: usize = 8;

/// The imports a program calls, and the global dyld writes their addresses
/// to.
#[derive(Clone, Copy)]
pub(crate) struct Bound<'a> {
    pub(crate) imports: &'a Imports,
    pub(crate) table: DataId,
}

/// The libraries an image loads: libSystem, and those of its imports.
fn libraries(bound: Option<Bound>) -> Vec<Library> {
    bound.map_or_else(|| vec![Library::System], |bound| bound.imports.libraries())
}

const fn dylib_size(library: Library) -> usize {
    (24 + library.path().len() + 1).next_multiple_of(CODE_ALIGNMENT)
}

/// `__DATA`'s one section, which an image that binds imports names so that
/// tools find the slots dyld binds in a section, as they expect.
const DATA_SECTION: usize = 80;

fn commands_size(bound: Option<Bound>) -> usize {
    let data_section = if bound.is_some() { DATA_SECTION } else { 0 };
    COMMANDS_SIZE + data_section + libraries(bound).into_iter().map(dylib_size).sum::<usize>()
}

fn code_offset(bound: Option<Bound>) -> usize {
    HEADER_SIZE + commands_size(bound)
}

const IDENTIFIER: &[u8] = b"faun-aarch64-macos\0";
const CODE_DIRECTORY_FIXED: usize = 48;
const SUPERBLOB_HEADER: usize = 20;

/// The fields are file offsets. For `__TEXT` and `__DATA`, an address is
/// [`BASE`] plus its offset.
struct Layout {
    code: usize,
    /// dyld's opcodes binding each import's slot.
    binds: usize,
    /// Where the slots end, from the start of the globals.
    table_end: usize,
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
    fn new(
        code: &Code,
        program: &Program,
        table: &Symbols,
        bound: Option<Bound>,
        binds: &[u8],
    ) -> Self {
        let code_offset = code_offset(bound);
        let code_end = code_offset + code.words.len() * 4;
        let data = code_end.next_multiple_of(16);
        let text = (data + program.data().len()).next_multiple_of(PAGE);
        let globals_size = program.globals().len().next_multiple_of(PAGE).max(PAGE);
        // The slots dyld binds are in the file, in `__DATA`'s section.
        let table_end = bound.map_or(0, |bound| {
            let span = program.datum(bound.table);
            usize::try_from(span.start).expect("small") + bound.imports.functions.len() * 8
        });
        let written = program
            .globals()
            .iter()
            .rposition(|&byte| byte != 0)
            .map_or(0, |at| at + 1)
            .max(table_end)
            .next_multiple_of(PAGE);
        let linkedit = text + written;
        let symbols = linkedit + binds.len();
        let names = symbols + table.entries.len();
        Self {
            code: code_offset,
            binds: linkedit,
            table_end,
            data,
            text,
            globals: text,
            globals_size,
            written,
            linkedit,
            linkedit_address: text + globals_size,
            symbols,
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
    fn new(code: &Code, program: &Program, requested: SymbolTable, code_offset: usize) -> Self {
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
            let address = BASE + u64::try_from(code_offset + at * 4).expect("small");
            table.entries.extend_from_slice(&address.to_le_bytes());
            table.count += 1;
        }
        table
    }
}

pub(crate) fn image(
    code: &Code,
    program: &Program,
    symbols: SymbolTable,
    bound: Option<Bound>,
) -> Vec<u8> {
    let table = Symbols::new(code, program, symbols, code_offset(bound));
    let binds = bound.map(|bound| binds(program, bound)).unwrap_or_default();
    let layout = Layout::new(code, program, &table, bound, &binds);
    let signature_size = signature_size(layout.signature);
    let mut out = Bytes::default();
    let commands = Commands {
        layout: &layout,
        code,
        program,
        table: &table,
        bound,
        binds: binds.len(),
        signature_size,
    };
    load_commands(&mut out, &commands);
    debug_assert_eq!(out.len(), layout.code);
    for word in relocated(code, program, &layout) {
        out.le32(word);
    }
    let mut bytes = out.finish();
    bytes.resize(layout.data, 0);
    bytes.extend_from_slice(program.data());
    bytes.resize(layout.text, 0);
    let globals = program.globals();
    bytes.extend_from_slice(&globals[..layout.written.min(globals.len())]);
    bytes.resize(layout.linkedit, 0);
    bytes.extend_from_slice(&binds);
    bytes.extend_from_slice(&table.entries);
    bytes.extend_from_slice(&table.names);
    bytes.resize(layout.signature, 0);
    let signature = signature(&bytes);
    debug_assert_eq!(signature.len(), signature_size);
    bytes.extend(signature);
    bytes
}

/// The code, with each address of data it computes where the layout puts
/// that data.
fn relocated(code: &Code, program: &Program, layout: &Layout) -> Vec<u32> {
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
    words
}

/// dyld's opcodes that write each import's address to its slot of the
/// table, from the libraries [`Imports::libraries`] lists.
fn binds(program: &Program, bound: Bound) -> Vec<u8> {
    const SET_DYLIB_ORDINAL_IMM: u8 = 0x10;
    const SET_SYMBOL_TRAILING_FLAGS_IMM: u8 = 0x40;
    const SET_TYPE_POINTER: u8 = 0x51;
    const SET_SEGMENT_AND_OFFSET_ULEB: u8 = 0x70;
    const DO_BIND: u8 = 0x90;
    const DATA_SEGMENT: u8 = 2;
    let span = program.datum(bound.table);
    debug_assert_eq!(span.origin, Origin::Globals);
    let mut out = Vec::new();
    for (at, &import) in bound.imports.functions.iter().enumerate() {
        let ordinal = bound.imports.ordinal(import);
        debug_assert!(ordinal < 16);
        out.push(SET_DYLIB_ORDINAL_IMM | ordinal);
        out.push(SET_SYMBOL_TRAILING_FLAGS_IMM);
        out.extend_from_slice(import.symbol().as_bytes());
        out.push(0);
        out.push(SET_TYPE_POINTER);
        out.push(SET_SEGMENT_AND_OFFSET_ULEB | DATA_SEGMENT);
        uleb(
            &mut out,
            u64::from(span.start) + u64::try_from(at * 8).expect("small"),
        );
        out.push(DO_BIND);
    }
    out.push(0); // BIND_OPCODE_DONE
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

fn uleb(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let byte = u8::try_from(value & 0x7F).expect("seven bits");
        value >>= 7;
        if value == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

/// What the load commands describe.
struct Commands<'a> {
    layout: &'a Layout,
    code: &'a Code,
    program: &'a Program,
    table: &'a Symbols,
    bound: Option<Bound<'a>>,
    binds: usize,
    signature_size: usize,
}

#[expect(clippy::too_many_lines, reason = "one call per load command")]
fn load_commands(out: &mut Bytes, commands: &Commands) {
    let &Commands {
        layout,
        code,
        program,
        table,
        bound,
        binds,
        signature_size,
    } = commands;
    let size = |n: usize| u64::try_from(n).expect("small");
    header(out, bound);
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
        ["__text", "__TEXT"],
        layout.code,
        code.words.len() * 4,
        2,
        0x8000_0400,
    );
    section(
        out,
        ["__const", "__TEXT"],
        layout.data,
        program.data().len(),
        3,
        0,
    );
    segment(
        out,
        "__DATA",
        BASE + size(layout.globals),
        size(layout.globals_size),
        size(layout.globals),
        size(layout.written),
        3,
        3,
        u32::from(bound.is_some()),
    );
    if bound.is_some() {
        section(
            out,
            ["__data", "__DATA"],
            layout.globals,
            layout.table_end,
            3,
            0,
        );
    }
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
    dyld_info(out, layout.binds, binds);
    dylinker(out);
    for library in libraries(bound) {
        dylib(out, library);
    }
    build_version(out);
    source_version(out);
    main_command(out, layout.code);
    symtab(out, layout, table);
    dysymtab(out, table.count);
    code_signature_command(out, layout.signature, signature_size);
}

fn header(out: &mut Bytes, bound: Option<Bound>) {
    const NOUNDEFS: u32 = 0x1;
    const DYLDLINK_TWOLEVEL_PIE: u32 = 0x0020_0084;
    let libraries = u32::try_from(libraries(bound).len()).expect("few");
    out.le32(0xFEED_FACF); // MH_MAGIC_64
    out.le32(0x0100_000C); // CPU_TYPE_ARM64
    out.le32(0); // CPU_SUBTYPE_ARM64_ALL
    out.le32(2); // MH_EXECUTE
    out.le32(COMMANDS + libraries);
    out.le32(u32::try_from(commands_size(bound)).expect("small"));
    out.le32(if bound.is_some() {
        DYLDLINK_TWOLEVEL_PIE
    } else {
        DYLDLINK_TWOLEVEL_PIE | NOUNDEFS
    });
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

/// A section named `[section, segment]`.
fn section(
    out: &mut Bytes,
    [name, segment]: [&str; 2],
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

/// Binds only, at `binds` in the file: no rebases, lazy binds or exports.
fn dyld_info(out: &mut Bytes, binds: usize, size: usize) {
    out.le32(0x8000_0022); // LC_DYLD_INFO_ONLY
    out.le32(48);
    out.bytes(&[0; 8]);
    out.le32(if size == 0 { 0 } else { len32(binds) });
    out.le32(len32(size));
    out.bytes(&[0; 24]);
}

fn dylinker(out: &mut Bytes) {
    out.le32(0xE); // LC_LOAD_DYLINKER
    out.le32(32);
    out.le32(12);
    out.bytes(b"/usr/lib/dyld\0");
    out.bytes(&[0; 6]);
}

fn dylib(out: &mut Bytes, library: Library) {
    let size = dylib_size(library);
    let path = library.path().as_bytes();
    out.le32(0xC); // LC_LOAD_DYLIB
    out.le32(len32(size));
    out.le32(24);
    out.le32(0);
    out.le32(1 << 16);
    out.le32(1 << 16);
    out.bytes(path);
    out.bytes(&vec![0; size - 24 - path.len()]);
}

/// macOS 15.4, the first whose `open` has `O_RESOLVE_BENEATH`. An older one
/// ignores the flag, and this version too: dyld reads it only to explain a
/// failure to load, and the kernel does not check it.
///
/// From an SDK of 26 on, dyld requires an `LC_UUID` as well.
const VERSION: u32 = 0x000F_0400;

fn build_version(out: &mut Bytes) {
    out.le32(0x32); // LC_BUILD_VERSION
    out.le32(24);
    out.le32(1); // PLATFORM_MACOS
    out.le32(VERSION); // the oldest that runs it
    out.le32(VERSION); // the SDK, whose rules dyld holds the image to
    out.le32(0); // no tool records
}

fn source_version(out: &mut Bytes) {
    out.le32(0x2A); // LC_SOURCE_VERSION
    out.le32(16);
    out.le64(0);
}

fn main_command(out: &mut Bytes, offset: usize) {
    out.le32(0x8000_0028); // LC_MAIN
    out.le32(24);
    out.le64(u64::try_from(offset).expect("small"));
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
    use faun_machine::ir::{Class, Program, Returns};
    use faun_machine::programs;
    use faun_machine::programs::image;
    use faun_machine::targets::{SymbolTable, compile};

    use crate::Aarch64Macos;

    /// The 13 load commands include the code signature and the dyld entry point.
    #[test]
    fn emits_arm64_macho_header() {
        let image = compile(
            &Aarch64Macos,
            &programs::hello_world(),
            SymbolTable::Omitted,
        )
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
        let image = image(&Aarch64Macos, &program);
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

    /// Each `LC_LOAD_DYLIB`'s path, and the bind opcodes' file offset and
    /// size.
    fn libraries_and_binds(image: &[u8]) -> (Vec<String>, [usize; 2]) {
        let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
        let (mut libraries, mut binds) = (Vec::new(), [0; 2]);
        let mut at = 32;
        for _ in 0..word(16) {
            match word(at) {
                0xC => {
                    let size = usize::try_from(word(at + 4)).unwrap();
                    let path = &image[at + 24..at + size];
                    let end = path.iter().position(|&byte| byte == 0).unwrap();
                    libraries.push(String::from_utf8_lossy(&path[..end]).into_owned());
                }
                0x8000_0022 => {
                    binds = [at + 16, at + 20].map(|field| usize::try_from(word(field)).unwrap());
                }
                _ => {}
            }
            at += usize::try_from(word(at + 4)).unwrap();
        }
        (libraries, binds)
    }

    #[test]
    fn binds_the_functions_a_program_calls_from_their_libraries() {
        let (mut program, main) = Program::new("main");
        let pool = program.external("pool!", &[], Returns::Values(&[Class::Word]));
        let exit = program.external("exit!", &[Class::Word], Returns::Never);
        program.define(main, |b, _| {
            let pushed = b.call_one(pool, &[]);
            b.call(exit, &[pushed]);
        });
        let image = image(&Aarch64Macos, &program);
        let (libraries, [at, size]) = libraries_and_binds(&image);
        assert_eq!(
            libraries,
            [
                "/usr/lib/libSystem.B.dylib",
                "/usr/lib/libobjc.A.dylib",
                "/System/Library/Frameworks/AppKit.framework/Versions/C/AppKit",
            ]
        );
        let binds = &image[at..at + size];
        let symbol = b"_objc_autoreleasePoolPush\0";
        assert!(binds.windows(symbol.len()).any(|bytes| bytes == symbol));
        // libobjc is the second library loaded.
        assert_eq!(binds[0], 0x12);
        let flags = u32::from_le_bytes(image[24..28].try_into().unwrap());
        assert_eq!(
            flags & 1,
            0,
            "an image that binds imports has undefined symbols"
        );
    }

    #[test]
    fn binds_nothing_for_a_program_that_calls_no_library() {
        let image = image(&Aarch64Macos, &programs::hello_world());
        let (libraries, [at, size]) = libraries_and_binds(&image);
        assert_eq!(libraries, ["/usr/lib/libSystem.B.dylib"]);
        assert_eq!([at, size], [0, 0]);
    }

    #[test]
    fn maps_no_file_for_a_program_without_globals() {
        let image = image(&Aarch64Macos, &programs::hello_world());
        let (segments, [signed, signature]) = commands(&image);
        let [_, text, data, linkedit] = [0, 1, 2, 3].map(|at| segments[at].1);
        assert_eq!((data[1], data[2], data[3]), (0x4000, text[3], 0));
        assert_eq!((linkedit[0], linkedit[2]), (data[0] + data[1], data[2]));
        assert_eq!(usize::try_from(signed + signature).unwrap(), image.len());
    }
}
