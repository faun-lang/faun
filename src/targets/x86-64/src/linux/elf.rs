//! Writes the ELF header, the program headers, then the segments they
//! describe.
//!
//! In a program with naturals, the data and the globals each start on a word,
//! so an object in them has the even address a natural's must have, and the
//! data does where the code loads constants from it. Nothing else is padded. Section headers and a `.symtab` are written only for
//! [`SymbolTable::Written`], so `perf` and `objdump -d` can name functions.
//! With them goes [DWARF](crate::linux::dwarf) for each function that has a site,
//! so a debugger can show where source defines it.
//! Every address is a displacement within one mapping, so `ET_DYN` needs no
//! `PT_DYNAMIC`, relocation processing or interpreter. An absolute immediate
//! is two bytes shorter but needs a fixed load address.

use crate::Code;
use faun_machine::ir::{Origin, Program};
use faun_machine::targets::SymbolTable;
use faun_machine::targets::bytes::{Bytes, len32};

use crate::linux::dwarf::{self, Defined, Dwarf, Run};

pub(crate) const EHDR_LEN: u16 = 64;
pub(crate) const PHDR_LEN: u16 = 56;
const SHDR_LEN: u16 = 64;
const SYM_LEN: u64 = 24;
const PAGE_SIZE: u64 = 0x1000;
const PAGE: usize = 0x1000;
const ALIGN: usize = 8;

/// `p_flags`.
const READ: u32 = 4;
const WRITE: u32 = 2;
const EXECUTE: u32 = 1;

struct Segment {
    flags: u32,
    start: u32,
    file_len: u32,
    memory_len: u32,
    /// Equals the file offset for every segment but the writable one.
    vaddr: u32,
}

pub(crate) fn image(code: &Code, program: &Program, symbols: SymbolTable) -> Vec<u8> {
    let layout = Layout::new(code, program);
    let end = layout.data + program.data().len();
    let sections = match symbols {
        SymbolTable::Omitted => None,
        SymbolTable::Written => Some(Sections::new(code, program, layout.text, end)),
    };
    let mut out = Bytes::default();

    header(&mut out, &layout, sections.as_ref());
    for segment in &layout.segments {
        program_header(&mut out, segment);
    }
    out.bytes(&vec![0; layout.globals - out.len()]);
    out.bytes(&program.globals()[..layout.initialized]);
    out.bytes(&relocated(code, &layout, program));
    out.bytes(&vec![0; layout.data - layout.text - code.bytes.len()]);
    out.bytes(program.data());
    if let Some(sections) = &sections {
        sections.write(&mut out, code.bytes.len());
    }

    out.finish()
}

struct Sections {
    /// In the order of their code in the text.
    functions: Vec<Symbol>,
    /// This and the next five fields are file offsets.
    text: usize,
    end: usize,
    symtab: usize,
    strtab: usize,
    shstrtab: usize,
    /// Follows the section names in the file.
    debug: Option<Dwarf>,
    headers: usize,
    names: Vec<u8>,
}

#[derive(Clone, Debug)]
struct Symbol {
    name: String,
    from: usize,
    to: usize,
}

/// `e_shoff`, `e_shnum` and `e_shstrndx`.
#[derive(Clone, Copy, Debug, Default)]
struct HeaderFields {
    shoff: u64,
    shnum: u16,
    shstrndx: u16,
}

const SECTION_NAMES: &[u8] = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
const TEXT_NAME: u32 = 1;
const SYMTAB_NAME: u32 = 7;
const STRTAB_NAME: u32 = 15;
const SHSTRTAB_NAME: u32 = 23;
const DEBUG_SECTION_NAMES: &[u8] = b".debug_abbrev\0.debug_info\0.debug_line\0";
const DEBUG_ABBREV_NAME: u32 = 33;
const DEBUG_INFO_NAME: u32 = 47;
const DEBUG_LINE_NAME: u32 = 59;

impl Sections {
    fn new(code: &Code, program: &Program, text: usize, end: usize) -> Self {
        let functions = Self::symbols(code, program);
        let mut names = vec![0];
        for Symbol { name, .. } in &functions {
            names.extend_from_slice(name.as_bytes());
            names.push(0);
        }
        let symtab = end.next_multiple_of(ALIGN);
        let count = u64::try_from(functions.len() + 1).expect("a count of functions");
        let symtab_len = usize::try_from(count * SYM_LEN).expect("a symbol table in memory");
        let strtab = symtab + symtab_len;
        let shstrtab = strtab + names.len();
        let defined = Self::defined(code, program, text);
        let debug = dwarf::describe(&defined, &Self::runs(code, program, text));
        let debug_len = debug.as_ref().map_or(0, |debug| {
            DEBUG_SECTION_NAMES.len()
                + debug.abbreviations.len()
                + debug.information.len()
                + debug.lines.len()
        });
        let headers = (shstrtab + SECTION_NAMES.len() + debug_len).next_multiple_of(ALIGN);
        Self {
            functions,
            text,
            end,
            symtab,
            strtab,
            shstrtab,
            debug,
            headers,
            names,
        }
    }

    /// Each function with a site, by address. Of functions that share code,
    /// the first has it.
    fn defined<'a>(code: &Code, program: &'a Program, text: usize) -> Vec<Defined<'a>> {
        let mut defined: Vec<Defined<'a>> = Vec::new();
        for (index, &(id, from)) in code.functions.iter().enumerate() {
            let function = program.function(id);
            let Some(at) = function
                .written
                .and_then(|place| program.places().line(place))
            else {
                continue;
            };
            let from = as64(text + from);
            if defined.last().is_some_and(|last| last.to > from) {
                continue;
            }
            let to = code.functions[index..]
                .iter()
                .map(|&(_, next)| as64(text + next))
                .find(|&next| next > from)
                .unwrap_or_else(|| as64(text + code.bytes.len()));
            defined.push(Defined {
                name: program.name(function.name),
                file: program.places().path(at.file),
                line: at.line,
                from,
                to,
            });
        }
        defined
    }

    fn runs(code: &Code, program: &Program, text: usize) -> Vec<Run> {
        let run = |run: &crate::Run| Run {
            file: program.places().path(run.at.file),
            line: run.at.line,
            from: as64(text + run.from),
            to: as64(text + run.to),
        };
        code.runs.iter().map(run).collect()
    }

    const fn section_names_len(&self) -> usize {
        SECTION_NAMES.len()
            + if self.debug.is_some() {
                DEBUG_SECTION_NAMES.len()
            } else {
                0
            }
    }

    fn symbols(code: &Code, program: &Program) -> Vec<Symbol> {
        let mut starts: Vec<(String, usize)> = Vec::with_capacity(code.functions.len() + 1);
        if code.functions.first().is_none_or(|&(_, at)| at > 0) {
            starts.push(("_start".to_owned(), 0));
        }
        starts.extend(
            code.functions.iter().map(|&(function, at)| {
                (program.name(program.function(function).name).to_owned(), at)
            }),
        );
        starts
            .iter()
            .enumerate()
            .map(|(at, (name, start))| {
                let next = starts
                    .get(at + 1)
                    .map_or(code.bytes.len(), |&(_, next)| next);
                Symbol {
                    name: name.clone(),
                    from: *start,
                    to: next,
                }
            })
            .collect()
    }

    fn header_fields(&self) -> HeaderFields {
        HeaderFields {
            shoff: as64(self.headers),
            shnum: if self.debug.is_some() { 8 } else { 5 },
            shstrndx: 4,
        }
    }

    fn write(&self, out: &mut Bytes, text_len: usize) {
        out.bytes(&vec![0; self.symtab - self.end]);
        // Each function's symbol is local, as nothing links against the file.
        out.bytes(&[0; 24]);
        let mut name = 1;
        for Symbol {
            name: function,
            from,
            to,
        } in &self.functions
        {
            out.le32(name);
            out.byte(2); // st_info: STB_LOCAL, STT_FUNC
            out.byte(0); // st_other
            out.le16(1); // st_shndx: .text
            out.le64(as64(self.text + from)); // st_value
            out.le64(as64(to - from)); // st_size
            name += len32(function.len()) + 1;
        }
        out.bytes(&self.names);
        out.bytes(SECTION_NAMES);
        if let Some(debug) = &self.debug {
            out.bytes(DEBUG_SECTION_NAMES);
            out.bytes(&debug.abbreviations);
            out.bytes(&debug.information);
            out.bytes(&debug.lines);
        }
        out.bytes(&vec![0; self.headers - out.len()]);
        self.write_headers(out, text_len);
    }

    fn write_headers(&self, out: &mut Bytes, text_len: usize) {
        let count = as64(self.functions.len() + 1);
        out.bytes(&[0; 64]);
        section(
            out,
            SectionHeader {
                name: TEXT_NAME,
                kind: 1,
                flags: 6,
                offset: self.text,
                len: text_len,
                link: 0,
                info: 0,
                align: 1,
                entry: 0,
            },
        );
        section(
            out,
            SectionHeader {
                name: SYMTAB_NAME,
                kind: 2,
                flags: 0,
                offset: self.symtab,
                len: self.strtab - self.symtab,
                link: 3,
                info: count,
                align: 8,
                entry: SYM_LEN,
            },
        );
        section(
            out,
            string_table(STRTAB_NAME, self.strtab, self.names.len()),
        );
        section(
            out,
            string_table(SHSTRTAB_NAME, self.shstrtab, self.section_names_len()),
        );
        self.write_debug_headers(out);
    }

    fn write_debug_headers(&self, out: &mut Bytes) {
        let Some(debug) = &self.debug else { return };
        let mut offset = self.shstrtab + self.section_names_len();
        for (name, bytes) in [
            (DEBUG_ABBREV_NAME, &debug.abbreviations),
            (DEBUG_INFO_NAME, &debug.information),
            (DEBUG_LINE_NAME, &debug.lines),
        ] {
            section(out, unloaded(name, offset, bytes.len()));
            offset += bytes.len();
        }
    }
}

/// Only `.text` is loaded, at an address equal to its offset.
#[derive(Clone, Copy, Debug)]
struct SectionHeader {
    name: u32,
    kind: u32,
    flags: u64,
    offset: usize,
    len: usize,
    link: u32,
    info: u64,
    align: u64,
    entry: u64,
}

const fn string_table(name: u32, offset: usize, len: usize) -> SectionHeader {
    SectionHeader {
        name,
        kind: 3,
        flags: 0,
        offset,
        len,
        link: 0,
        info: 0,
        align: 1,
        entry: 0,
    }
}

/// Bytes a debugger reads from the file and the program never maps.
const fn unloaded(name: u32, offset: usize, len: usize) -> SectionHeader {
    SectionHeader {
        name,
        kind: 1,
        flags: 0,
        offset,
        len,
        link: 0,
        info: 0,
        align: 1,
        entry: 0,
    }
}

fn section(out: &mut Bytes, header: SectionHeader) {
    let SectionHeader {
        name,
        kind,
        flags,
        offset,
        len,
        link,
        info,
        align,
        entry,
    } = header;
    out.le32(name);
    out.le32(kind);
    out.le64(flags);
    out.le64(if flags == 0 { 0 } else { as64(offset) }); // sh_addr
    out.le64(as64(offset));
    out.le64(as64(len));
    out.le32(link);
    out.le32(u32::try_from(info).expect("a count of symbols"));
    out.le64(align);
    out.le64(entry);
}

fn as64(value: usize) -> u64 {
    u64::try_from(value).expect("an offset in the file")
}

/// The globals' initial values follow the headers in the file, so that the
/// writable mapping, which starts with that page, holds them at the same
/// place in a page of memory however long the code is.
struct Layout {
    text: usize,
    data: usize,
    globals: usize,
    /// The kernel zeros the writable segment past this many bytes.
    initialized: usize,
    /// Not the file offset: the globals need pages of their own to be
    /// writable, past the code's.
    globals_at: usize,
    segments: Vec<Segment>,
}

/// The kernel supplies every trailing zero in a writable load segment.
fn initialized_bytes(data: &[u8]) -> usize {
    data.iter()
        .rposition(|&byte| byte != 0)
        .map_or(0, |at| at + 1)
}

fn globals_offset(program: &Program) -> usize {
    // What is only read shares one mapping with the code and the headers.
    // What is written needs its own, which exists only when something is.
    let writable = !program.globals().is_empty();
    let count = 1 + usize::from(writable);
    // The headers end on a word.
    usize::from(EHDR_LEN) + usize::from(PHDR_LEN) * count
}

pub(crate) fn text_offset(program: &Program) -> usize {
    globals_offset(program) + initialized_bytes(program.globals())
}

impl Layout {
    fn new(code: &Code, program: &Program) -> Self {
        let globals = globals_offset(program);
        let writable = !program.globals().is_empty();
        let alignment = code.data_alignment.max(if program.has_runtime_objects() {
            ALIGN
        } else {
            1
        });
        let aligned =
            |at: usize, len: usize| at.next_multiple_of(if len == 0 { 1 } else { alignment });
        let initialized = initialized_bytes(program.globals());
        let text = globals + initialized;
        let data = aligned(text + code.bytes.len(), program.data().len());
        let end = data + program.data().len();

        // The mappings share the file's first page on pages of their own, as
        // an address need only match its offset modulo a page. Older kernels
        // supply the zeros past the file only to the last.
        let globals_at = end.next_multiple_of(PAGE) + globals;

        let mut segments = vec![Segment {
            flags: READ | EXECUTE,
            start: 0,
            file_len: len32(end),
            memory_len: len32(end),
            vaddr: 0,
        }];
        if writable {
            segments.push(Segment {
                flags: READ | WRITE,
                start: len32(globals),
                file_len: len32(initialized),
                memory_len: len32(program.globals().len()),
                vaddr: len32(globals_at),
            });
        }
        debug_assert_eq!(segments.len(), 1 + usize::from(writable));

        Self {
            text,
            data,
            globals,
            initialized,
            globals_at,
            segments,
        }
    }
}

/// Each displacement counts from the end of its own instruction, so nothing
/// here needs a load address.
fn relocated(code: &Code, layout: &Layout, program: &Program) -> Vec<u8> {
    let mut text = code.bytes.clone();
    for reloc in &code.relocs {
        let from = layout.text + reloc.offset + 4;
        let span = program.datum(reloc.data);
        let start = usize::try_from(span.start).expect("an offset in the image");
        // Addresses, not file offsets: the two differ only in the writable
        // mapping.
        let to = match span.origin {
            Origin::Data => layout.data + start,
            Origin::Globals => layout.globals_at + start,
        };
        let displacement = to.abs_diff(from);
        let displacement = i32::try_from(displacement).expect("data within 2 GiB of the code");
        let displacement = if to < from {
            -displacement
        } else {
            displacement
        };
        text[reloc.offset..reloc.offset + 4].copy_from_slice(&displacement.to_le_bytes());
    }
    text
}

fn header(out: &mut Bytes, layout: &Layout, sections: Option<&Sections>) {
    let HeaderFields {
        shoff,
        shnum,
        shstrndx,
    } = sections.map_or_else(HeaderFields::default, Sections::header_fields);
    out.bytes(b"\x7FELF"); // e_ident: magic
    out.byte(2); //             ELFCLASS64
    out.byte(1); //             ELFDATA2LSB
    out.byte(1); //             EV_CURRENT
    out.byte(0); //             ELFOSABI_SYSV
    out.byte(0); //             ABI version
    out.bytes(&[0; 7]); //      padding
    out.le16(3); // e_type: ET_DYN
    out.le16(0x3E); // e_machine: EM_X86_64
    out.le32(1); // e_version
    out.le64(u64::from(len32(layout.text))); // e_entry, before the load bias
    out.le64(u64::from(EHDR_LEN)); // e_phoff
    out.le64(shoff); // e_shoff
    out.le32(0); // e_flags
    out.le16(EHDR_LEN); // e_ehsize
    out.le16(PHDR_LEN); // e_phentsize
    out.le16(len16(layout.segments.len())); // e_phnum
    out.le16(if shnum == 0 { 0 } else { SHDR_LEN }); // e_shentsize
    out.le16(shnum); // e_shnum
    out.le16(shstrndx); // e_shstrndx
}

/// A segment's address must match its file offset modulo the page size.
fn program_header(out: &mut Bytes, segment: &Segment) {
    out.le32(1); // p_type: PT_LOAD
    out.le32(segment.flags);
    out.le64(u64::from(segment.start)); // p_offset
    out.le64(u64::from(segment.vaddr)); // p_vaddr
    out.le64(u64::from(segment.vaddr)); // p_paddr
    out.le64(u64::from(segment.file_len)); // p_filesz
    out.le64(u64::from(segment.memory_len)); // p_memsz
    out.le64(PAGE_SIZE); // p_align
}

fn len16(count: usize) -> u16 {
    u16::try_from(count).expect("a handful of segments")
}

#[cfg(test)]
mod tests {
    use faun_machine::programs;
    use faun_machine::targets::{Accepted, prepare};

    use super::*;

    fn hello() -> Vec<u8> {
        programs::image(&crate::X86_64_LINUX, &programs::hello_world())
    }

    fn with_symbols(program: &Program) -> Vec<u8> {
        let target = &crate::X86_64_LINUX;
        let accepted = Accepted::by(target, program.clone()).unwrap();
        accepted.emit(SymbolTable::Written).unwrap()
    }

    #[test]
    fn emits_elf_header() {
        let image = hello();

        assert_eq!(&image[..4], b"\x7FELF");
        assert_eq!(&image[16..18], &3u16.to_le_bytes()); // ET_DYN
        assert_eq!(&image[18..20], &0x3Eu16.to_le_bytes()); // EM_X86_64
        assert_eq!(&image[54..56], &56u16.to_le_bytes()); // e_phentsize
        assert_eq!(&image[56..58], &1u16.to_le_bytes()); // e_phnum

        // The segment covers the file exactly, so no byte is wasted.
        let filesz = u64::from_le_bytes(image[96..104].try_into().unwrap());
        assert_eq!(usize::try_from(filesz).unwrap(), image.len());
    }

    #[test]
    fn appends_symbol_table_after_segment() {
        let plain = hello();
        let named = with_symbols(&programs::hello_world());

        assert!(named.len() > plain.len());
        assert_eq!(&named[96..104], &plain[96..104], "the segment is unchanged");
        let text = usize::from(EHDR_LEN + PHDR_LEN);
        assert_eq!(&named[text..plain.len()], &plain[text..]);
        let shoff = u64::from_le_bytes(named[40..48].try_into().unwrap());
        assert!(usize::try_from(shoff).unwrap() >= plain.len());
        assert_eq!(&named[58..64], &[64, 0, 5, 0, 4, 0]); // shentsize, shnum, shstrndx
        let tables = &named[plain.len()..];
        assert!(tables.windows(6).any(|name| name == b".text\0"));
    }

    /// A section's bytes, found by its index among the section headers.
    fn section_bytes(image: &[u8], index: usize) -> &[u8] {
        let field = |at: usize| {
            usize::try_from(u64::from_le_bytes(image[at..at + 8].try_into().unwrap())).unwrap()
        };
        let header = field(40) + index * usize::from(SHDR_LEN);
        let offset = field(header + 24);
        &image[offset..offset + field(header + 32)]
    }

    #[test]
    fn describes_only_a_function_with_a_site() {
        let hello = programs::hello_world();
        let mut sited = hello.clone();
        let place = sited.places().on_line("hello.fn", 3);
        sited.note_written(sited.entry(), place);
        let named = with_symbols(&hello);
        let described = with_symbols(&sited);

        assert_eq!(&described[58..64], &[64, 0, 8, 0, 4, 0]); // shentsize, shnum, shstrndx
        let section_names = section_bytes(&described, 4);
        assert!(section_names.ends_with(DEBUG_SECTION_NAMES));
        let name_at = |at: u32| &section_names[usize::try_from(at).unwrap()..];
        assert!(name_at(DEBUG_ABBREV_NAME).starts_with(b".debug_abbrev\0"));
        assert!(name_at(DEBUG_INFO_NAME).starts_with(b".debug_info\0"));
        assert!(name_at(DEBUG_LINE_NAME).starts_with(b".debug_line\0"));
        let lines = section_bytes(&described, 7);
        assert!(lines.windows(9).any(|name| name == b"hello.fn\0"));
        assert_eq!(section_bytes(&described, 2), section_bytes(&named, 2));

        // A site changes nothing the program runs, and nothing in an image
        // written without symbols.
        let loaded = self::hello().len();
        assert_eq!(&described[64..loaded], &named[64..loaded]);
        assert_eq!(programs::image(&crate::X86_64_LINUX, &sited), self::hello());
    }

    /// The x86 code of the regex example, and the program it is of.
    fn regex(platform: &faun_frontend::platform::Platform) -> (Code, Program) {
        let entry =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../examples/regex.fn");
        let barb = faun_frontend::lower_to_barb(&entry, platform).unwrap();
        let target = &crate::X86_64_LINUX;
        let machine =
            faun_driver::lower_to_machine_ir(&faun_driver::optimize(barb, target), target);
        let mut program = prepare(target, &machine.map_err(String::from).unwrap())
            .unwrap()
            .into_program();
        let options = crate::Options {
            level: crate::Level::DEFAULT,
            frame_pointers: crate::FramePointers::Kept,
        };
        let selection = crate::select(&program, options, crate::linux::system::ROUTINES).unwrap();
        let mut linux = crate::linux::system::Linux::for_selection(&selection, &mut program);
        let code = crate::generate(&mut program, &selection, options, &mut linux, 0).unwrap();
        (code, program)
    }

    #[test]
    fn instructions_are_at_the_lines_source_wrote_them_for() {
        let platform = faun_driver::platform(&crate::X86_64_LINUX);
        let (plain, _) = regex(&platform);
        assert!(plain.runs.is_empty());

        let (code, program) = regex(&platform.with_source_locations());
        assert_eq!(code.bytes, plain.bytes);
        let mut end = 0;
        for run in &code.runs {
            assert!(end <= run.from && run.from < run.to && run.to <= code.bytes.len());
            end = run.to;
        }
        // A call has a line, with the moves of its arguments, and so has code
        // that calls nothing.
        let calls = |run: &crate::Run| code.bytes[run.from..run.to].contains(&0xE8);
        let here = |run: &&crate::Run| program.places().path(run.at.file).ends_with("regex.fn");
        let written: Vec<_> = code.runs.iter().filter(here).collect();
        assert!(written.iter().any(|run| calls(run)));
        assert!(written.iter().any(|run| !calls(run)));
    }

    /// The writable segment's file offset, address and length in memory.
    fn writable_segment(image: &[u8]) -> (u64, u64, u64) {
        let at = usize::from(EHDR_LEN + PHDR_LEN);
        let field = |n: usize| u64::from_le_bytes(image[at + n..at + n + 8].try_into().unwrap());
        assert_eq!(&image[at + 4..at + 8], &(READ | WRITE).to_le_bytes());
        (field(8), field(16), field(40))
    }

    fn grown_by(program: &Program, bytes: usize) -> Vec<u8> {
        let options = crate::Options {
            level: crate::features::Level::DEFAULT,
            frame_pointers: crate::selected::FramePointers::Omitted,
        };
        let selection = crate::select(program, options, crate::linux::system::ROUTINES).unwrap();
        let mut program = program.clone();
        let mut linux = crate::linux::system::Linux::for_selection(&selection, &mut program);
        let mut code = crate::generate(&mut program, &selection, options, &mut linux, 0).unwrap();
        code.bytes.extend(std::iter::repeat_n(0x90, bytes));
        image(&code, &program, SymbolTable::Omitted)
    }

    #[test]
    fn globals_keep_their_place_in_a_page_as_the_code_grows() {
        let program = programs::branches_on_a_flag_it_read();
        let (offset, _, len) = writable_segment(&grown_by(&program, 0));
        for bytes in [1, 63, 4000, 9000] {
            let image = grown_by(&program, bytes);
            let (moved, address, grown) = writable_segment(&image);
            assert_eq!((moved, address % PAGE_SIZE, grown), (offset, offset, len));
            let end = u64::try_from(image.len()).unwrap();
            assert!(address >= end.next_multiple_of(PAGE_SIZE), "past the code");
        }
    }

    #[test]
    fn addresses_message_relative_to_rip() {
        let image = hello();
        let text = usize::from(EHDR_LEN + PHDR_LEN);
        assert_eq!(
            u64::from_le_bytes(image[24..32].try_into().unwrap()),
            u64::from(EHDR_LEN + PHDR_LEN),
            "the entry point is an offset, not an address"
        );

        // The displacement follows the three-byte opcode and counts from the
        // end of the instruction.
        let lea = image[text..]
            .windows(3)
            .position(|bytes| bytes == [0x48, 0x8D, 0x35])
            .expect("the message address load");
        let at = text + lea + 3;
        let displacement = i32::from_le_bytes(image[at..at + 4].try_into().unwrap());
        let target = (at + 4).wrapping_add_signed(isize::try_from(displacement).unwrap());
        assert_eq!(&image[target..], b"Hello, World!\n");
    }
}
