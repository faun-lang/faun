//! Writes the PE headers, then the sections they describe: the code, what is
//! only read, and what is written.
//!
//! Every address in the code is a displacement within the image, so the image
//! loads anywhere without relocations.

use crate::Code;
use faun_machine::ir::{DataId, Origin, Program};
use faun_machine::targets::bytes::{Bytes, len32};

use crate::windows::import::Import;
use crate::windows::system::Windows;

const PAGE: usize = 0x1000;
const FILE_ALIGN: usize = 0x200;
const BASE: u64 = 0x1_4000_0000;
/// The DOS header, whose last word says that the PE header follows.
const DOS_BYTES: u32 = 64;
const OPTIONAL_HEADER_BYTES: u16 = 240;
const IMPORT_DESCRIPTOR_BYTES: usize = 20;
const DATA_DIRECTORIES: u32 = 16;
/// As much stack as Linux gives a program. All of it is committed, as code
/// that moves down by more than a page would miss the guard page that commits
/// the next one.
const STACK_COMMIT: u64 = 8 << 20;
/// The rest is where Windows puts the guard page.
const STACK_RESERVE: u64 = 9 << 20;

const READ: u32 = 0x4000_0000;
const WRITE: u32 = 0x8000_0000;
const EXECUTE: u32 = 0x2000_0000;
const CODE: u32 = 0x20;
const INITIALIZED: u32 = 0x40;

struct Section {
    name: [u8; 8],
    flags: u32,
    /// Where it is in memory, from the start of the image.
    address: usize,
    memory_len: usize,
    bytes: Vec<u8>,
}

impl Section {
    const fn file_len(&self) -> usize {
        self.bytes.len().next_multiple_of(FILE_ALIGN)
    }

    const fn end(&self) -> usize {
        (self.address + self.memory_len).next_multiple_of(PAGE)
    }
}

struct ImportTable {
    bytes: Vec<u8>,
    /// Where the descriptors start in `bytes`.
    descriptors: usize,
    descriptors_len: usize,
}

pub(crate) fn image(
    code: &Code,
    program: &Program,
    slots: DataId,
    imports: impl Iterator<Item = Import>,
) -> Vec<u8> {
    let imports: Vec<Import> = imports.collect();
    let mut text = Section {
        name: *b".text\0\0\0",
        flags: CODE | EXECUTE | READ,
        address: PAGE,
        memory_len: code.bytes.len(),
        bytes: code.bytes.clone(),
    };
    let constants = text.end();
    let tables = constants + program.data().len().next_multiple_of(8);
    let import_len = import_table_len(&imports);
    let globals = (tables + import_len).next_multiple_of(PAGE);
    let table = import_table(&imports, tables, globals);
    debug_assert_eq!(table.bytes.len(), import_len);
    let address = |data: DataId| {
        let start = start(program, data);
        match program.datum(data).origin {
            Origin::Data => constants + start,
            Origin::Globals => globals + written_at(program, slots, start),
        }
    };
    relocate(&mut text, code, address);

    let read_only = read_only_section(program, constants, tables, &table);
    let written = written_section(program, globals, slots, &imports, &table);
    let directories = [
        Directory {
            index: 1, // the import table
            address: tables + table.descriptors,
            len: table.descriptors_len,
        },
        Directory {
            index: 12, // the import address table
            address: globals,
            len: Import::SLOTS_BYTES,
        },
    ];
    write(&[text, read_only, written], &directories)
}

/// The program's constants, then the import table at `tables`.
fn read_only_section(
    program: &Program,
    constants: usize,
    tables: usize,
    table: &ImportTable,
) -> Section {
    let mut bytes = program.data().to_vec();
    bytes.resize(tables - constants, 0);
    bytes.extend_from_slice(&table.bytes);
    Section {
        name: *b".rdata\0\0",
        flags: INITIALIZED | READ,
        address: constants,
        memory_len: bytes.len(),
        bytes,
    }
}

/// The slots of the program's imports and the console's code page, then the
/// program's globals, then what its start keeps, which came after the slots.
/// They may end in large buffers of zeros, which are left out of the file,
/// and the loader fills in only slots that are in it.
fn written_section(
    program: &Program,
    globals: usize,
    slots: DataId,
    imports: &[Import],
    table: &ImportTable,
) -> Section {
    let (others, rest) = program.globals().split_at(start(program, slots));
    let (slots, kept) = rest.split_at(Windows::SLOTS_BYTES);
    let mut bytes = [slots, others, kept].concat();
    let memory_len = bytes.len();
    for (at, import) in imports.iter().enumerate() {
        // Each slot first holds what its lookup does.
        let slot = usize::from(import.slot());
        bytes[slot..slot + 8].copy_from_slice(&table.bytes[at * 16..at * 16 + 8]);
    }
    let last = bytes.iter().rposition(|&byte| byte != 0).unwrap_or(0);
    bytes.truncate((last + 1).max(slots.len()));
    Section {
        name: *b".data\0\0\0",
        flags: INITIALIZED | READ | WRITE,
        address: globals,
        memory_len,
        bytes,
    }
}

/// Where the global at `start` is in the written section: the slots come
/// first, so what lay before them moves up past them, and what lay after
/// them stays.
fn written_at(program: &Program, slots: DataId, start: usize) -> usize {
    let slots = self::start(program, slots);
    if start < slots {
        Windows::SLOTS_BYTES + start
    } else if start < slots + Windows::SLOTS_BYTES {
        start - slots
    } else {
        start
    }
}

fn start(program: &Program, data: DataId) -> usize {
    usize::try_from(program.datum(data).start).expect("an offset in the image")
}

/// Each displacement counts from the end of its own instruction.
fn relocate(text: &mut Section, code: &Code, address: impl Fn(DataId) -> usize) {
    for reloc in &code.relocs {
        let from = text.address + reloc.offset + 4;
        // All data follows the code.
        let distance = address(reloc.data) - from;
        let displacement = i32::try_from(distance).expect("data within 2 GiB of the code");
        text.bytes[reloc.offset..reloc.offset + 4].copy_from_slice(&displacement.to_le_bytes());
    }
}

/// A function's name follows a hint of where to look for it, and is padded to
/// an even length.
fn hint_and_name(import: Import) -> Vec<u8> {
    let mut bytes = vec![0, 0];
    bytes.extend_from_slice(import.name().as_bytes());
    bytes.push(0);
    bytes.resize(bytes.len().next_multiple_of(2), 0);
    bytes
}

fn library_name(import: Import) -> Vec<u8> {
    let mut bytes = import.library().as_bytes().to_vec();
    bytes.push(0);
    bytes.resize(bytes.len().next_multiple_of(2), 0);
    bytes
}

fn import_table_len(imports: &[Import]) -> usize {
    let names: usize = imports
        .iter()
        .map(|&import| hint_and_name(import).len() + library_name(import).len())
        .sum();
    imports.len() * 16 + (imports.len() + 1) * IMPORT_DESCRIPTOR_BYTES + names
}

/// Each function has a descriptor of its own, so that a program's table holds
/// only those it calls while each keeps the same slot.
fn import_table(imports: &[Import], at: usize, slots: usize) -> ImportTable {
    let descriptors = imports.len() * 16;
    let descriptors_len = (imports.len() + 1) * IMPORT_DESCRIPTOR_BYTES;
    let mut lookups = Bytes::default();
    let mut entries = Bytes::default();
    let mut names = Bytes::default();
    for &import in imports {
        let name_at = at + descriptors + descriptors_len + names.len();
        names.bytes(&hint_and_name(import));
        let library_at = at + descriptors + descriptors_len + names.len();
        names.bytes(&library_name(import));
        let lookup_at = at + lookups.len();
        lookups.le64(u64::from(len32(name_at)));
        lookups.le64(0);
        entries.le32(len32(lookup_at));
        entries.le32(0); // TimeDateStamp: not bound
        entries.le32(0); // ForwarderChain
        entries.le32(len32(library_at));
        entries.le32(len32(slots + usize::from(import.slot())));
    }
    entries.bytes(&[0; IMPORT_DESCRIPTOR_BYTES]);
    let mut bytes = lookups.finish();
    bytes.extend_from_slice(&entries.finish());
    bytes.extend_from_slice(&names.finish());
    ImportTable {
        bytes,
        descriptors,
        descriptors_len,
    }
}

struct Directory {
    index: u32,
    address: usize,
    len: usize,
}

fn write(sections: &[Section; 3], directories: &[Directory]) -> Vec<u8> {
    let headers = usize::try_from(DOS_BYTES).expect("a short header")
        + 24
        + usize::from(OPTIONAL_HEADER_BYTES)
        + 40 * sections.len();
    let headers = headers.next_multiple_of(FILE_ALIGN);
    let mut out = Bytes::default();
    out.bytes(b"MZ");
    out.bytes(&[0; 58]);
    out.le32(DOS_BYTES); // e_lfanew
    out.bytes(b"PE\0\0");
    out.le16(0x8664); // Machine: AMD64
    out.le16(u16::try_from(sections.len()).expect("three sections"));
    out.le32(0); // TimeDateStamp: zero, so a build repeats
    out.le32(0); // PointerToSymbolTable
    out.le32(0); // NumberOfSymbols
    out.le16(OPTIONAL_HEADER_BYTES);
    out.le16(0x22); // EXECUTABLE_IMAGE, LARGE_ADDRESS_AWARE
    optional_header(&mut out, sections, directories, headers);
    let mut offset = headers;
    for section in sections {
        section_header(&mut out, section, offset);
        offset += section.file_len();
    }
    out.bytes(&vec![0; headers - out.len()]);
    for section in sections {
        out.bytes(&section.bytes);
        out.bytes(&vec![0; section.file_len() - section.bytes.len()]);
    }
    out.finish()
}

fn optional_header(
    out: &mut Bytes,
    sections: &[Section; 3],
    directories: &[Directory],
    headers: usize,
) {
    let [text, read_only, written] = sections;
    out.le16(0x20B); // Magic: PE32+
    out.le16(0); // linker version
    out.le32(len32(text.file_len()));
    out.le32(len32(read_only.file_len() + written.file_len()));
    out.le32(0); // SizeOfUninitializedData
    out.le32(len32(text.address)); // AddressOfEntryPoint
    out.le32(len32(text.address)); // BaseOfCode
    out.le64(BASE);
    out.le32(len32(PAGE)); // SectionAlignment
    out.le32(len32(FILE_ALIGN));
    out.le16(6); // MajorOperatingSystemVersion
    out.le16(0);
    out.le32(0); // image version
    out.le16(6); // MajorSubsystemVersion
    out.le16(0);
    out.le32(0); // Win32VersionValue
    out.le32(len32(written.end())); // SizeOfImage
    out.le32(len32(headers));
    out.le32(0); // CheckSum
    out.le16(3); // Subsystem: a console program
    // NX_COMPAT, DYNAMIC_BASE, HIGH_ENTROPY_VA and TERMINAL_SERVER_AWARE
    out.le16(0x100 | 0x40 | 0x20 | 0x8000);
    out.le64(STACK_RESERVE);
    out.le64(STACK_COMMIT);
    out.le64(1 << 20); // SizeOfHeapReserve
    out.le64(1 << 12); // SizeOfHeapCommit
    out.le32(0); // LoaderFlags
    out.le32(DATA_DIRECTORIES);
    for at in 0..DATA_DIRECTORIES {
        let directory = directories.iter().find(|directory| directory.index == at);
        out.le32(directory.map_or(0, |directory| len32(directory.address)));
        out.le32(directory.map_or(0, |directory| len32(directory.len)));
    }
}

fn section_header(out: &mut Bytes, section: &Section, offset: usize) {
    out.bytes(&section.name);
    out.le32(len32(section.memory_len));
    out.le32(len32(section.address));
    out.le32(len32(section.file_len()));
    out.le32(if section.bytes.is_empty() {
        0
    } else {
        len32(offset)
    });
    out.le32(0); // PointerToRelocations
    out.le32(0); // PointerToLinenumbers
    out.le32(0); // NumberOfRelocations, NumberOfLinenumbers
    out.le32(section.flags);
}
