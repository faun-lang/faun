//! Writes a Windows executable: the PE headers, then a section each for the
//! code, the read-only data and the writable data.
//!
//! The code refers to data by its distance from the instruction, so the image
//! can load at any address without relocations.

use crate::Code;
use faun_machine::ir::{DataId, Origin, Program};
use faun_machine::targets::bytes::{Bytes, len32};

use crate::windows::import::Import;
use crate::windows::system::Windows;

const PAGE: usize = 0x1000;
const FILE_ALIGN: usize = 0x200;
const BASE: u64 = 0x1_4000_0000;
/// The size of the DOS header. Its last word is the offset of the PE header.
const DOS_BYTES: u32 = 64;
const OPTIONAL_HEADER_BYTES: u16 = 240;
const IMPORT_DESCRIPTOR_BYTES: usize = 20;
const DATA_DIRECTORIES: u32 = 16;
/// The size of the stack, which is what Linux gives a program.
///
/// All of it is committed at the start. Otherwise Windows commits each page
/// when the guard page below the last one is touched, and code that moves the
/// stack down by more than a page could miss the guard page.
const STACK_COMMIT: u64 = 8 << 20;
/// Leaves room below the committed stack for the guard page.
const STACK_RESERVE: u64 = 9 << 20;

const READ: u32 = 0x4000_0000;
const WRITE: u32 = 0x8000_0000;
const EXECUTE: u32 = 0x2000_0000;
const CODE: u32 = 0x20;
const INITIALIZED: u32 = 0x40;

struct Section {
    name: [u8; 8],
    flags: u32,
    /// The offset in memory from the start of the image.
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
    /// The offset of the import descriptors in `bytes`.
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

/// The writable data: first the slots, then the globals that came before the
/// slots in the program, then those that came after. The slots hold the
/// addresses of imports and the console's code page.
///
/// The globals may end in large buffers of zeros. The file leaves those out,
/// but it has to contain all the slots, because the loader only fills in slots
/// that are in the file.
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
        // Before the image is loaded, a slot has the same value as its lookup
        // entry.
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

/// Returns the offset in the writable section of the global at `start`.
///
/// The slots move to the front of the section, so the globals that were before
/// them move up. Those after them stay where they were.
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

/// Fills in the displacements in the code. Each is relative to the end of its
/// own instruction.
fn relocate(text: &mut Section, code: &Code, address: impl Fn(DataId) -> usize) {
    for reloc in &code.relocs {
        let from = text.address + reloc.offset + 4;
        let distance = address(reloc.data) - from;
        let displacement = i32::try_from(distance).expect("data within 2 GiB of the code");
        text.bytes[reloc.offset..reloc.offset + 4].copy_from_slice(&displacement.to_le_bytes());
    }
}

/// A function's name in the import table. Two bytes with a hint for the lookup
/// come before it, and the entry is padded to an even length.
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

/// Writes the import table.
///
/// Each function has a descriptor of its own. A table can then hold only the
/// functions that a program calls, and every function's slot still has the same
/// offset in every program.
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
