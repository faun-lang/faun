//! Writes DWARF 4 that says where source defines each function, so a
//! debugger shows a file and a line for a frame and sets a breakpoint by
//! either.
//!
//! One unit describes the whole image. A function has one row in the line
//! table, at its first instruction, and a sequence of its own, so code that
//! has no site, such as the routines for naturals, has no line. The image is
//! linked, so every address is final and nothing here is relocated.
//!
//! A file is written as its directory and its name, as the frontend read
//! them, so a debugger opens the file wherever it runs. The unit names no
//! directory of its own: a relative directory, which only the standard
//! library's files have, is looked up from where the debugger runs.
//!
//! <https://dwarfstd.org/doc/DWARF4.pdf>

use std::ffi::OsStr;
use std::path::Path;

use faun_machine::targets::bytes::{Bytes, len32};

/// A function that source defines, and the addresses of its code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Defined<'a> {
    pub name: &'a str,
    /// The file's path.
    pub file: &'a str,
    pub line: u32,
    pub from: u64,
    pub to: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Dwarf {
    pub abbreviations: Vec<u8>,
    pub information: Vec<u8>,
    pub lines: Vec<u8>,
}

const VERSION: u16 = 4;
const ADDRESS_LEN: u8 = 8;

const TAG_COMPILE_UNIT: u32 = 0x11;
const TAG_SUBPROGRAM: u32 = 0x2E;
const AT_NAME: u32 = 0x03;
const AT_STMT_LIST: u32 = 0x10;
const AT_LOW_PC: u32 = 0x11;
const AT_HIGH_PC: u32 = 0x12;
const AT_PRODUCER: u32 = 0x25;
const AT_DECL_FILE: u32 = 0x3A;
const AT_DECL_LINE: u32 = 0x3B;
const FORM_ADDR: u32 = 0x01;
const FORM_DATA4: u32 = 0x06;
const FORM_STRING: u32 = 0x08;
const FORM_UDATA: u32 = 0x0F;
const FORM_SEC_OFFSET: u32 = 0x17;

const UNIT: u32 = 1;
const FUNCTION: u32 = 2;

/// Sorted by address, with no two functions sharing code. Nothing is written
/// for a program in which source defines no function that has code.
pub(crate) fn describe(functions: &[Defined<'_>]) -> Option<Dwarf> {
    functions.first()?;
    let mut files: Vec<&str> = Vec::new();
    for function in functions {
        if !files.contains(&function.file) {
            files.push(function.file);
        }
    }
    Some(Dwarf {
        abbreviations: abbreviations(),
        information: information(functions, &files),
        lines: lines(functions, &files),
    })
}

fn abbreviations() -> Vec<u8> {
    let mut out = Bytes::default();
    let mut declare = |code: u32, tag: u32, children: bool, attributes: &[(u32, u32)]| {
        out.uleb(code);
        out.uleb(tag);
        out.byte(u8::from(children));
        for &(attribute, form) in attributes {
            out.uleb(attribute);
            out.uleb(form);
        }
        out.bytes(&[0, 0]);
    };
    declare(
        UNIT,
        TAG_COMPILE_UNIT,
        true,
        &[
            (AT_PRODUCER, FORM_STRING),
            (AT_NAME, FORM_STRING),
            (AT_STMT_LIST, FORM_SEC_OFFSET),
            (AT_LOW_PC, FORM_ADDR),
            (AT_HIGH_PC, FORM_DATA4),
        ],
    );
    declare(
        FUNCTION,
        TAG_SUBPROGRAM,
        false,
        &[
            (AT_NAME, FORM_STRING),
            (AT_DECL_FILE, FORM_UDATA),
            (AT_DECL_LINE, FORM_UDATA),
            (AT_LOW_PC, FORM_ADDR),
            (AT_HIGH_PC, FORM_DATA4),
        ],
    );
    out.byte(0);
    out.finish()
}

fn information(functions: &[Defined<'_>], files: &[&str]) -> Vec<u8> {
    let mut unit = Bytes::default();
    unit.le16(VERSION);
    unit.le32(0); // The unit's abbreviations start their section.
    unit.byte(ADDRESS_LEN);

    let from = functions.first().map_or(0, |function| function.from);
    let to = functions.last().map_or(0, |function| function.to);
    unit.uleb(UNIT);
    string(&mut unit, "faun");
    string(&mut unit, files[0]);
    unit.le32(0); // The unit's line table starts its section.
    unit.le64(from);
    unit.le32(distance(from, to));
    for function in functions {
        unit.uleb(FUNCTION);
        string(&mut unit, function.name);
        unit.uleb(file_number(files, function.file));
        unit.uleb(function.line);
        unit.le64(function.from);
        unit.le32(distance(function.from, function.to));
    }
    unit.byte(0);
    with_length(unit)
}

const OPCODE_BASE: u8 = 13;
/// How many operands each standard opcode takes, from `DW_LNS_copy` on.
const STANDARD_OPERANDS: [u8; 12] = [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];
const LNS_COPY: u8 = 1;
const LNS_ADVANCE_PC: u8 = 2;
const LNS_ADVANCE_LINE: u8 = 3;
const LNS_SET_FILE: u8 = 4;
const LNE_END_SEQUENCE: u8 = 1;
const LNE_SET_ADDRESS: u8 = 2;

fn lines(functions: &[Defined<'_>], files: &[&str]) -> Vec<u8> {
    let mut header = Bytes::default();
    header.byte(1); // minimum_instruction_length
    header.byte(1); // maximum_operations_per_instruction
    header.byte(1); // default_is_stmt
    header.byte(0); // line_base: no special opcode is written
    header.byte(1); // line_range
    header.byte(OPCODE_BASE);
    header.bytes(&STANDARD_OPERANDS);
    let directories = directories(files);
    for directory in &directories {
        string(&mut header, directory);
    }
    header.byte(0);
    for file in files {
        let (directory, name) = split(file);
        string(&mut header, name);
        // Directories are numbered from 1, and 0 is where the debugger runs.
        let number = directories.iter().position(|&known| known == directory);
        header.uleb(number.map_or(0, |at| len32(at + 1)));
        header.bytes(&[0, 0]); // modification time, length
    }
    header.byte(0);
    let header = header.finish();

    let mut unit = Bytes::default();
    unit.le16(VERSION);
    unit.le32(len32(header.len()));
    unit.bytes(&header);
    for function in functions {
        unit.bytes(&[0, 1 + ADDRESS_LEN, LNE_SET_ADDRESS]);
        unit.le64(function.from);
        unit.byte(LNS_SET_FILE);
        unit.uleb(file_number(files, function.file));
        // A sequence starts at line 1.
        unit.byte(LNS_ADVANCE_LINE);
        unit.sleb(i32::try_from(function.line).expect("a line number in 31 bits") - 1);
        unit.byte(LNS_COPY);
        unit.byte(LNS_ADVANCE_PC);
        unit.uleb(distance(function.from, function.to));
        unit.bytes(&[0, 1, LNE_END_SEQUENCE]);
    }
    with_length(unit)
}

/// A path's directory, which is empty for a bare name, and its name.
fn split(path: &str) -> (&str, &str) {
    let whole = Path::new(path);
    let name = whole.file_name().and_then(OsStr::to_str).unwrap_or(path);
    let directory = whole.parent().and_then(Path::to_str).unwrap_or("");
    (directory, name)
}

/// Each directory a file is in, once, but for the empty one.
fn directories<'a>(files: &[&'a str]) -> Vec<&'a str> {
    let mut directories = Vec::new();
    for file in files {
        let (directory, _) = split(file);
        if !directory.is_empty() && !directories.contains(&directory) {
            directories.push(directory);
        }
    }
    directories
}

/// Files are numbered from 1.
fn file_number(files: &[&str], file: &str) -> u32 {
    let at = files
        .iter()
        .position(|&known| known == file)
        .expect("a file a function is defined in");
    len32(at + 1)
}

fn distance(from: u64, to: u64) -> u32 {
    u32::try_from(to - from).expect("code shorter than 4 GiB")
}

fn string(out: &mut Bytes, text: &str) {
    out.bytes(text.as_bytes());
    out.byte(0);
}

/// A unit starts with its length, which does not count itself.
fn with_length(unit: Bytes) -> Vec<u8> {
    let unit = unit.finish();
    let mut out = Bytes::default();
    out.le32(len32(unit.len()));
    out.bytes(&unit);
    out.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    const DERIVE: Defined<'static> = Defined {
        name: "Regex.derive",
        file: "/work/regex.fn",
        line: 29,
        from: 0x200,
        to: 0x260,
    };
    const ALL: Defined<'static> = Defined {
        name: "List.all",
        file: "std/list.fn",
        line: 151,
        from: 0x300,
        to: 0x319,
    };

    fn length(unit: &[u8]) -> usize {
        usize::try_from(u32::from_le_bytes(unit[..4].try_into().unwrap())).unwrap()
    }

    #[test]
    fn a_program_source_defines_nothing_of_has_no_dwarf() {
        assert_eq!(describe(&[]), None);
    }

    #[test]
    fn each_unit_states_its_own_length() {
        let dwarf = describe(&[DERIVE, ALL]).unwrap();
        assert_eq!(length(&dwarf.information), dwarf.information.len() - 4);
        assert_eq!(length(&dwarf.lines), dwarf.lines.len() - 4);
        assert_eq!(dwarf.abbreviations.last(), Some(&0));
    }

    #[test]
    fn a_file_is_its_name_in_a_numbered_directory() {
        let bare = Defined {
            file: "bare.fn",
            ..ALL
        };
        let dwarf = describe(&[DERIVE, ALL, bare]).unwrap();
        let header = length(&dwarf.lines[6..]);
        let tables = &dwarf.lines[10 + 6 + STANDARD_OPERANDS.len()..10 + header];
        let mut expected = b"/work\0std\0\0".to_vec();
        expected.extend(b"regex.fn\0\x01\0\0");
        expected.extend(b"list.fn\0\x02\0\0");
        expected.extend(b"bare.fn\0\0\0\0");
        expected.push(0);
        assert_eq!(tables, expected);
    }

    #[test]
    fn a_function_is_one_sequence_from_its_first_instruction_to_its_end() {
        let dwarf = describe(&[DERIVE, ALL]).unwrap();
        let header = length(&dwarf.lines[6..]);
        let program = &dwarf.lines[10 + header..];
        let mut expected = vec![0, 9, LNE_SET_ADDRESS];
        expected.extend(0x200u64.to_le_bytes());
        expected.extend([LNS_SET_FILE, 1, LNS_ADVANCE_LINE, 28, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 0x60, 0, 1, LNE_END_SEQUENCE]);
        expected.extend([0, 9, LNE_SET_ADDRESS]);
        expected.extend(0x300u64.to_le_bytes());
        // 150 as a signed LEB128 takes two bytes.
        expected.extend([LNS_SET_FILE, 2, LNS_ADVANCE_LINE, 0x96, 0x01, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 0x19, 0, 1, LNE_END_SEQUENCE]);
        assert_eq!(program, expected);
    }

    #[test]
    fn the_unit_is_named_for_the_first_file_and_spans_every_function() {
        let dwarf = describe(&[DERIVE, ALL]).unwrap();
        let entry = &dwarf.information[11..];
        let mut expected = vec![1];
        expected.extend(b"faun\0/work/regex.fn\0");
        expected.extend(0u32.to_le_bytes());
        expected.extend(0x200u64.to_le_bytes());
        expected.extend(0x119u32.to_le_bytes());
        assert_eq!(&entry[..expected.len()], expected);

        let mut function = vec![2];
        function.extend(b"List.all\0");
        function.extend([2, 0x97, 0x01]);
        function.extend(0x300u64.to_le_bytes());
        function.extend(0x19u32.to_le_bytes());
        function.push(0);
        assert!(entry.ends_with(&function));
    }
}
