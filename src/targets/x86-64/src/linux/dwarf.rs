//! Writes the debug information for a program, as DWARF 4.
//!
//! It gives the file and line of each function and of each instruction. A
//! debugger can then show the line of every frame, and set a breakpoint on a
//! function or a line.
//!
//! One unit describes the whole image. In the line table, each function has a
//! sequence of its own:
//!
//! - Code without a place in the source has no line. The routines for naturals
//!   are an example.
//! - The first instruction of a function has the line of the function's
//!   definition. A breakpoint on the function stops there.
//! - Instructions that were written for an expression have the line of that
//!   expression. So a caller's frame shows the line of its call, and a
//!   breakpoint on a line stops at the first instruction for it.
//! - The other instructions have the line of the definition again.
//! - If a function has no definition in the source, each run of its
//!   instructions that has a line becomes a sequence of its own.
//!
//! The image is already linked, so all addresses are final.
//!
//! A file is recorded with the directory and name that the frontend read it
//! from. A debugger can then find it from anywhere. Only the standard library's
//! files have a relative directory, and the debugger looks for it from its own
//! working directory, because the unit doesn't name one.
//!
//! <https://dwarfstd.org/doc/DWARF4.pdf>

use std::ffi::OsStr;
use std::path::Path;
use std::rc::Rc;

use faun_machine::targets::bytes::{Bytes, len32};

/// A function with a definition in the source, and the addresses of its code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Defined<'a> {
    pub(crate) name: &'a str,
    pub(crate) file: Rc<str>,
    pub(crate) line: u32,
    pub(crate) from: u64,
    pub(crate) to: u64,
}

/// Consecutive instructions that were written for the same line of the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Run {
    pub(crate) file: Rc<str>,
    pub(crate) line: u32,
    pub(crate) from: u64,
    pub(crate) to: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Dwarf {
    pub(crate) abbreviations: Vec<u8>,
    pub(crate) information: Vec<u8>,
    pub(crate) lines: Vec<u8>,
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

/// Returns the debug information, or `None` if no function and no run has a
/// place in the source. Both lists must be sorted by address, and functions
/// must not overlap.
pub(crate) fn describe(functions: &[Defined<'_>], runs: &[Run]) -> Option<Dwarf> {
    let mut files: Vec<&str> = Vec::new();
    let named = functions.iter().map(|function| &*function.file);
    for file in named.chain(runs.iter().map(|run| &*run.file)) {
        if !files.contains(&file) {
            files.push(file);
        }
    }
    files.first()?;
    Some(Dwarf {
        abbreviations: abbreviations(),
        information: information(functions, runs, &files),
        lines: lines(functions, runs, &files),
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

fn information(functions: &[Defined<'_>], runs: &[Run], files: &[&str]) -> Vec<u8> {
    let mut unit = Bytes::default();
    unit.le16(VERSION);
    unit.le32(0); // The unit's abbreviations start their section.
    unit.byte(ADDRESS_LEN);

    let starts = functions.first().map(|function| function.from);
    let ends = functions.last().map(|function| function.to);
    let from = starts
        .into_iter()
        .chain(runs.first().map(|run| run.from))
        .min();
    let to = ends.into_iter().chain(runs.last().map(|run| run.to)).max();
    let (from, to) = (from.unwrap_or(0), to.unwrap_or(0));
    unit.uleb(UNIT);
    string(&mut unit, "faun");
    string(&mut unit, files[0]);
    unit.le32(0); // The unit's line table starts its section.
    unit.le64(from);
    unit.le32(distance(from, to));
    for function in functions {
        unit.uleb(FUNCTION);
        string(&mut unit, function.name);
        unit.uleb(file_number(files, &function.file));
        unit.uleb(function.line);
        unit.le64(function.from);
        unit.le32(distance(function.from, function.to));
    }
    unit.byte(0);
    with_length(unit)
}

const OPCODE_BASE: u8 = 13;
/// The number of operands of each standard opcode, starting with `DW_LNS_copy`.
const STANDARD_OPERANDS: [u8; 12] = [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];
const LNS_COPY: u8 = 1;
const LNS_ADVANCE_PC: u8 = 2;
const LNS_ADVANCE_LINE: u8 = 3;
const LNS_SET_FILE: u8 = 4;
const LNS_NEGATE_STMT: u8 = 6;
const LNS_SET_PROLOGUE_END: u8 = 10;
const LNE_END_SEQUENCE: u8 = 1;
const LNE_SET_ADDRESS: u8 = 2;

fn lines(functions: &[Defined<'_>], runs: &[Run], files: &[&str]) -> Vec<u8> {
    let header = line_header(files);
    let mut unit = Bytes::default();
    unit.le16(VERSION);
    unit.le32(len32(header.len()));
    unit.bytes(&header);
    let mut runs = runs.iter().peekable();
    for function in functions {
        while let Some(run) = runs.next_if(|run| run.from < function.from) {
            alone(&mut unit, files, run);
        }
        let defined = (file_number(files, &function.file), function.line);
        let mut sequence = Sequence::start(&mut unit, function.from, defined);
        while let Some(run) = runs.next_if(|run| run.from < function.to) {
            sequence.row(run.from, (file_number(files, &run.file), run.line), true);
            let next = runs.peek().map_or(function.to, |next| next.from);
            if run.to < function.to.min(next) {
                sequence.row(run.to, defined, false);
            }
        }
        sequence.end(function.to);
    }
    for run in runs {
        alone(&mut unit, files, run);
    }
    with_length(unit)
}

fn line_header(files: &[&str]) -> Vec<u8> {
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
        // Directories are numbered from 1. Number 0 is the debugger's own
        // working directory.
        let number = directories.iter().position(|&known| known == directory);
        header.uleb(number.map_or(0, |at| len32(at + 1)));
        header.bytes(&[0, 0]); // modification time, length
    }
    header.byte(0);
    header.finish()
}

/// Writes a sequence for a run in code that has no definition in the source.
fn alone(unit: &mut Bytes, files: &[&str], run: &Run) {
    let written = (file_number(files, &run.file), run.line);
    Sequence::start(unit, run.from, written).end(run.to);
}

/// Rows of the line table with rising addresses. A debugger treats them as one
/// piece of code.
struct Sequence<'a> {
    unit: &'a mut Bytes,
    address: u64,
    file: u32,
    line: u32,
    /// Whether a breakpoint on the line can stop at this row.
    statement: bool,
}

impl<'a> Sequence<'a> {
    /// Starts a sequence at `address`, whose code is at the given file and
    /// line.
    fn start(unit: &'a mut Bytes, address: u64, (file, line): (u32, u32)) -> Self {
        unit.bytes(&[0, 1 + ADDRESS_LEN, LNE_SET_ADDRESS]);
        unit.le64(address);
        unit.byte(LNS_SET_FILE);
        unit.uleb(file);
        // Marks this row as the end of the prologue. Otherwise a debugger
        // assumes that the prologue ends at the next row, and a breakpoint on
        // the function stops there.
        unit.byte(LNS_SET_PROLOGUE_END);
        // DWARF starts every sequence at line 1, as a place for breakpoints.
        let mut sequence = Self {
            unit,
            address,
            file,
            line: 1,
            statement: true,
        };
        sequence.row(address, (file, line), true);
        sequence
    }

    fn row(&mut self, address: u64, (file, line): (u32, u32), statement: bool) {
        if address != self.address {
            self.unit.byte(LNS_ADVANCE_PC);
            self.unit.uleb(distance(self.address, address));
        }
        if file != self.file {
            self.unit.byte(LNS_SET_FILE);
            self.unit.uleb(file);
        }
        if line != self.line {
            self.unit.byte(LNS_ADVANCE_LINE);
            self.unit.sleb64(i64::from(line) - i64::from(self.line));
        }
        if statement != self.statement {
            self.unit.byte(LNS_NEGATE_STMT);
        }
        self.unit.byte(LNS_COPY);
        (self.address, self.file, self.line) = (address, file, line);
        self.statement = statement;
    }

    fn end(self, address: u64) {
        self.unit.byte(LNS_ADVANCE_PC);
        self.unit.uleb(distance(self.address, address));
        self.unit.bytes(&[0, 1, LNE_END_SEQUENCE]);
    }
}

/// Splits a path into its directory and its name. The directory of a bare name
/// is empty.
fn split(path: &str) -> (&str, &str) {
    let whole = Path::new(path);
    let name = whole.file_name().and_then(OsStr::to_str).unwrap_or(path);
    let directory = whole.parent().and_then(Path::to_str).unwrap_or("");
    (directory, name)
}

/// Returns the directories of the files, without duplicates or the empty one.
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

/// Returns the file's number in the line table, which counts from 1.
fn file_number(files: &[&str], file: &str) -> u32 {
    let at = files
        .iter()
        .position(|&known| known == file)
        .expect("a file of a function or a run");
    len32(at + 1)
}

fn distance(from: u64, to: u64) -> u32 {
    u32::try_from(to - from).expect("code shorter than 4 GiB")
}

fn string(out: &mut Bytes, text: &str) {
    out.bytes(text.as_bytes());
    out.byte(0);
}

/// Puts the unit's length before it. The length doesn't include itself.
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

    fn derive() -> Defined<'static> {
        Defined {
            name: "Regex.derive",
            file: Rc::from("/work/regex.fn"),
            line: 29,
            from: 0x200,
            to: 0x260,
        }
    }
    fn all() -> Defined<'static> {
        Defined {
            name: "List.all",
            file: Rc::from("library/list.fn"),
            line: 151,
            from: 0x300,
            to: 0x319,
        }
    }

    fn length(unit: &[u8]) -> usize {
        usize::try_from(u32::from_le_bytes(unit[..4].try_into().unwrap())).unwrap()
    }

    #[test]
    fn a_program_source_defines_nothing_of_has_no_dwarf() {
        assert_eq!(describe(&[], &[]), None);
    }

    #[test]
    fn each_unit_states_its_own_length() {
        let dwarf = describe(&[derive(), all()], &[]).unwrap();
        assert_eq!(length(&dwarf.information), dwarf.information.len() - 4);
        assert_eq!(length(&dwarf.lines), dwarf.lines.len() - 4);
        assert_eq!(dwarf.abbreviations.last(), Some(&0));
    }

    #[test]
    fn a_file_is_its_name_in_a_numbered_directory() {
        let bare = Defined {
            file: Rc::from("bare.fn"),
            ..all()
        };
        let dwarf = describe(&[derive(), all(), bare], &[]).unwrap();
        let header = length(&dwarf.lines[6..]);
        let tables = &dwarf.lines[10 + 6 + STANDARD_OPERANDS.len()..10 + header];
        let mut expected = b"/work\0library\0\0".to_vec();
        expected.extend(b"regex.fn\0\x01\0\0");
        expected.extend(b"list.fn\0\x02\0\0");
        expected.extend(b"bare.fn\0\0\0\0");
        expected.push(0);
        assert_eq!(tables, expected);
    }

    #[test]
    fn a_function_is_one_sequence_from_its_first_instruction_to_its_end() {
        let dwarf = describe(&[derive(), all()], &[]).unwrap();
        let header = length(&dwarf.lines[6..]);
        let program = &dwarf.lines[10 + header..];
        let mut expected = vec![0, 9, LNE_SET_ADDRESS];
        expected.extend(0x200u64.to_le_bytes());
        expected.extend([LNS_SET_FILE, 1, LNS_SET_PROLOGUE_END]);
        expected.extend([LNS_ADVANCE_LINE, 28, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 0x60, 0, 1, LNE_END_SEQUENCE]);
        expected.extend([0, 9, LNE_SET_ADDRESS]);
        expected.extend(0x300u64.to_le_bytes());
        // 150 as a signed LEB128 takes two bytes.
        expected.extend([LNS_SET_FILE, 2, LNS_SET_PROLOGUE_END]);
        expected.extend([LNS_ADVANCE_LINE, 0x96, 0x01, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 0x19, 0, 1, LNE_END_SEQUENCE]);
        assert_eq!(program, expected);
    }

    /// Splits the line table into its sequences. Leaves out the bytes that set
    /// each sequence's address.
    fn rows(dwarf: &Dwarf) -> Vec<&[u8]> {
        const END: [u8; 3] = [0, 1, LNE_END_SEQUENCE];
        let header = length(&dwarf.lines[6..]);
        let mut rest = &dwarf.lines[10 + header..];
        let mut sequences = Vec::new();
        while let Some(end) = rest.windows(3).position(|bytes| bytes == END) {
            sequences.push(&rest[11..end + 3]);
            rest = &rest[end + 3..];
        }
        sequences
    }

    #[test]
    fn a_run_of_instructions_is_at_its_line() {
        let run = Run {
            file: Rc::from("library/list.fn"),
            line: 31,
            from: 0x210,
            to: 0x215,
        };
        let dwarf = describe(&[derive()], &[run]).unwrap();
        let mut expected = vec![LNS_SET_FILE, 1, LNS_SET_PROLOGUE_END];
        expected.extend([LNS_ADVANCE_LINE, 28, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 0x10, LNS_SET_FILE, 2]);
        expected.extend([LNS_ADVANCE_LINE, 2, LNS_COPY]);
        // The rest of the function is at its own line again. That row isn't a
        // place for breakpoints.
        expected.extend([LNS_ADVANCE_PC, 5, LNS_SET_FILE, 1]);
        expected.extend([LNS_ADVANCE_LINE, 0x7E, LNS_NEGATE_STMT, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 0x4B, 0, 1, LNE_END_SEQUENCE]);
        assert_eq!(rows(&dwarf), [expected]);
    }

    #[test]
    fn runs_one_after_another_have_no_row_between_them() {
        let first = Run {
            file: Rc::from("/work/regex.fn"),
            line: 30,
            from: 0x250,
            to: 0x255,
        };
        let second = Run {
            line: 31,
            from: 0x255,
            to: 0x25A,
            ..first.clone()
        };
        let last = Run {
            line: 32,
            from: 0x25B,
            to: 0x260,
            ..first.clone()
        };
        let dwarf = describe(&[derive()], &[first, second, last]).unwrap();
        let mut expected = vec![LNS_SET_FILE, 1, LNS_SET_PROLOGUE_END];
        expected.extend([LNS_ADVANCE_LINE, 28, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 0x50, LNS_ADVANCE_LINE, 1, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 5, LNS_ADVANCE_LINE, 1, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 5]);
        expected.extend([LNS_ADVANCE_LINE, 0x7E, LNS_NEGATE_STMT, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 1]);
        expected.extend([LNS_ADVANCE_LINE, 3, LNS_NEGATE_STMT, LNS_COPY]);
        expected.extend([LNS_ADVANCE_PC, 5, 0, 1, LNE_END_SEQUENCE]);
        assert_eq!(rows(&dwarf), [expected]);
    }

    #[test]
    fn a_run_in_a_function_source_does_not_define_is_a_sequence_of_its_own() {
        let before = Run {
            file: Rc::from("library/list.fn"),
            line: 94,
            from: 0x100,
            to: 0x105,
        };
        let after = Run {
            from: 0x400,
            to: 0x405,
            ..before.clone()
        };
        let dwarf = describe(&[derive()], &[before, after]).unwrap();
        let alone = [LNS_SET_FILE, 2, LNS_SET_PROLOGUE_END];
        let alone = [&alone[..], &[LNS_ADVANCE_LINE, 0xDD, 0x00, LNS_COPY]].concat();
        let alone = [&alone[..], &[LNS_ADVANCE_PC, 5, 0, 1, LNE_END_SEQUENCE]].concat();
        let rows = rows(&dwarf);
        assert_eq!(rows.len(), 3);
        assert_eq!((rows[0], rows[2]), (&alone[..], &alone[..]));

        // The unit's addresses include the runs, or a debugger wouldn't look in
        // this unit for them.
        let entry = &dwarf.information[11..];
        let mut expected = vec![1];
        expected.extend(b"faun\0/work/regex.fn\0");
        expected.extend(0u32.to_le_bytes());
        expected.extend(0x100u64.to_le_bytes());
        expected.extend(0x305u32.to_le_bytes());
        assert_eq!(&entry[..expected.len()], expected);
    }

    #[test]
    fn the_unit_is_named_for_the_first_file_and_spans_every_function() {
        let dwarf = describe(&[derive(), all()], &[]).unwrap();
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
