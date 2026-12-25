//! `faun census`: runs a program that writes what its heap or its code does,
//! and reports the counts as JSON.

mod heap;

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufReader, Read, Write};
use std::os::fd::AsRawFd;

use crate::{OnWarnings, Runner, report_warnings, resolve_packages};
use faun_diagnostics::{Diagnostic, commands};
use faun_machine::ir::census;
use faun_machine::targets::SymbolTable;
use serde::Serialize;

pub(crate) fn run(
    options: &crate::args::CensusCommand,
    on_warnings: OnWarnings,
) -> Result<(), Diagnostic> {
    let source = &options.source;
    let target = &faun_x86_64::X86_64_LINUX;
    if let Some(output) = &options.output {
        crate::runner::keep_sources(source, output)?;
    }
    let runner = Runner::for_target(target)?;
    let platform = faun_driver::platform(target);
    let checked = faun_frontend::lower_to_barb_using(source, &platform, resolve_packages(source)?)?;
    let optimized = faun_driver::optimize(report_warnings(checked, on_warnings)?, target);
    let machine = faun_driver::lower_to_machine_ir(&optimized, target)?;
    let (read, write) = rustix::pipe::pipe().map_err(commands::cannot_count)?;
    rustix::io::fcntl_setfd(&read, rustix::io::FdFlags::CLOEXEC).map_err(commands::cannot_count)?;
    let fd = u64::try_from(write.as_raw_fd()).map_err(commands::cannot_count)?;
    let (program, sites) = if options.code {
        census::code::prepare(target, &machine, fd).map(|(p, c)| (p, Sites::Code(c)))
    } else {
        census::prepare(target, machine, fd).map(|(p, s)| (p, Sites::Heap(s)))
    }
    .map_err(commands::refused_by_target)?;
    let image = program
        .emit(SymbolTable::Omitted)
        .map_err(commands::refused_by_target)?;
    let report = runner.execute(source, &image, |command| {
        let mut child = command.args(&options.args).spawn()?;
        drop(write);
        let result = sites.read(File::from(read));
        let status = child.wait()?;
        let report = result.map_err(|e| io::Error::other(format!("census child {status}, {e}")))?;
        // A program that exits has written its counts, whatever its status.
        if status.code().is_none() {
            return Err(io::Error::other(format!("census child {status}")));
        }
        Ok(report)
    })?;
    save(options, &report)
}

fn save(options: &crate::args::CensusCommand, report: &Output) -> Result<(), Diagnostic> {
    let save = || -> io::Result<()> {
        let mut dest: Box<dyn Write> = match &options.output {
            Some(path) => Box::new(io::BufWriter::new(File::create(path)?)),
            None => Box::new(io::stderr().lock()),
        };
        serde_json::to_writer_pretty(&mut dest, &report)?;
        writeln!(dest)?;
        dest.flush()
    };
    save().map_err(commands::cannot_write_census)
}

enum Sites {
    Heap(Vec<String>),
    Code(census::code::Counters),
}

#[derive(Serialize)]
#[serde(untagged)]
enum Output {
    Heap(Box<heap::Report>),
    Code {
        version: u32,
        operations: BTreeMap<&'static str, u128>,
        calls: BTreeMap<String, u128>,
        runs: Vec<Run>,
    },
}

#[derive(Serialize)]
struct Run {
    function_id: usize,
    loop_depth: usize,
    function: String,
    region: usize,
    instructions: Vec<String>,
    executions: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    bytes: Option<u64>,
}

impl Sites {
    fn read(self, mut input: impl Read) -> io::Result<Output> {
        let table = match self {
            Self::Heap(sites) => {
                return heap::collect(input, sites).map(|r| Output::Heap(Box::new(r)));
            }
            Self::Code(table) => table,
        };
        let mut counts = Vec::with_capacity(table.words);
        let mut word = [0; 8];
        let mut reader = BufReader::new(&mut input);
        for _ in 0..table.words {
            reader.read_exact(&mut word)?;
            counts.push(u64::from_le_bytes(word));
        }
        if reader.read(&mut word)? != 0 {
            return Err(invalid("extra code census data"));
        }
        Ok(Output::code(table, &counts))
    }
}

impl Output {
    fn code(table: census::code::Counters, counts: &[u64]) -> Self {
        let mut operations = BTreeMap::new();
        let mut calls = BTreeMap::new();
        let mut runs = Vec::with_capacity(table.runs.len());
        for run in table.runs {
            let executions = counts[run.counter];
            for kind in run.operations {
                *operations.entry(kind).or_default() += u128::from(executions);
            }
            if let Some(name) = run.callee {
                *calls.entry(name).or_default() += u128::from(executions);
            }
            runs.push(Run {
                function: run.function,
                function_id: run.function_id,
                loop_depth: run.loop_depth,
                region: run.region,
                instructions: run.instructions,
                executions,
                bytes: run.bytes.map(|i| counts[i]),
            });
        }
        Self::Code {
            version: 1,
            operations,
            calls,
            runs,
        }
    }
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
