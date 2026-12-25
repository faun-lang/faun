//! Where the host puts the data it reads into a list, for each call.

use std::fmt::{self, Display, Formatter};

use barb::{HostRead, Program, ReadApart, ReadPlace};

use super::Report;

#[derive(Debug)]
pub(super) struct Read {
    caller: String,
    routine: String,
    line: String,
    place: ReadPlace,
}

impl Read {
    pub(super) fn involves(&self, name: &str) -> bool {
        [&self.caller, &self.routine]
            .into_iter()
            .any(|function| function == name || function.strip_prefix("start ") == Some(name))
    }
}

impl Display for Read {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let place = match self.place {
            ReadPlace::AfterList => {
                "fills after the list it is passed, in place if unique with room"
            }
            ReadPlace::Apart(ReadApart::Whole) => {
                "fills a new buffer, since the result is not destructured where it is read"
            }
            ReadPlace::Apart(ReadApart::Unjoined) => {
                "fills a new buffer, which nothing here joins to a list"
            }
            ReadPlace::Apart(ReadApart::LaterList) => {
                "fills a new buffer, since the list it is joined to is built after the read"
            }
            ReadPlace::Apart(ReadApart::Interrupted) => {
                "fills a new buffer, since other work comes between the read and the join"
            }
        };
        let Self {
            caller,
            routine,
            line,
            ..
        } = self;
        writeln!(out, "{caller} calling {routine} at {line}: {place}")
    }
}

/// Returns the source line of a read, which inlining and other passes
/// preserve.
fn line_of(program: &Program, read: &HostRead) -> String {
    let places = program.places();
    let line = program
        .place(read.expression)
        .and_then(|place| places.line(place));
    line.map_or_else(
        || format!("generated expression {}", read.expression.index()),
        |line| places.shown(line),
    )
}

impl Report {
    pub(in crate::ir) fn note_host_reads(&mut self, program: &Program, reads: &[HostRead]) {
        let name = |id| program.name(program.function(id).name).to_owned();
        self.host_reads = reads
            .iter()
            .map(|read| Read {
                caller: name(read.caller),
                routine: name(read.routine),
                line: line_of(program, read),
                place: read.place,
            })
            .collect();
    }

    /// Returns where each host read that `function` calls or is called by puts
    /// its data.
    #[must_use]
    pub fn read_places(&self, function: &str) -> Vec<ReadPlace> {
        let reads = self.host_reads.iter();
        reads
            .filter(|read| read.involves(function))
            .map(|read| read.place)
            .collect()
    }

    pub(super) fn write_host_reads(&self, out: &mut Formatter<'_>) -> fmt::Result {
        if !self.host_reads.is_empty() {
            writeln!(out, "\nHost reads")?;
            for read in &self.host_reads {
                read.fmt(out)?;
            }
        }
        Ok(())
    }
}
