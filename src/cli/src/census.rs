//! Read a bounded stream while the child runs. Only currently held blocks
//! need an address in the collector.
use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::io::{self, BufReader, Read, Write};
use std::os::fd::AsRawFd;

use crate::{OnWarnings, Runner, report_warnings, resolve_packages};
use faun_diagnostics::{Diagnostic, commands};
use faun_machine::ir::census::{self, ACQUIRE, ARENA, END, EXTEND, MAPPED, RELEASE};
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
    Heap(Box<Report>),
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
            Self::Heap(sites) => return collect(input, sites).map(|r| Output::Heap(Box::new(r))),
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

#[derive(Default, Debug, Serialize, Clone)]
struct Report {
    version: u32,
    acquisitions: u64,
    releases: u64,
    requested: u64,
    granted: u64,
    extensions: u64,
    failed_extensions: u64,
    failed_nonheap_extensions: u64,
    moved: u64,
    extension_bytes: u64,
    arena_bytes: u64,
    peak_live: Peak,
    peak_extent: Peak,
    end: Peak,
    sites: Vec<Site>,
}

#[derive(Default, Debug, Serialize, Clone)]
struct Peak {
    event: u64,
    blocks: usize,
    live: u64,
    requested: u64,
    mapped: u64,
    extent: u64,
    by_site: Vec<u64>,
    blocks_by_site: Vec<u64>,
    mapping_sizes: BTreeMap<u64, u64>,
}

#[derive(Default, Debug, Serialize, Clone)]
struct Site {
    caller: String,
    acquisitions: u64,
    requested: u64,
    granted: u64,
    extension_bytes: u64,
    sizes: BTreeMap<u64, u64>,
    lifetimes: [u64; 5],
    lifetime_bytes: [u64; 5],
}

struct Block {
    site: usize,
    birth: u64,
    requested: u64,
    size: u64,
}

#[derive(Default)]
struct Collector {
    report: Report,
    held: HashMap<u64, Block>,
    now: Peak,
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn collect(input: impl Read, sites: Vec<String>) -> io::Result<Report> {
    let mut c = Collector::default();
    c.report.version = 1;
    c.now.blocks_by_site = vec![0; sites.len()];
    c.now.by_site = vec![0; sites.len()];
    c.report.sites = sites
        .into_iter()
        .map(|caller| Site {
            caller,
            ..Site::default()
        })
        .collect();
    let mut reader = BufReader::new(input);
    loop {
        let mut bytes = [0u8; 40];
        reader
            .read_exact(&mut bytes)
            .map_err(|e| io::Error::other(format!("incomplete census: {e}")))?;
        let event = std::array::from_fn(|i| {
            u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().expect("eight bytes"))
        });
        if event == [END; 5] {
            if reader.read(&mut [0])? != 0 {
                return Err(invalid("events after census end"));
            }
            c.report.end = c.now;
            return Ok(c.report);
        }
        c.record(event)?;
    }
}

impl Collector {
    fn take(&mut self, ptr: u64) -> io::Result<Block> {
        let block = self
            .held
            .remove(&ptr)
            .ok_or_else(|| invalid("untracked block"))?;
        self.now.live -= block.size;
        self.now.requested -= block.requested;
        self.now.by_site[block.site] -= block.size;
        self.now.blocks_by_site[block.site] -= 1;
        if block.size >= MAPPED {
            self.now.mapped -= block.size;
            let count = self
                .now
                .mapping_sizes
                .get_mut(&block.size)
                .expect("live mapping");
            *count -= 1;
            if *count == 0 {
                self.now.mapping_sizes.remove(&block.size);
            }
        }
        Ok(block)
    }

    fn put(&mut self, ptr: u64, block: Block) -> io::Result<()> {
        if ptr == 0 {
            return Err(invalid("invalid allocation address"));
        }
        self.now.live += block.size;
        self.now.requested += block.requested;
        self.now.by_site[block.site] += block.size;
        self.now.blocks_by_site[block.site] += 1;
        if block.size >= MAPPED {
            self.now.mapped += block.size;
            *self.now.mapping_sizes.entry(block.size).or_default() += 1;
        }
        if self.held.insert(ptr, block).is_some() {
            return Err(invalid("duplicate block"));
        }
        Ok(())
    }

    fn acquire(&mut self, key: u64, ptr: u64, requested: u64, size: u64) -> io::Result<()> {
        let index = usize::try_from(key).map_err(|_| invalid("invalid site"))?;
        let stats = self
            .report
            .sites
            .get_mut(index)
            .ok_or_else(|| invalid("unknown site"))?;
        stats.acquisitions += 1;
        stats.requested += requested;
        stats.granted += size;
        *stats.sizes.entry(size).or_default() += 1;
        self.report.acquisitions += 1;
        self.report.requested += requested;
        self.report.granted += size;
        self.put(
            ptr,
            Block {
                site: index,
                birth: self.report.acquisitions,
                requested,
                size,
            },
        )
    }
    fn release(&mut self, key: u64) -> io::Result<()> {
        let block = self.take(key)?;
        let stats = &mut self.report.sites[block.site];
        let bin = match self.report.acquisitions - block.birth {
            0..=3 => 0,
            4..=15 => 1,
            16..=255 => 2,
            256..=4095 => 3,
            _ => 4,
        };
        stats.lifetimes[bin] += 1;
        stats.lifetime_bytes[bin] += block.size;
        self.report.releases += 1;
        Ok(())
    }
    fn extend(&mut self, key: u64, ptr: u64, requested: u64, size: u64) -> io::Result<()> {
        let old = self.take(key)?;
        let delta = size
            .checked_sub(old.size)
            .ok_or_else(|| invalid("extension shrank block"))?;
        self.report.extensions += 1;
        self.report.moved += u64::from(key != ptr);
        self.report.extension_bytes += delta;
        self.report.sites[old.site].extension_bytes += delta;
        self.put(
            ptr,
            Block {
                requested,
                size,
                ..old
            },
        )
    }
    fn record(&mut self, [kind, key, ptr, requested, size]: [u64; 5]) -> io::Result<()> {
        if size < requested && ptr != 0 {
            return Err(invalid("allocation smaller than requested"));
        }
        // A mapped block may begin after a cache line of padding.
        let size = if size >= MAPPED {
            size.checked_next_multiple_of(census::PAGE)
                .ok_or_else(|| invalid("invalid mapping size"))?
        } else {
            size
        };
        self.now.event += 1;
        match kind {
            ARENA => self.report.arena_bytes += ptr,
            ACQUIRE => self.acquire(key, ptr, requested, size)?,
            RELEASE => self.release(key)?,
            EXTEND if ptr == 0 => {
                if !self.held.contains_key(&key) {
                    self.report.failed_nonheap_extensions += 1;
                }
                self.report.failed_extensions += 1;
            }
            EXTEND => self.extend(key, ptr, requested, size)?,
            _ => return Err(invalid("unknown census event")),
        }
        self.now.blocks = self.held.len();
        self.now.extent = self.report.arena_bytes + self.now.mapped;
        if self.now.live > self.now.extent {
            return Err(invalid("live bytes exceed heap extent"));
        }
        if self.now.live > self.report.peak_live.live {
            self.report.peak_live.clone_from(&self.now);
        }
        if (self.now.extent, self.now.live)
            > (self.report.peak_extent.extent, self.report.peak_extent.live)
        {
            self.report.peak_extent.clone_from(&self.now);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn replay(events: &[[u64; 5]]) -> io::Result<Report> {
        let data: Vec<_> = events
            .iter()
            .flatten()
            .flat_map(|n| n.to_le_bytes())
            .collect();
        collect(&data[..], vec!["a".into(), "b".into()])
    }

    #[test]
    fn a_move_preserves_birth_and_reusing_the_address_starts_a_new_lifetime() {
        let r = replay(&[
            [ARENA, 100, 4096, 0, 0],
            [ACQUIRE, 0, 8192, MAPPED, MAPPED],
            [EXTEND, 8192, 0, 2 * MAPPED, 0],
            [EXTEND, 8192, 16384, 2 * MAPPED, 2 * MAPPED],
            [ACQUIRE, 1, 128, 30, 32],
            [RELEASE, 128, 0, 0, 0],
            [ACQUIRE, 1, 128, 30, 32],
            [RELEASE, 128, 0, 0, 0],
            [ACQUIRE, 1, 128, 30, 32],
            [RELEASE, 128, 0, 0, 0],
            [ACQUIRE, 1, 128, 30, 32],
            [RELEASE, 16384, 0, 0, 0],
            [RELEASE, 128, 0, 0, 0],
            [END; 5],
        ])
        .unwrap();
        assert_eq!(r.acquisitions, 5);
        assert_eq!(r.releases, 5);
        assert_eq!(r.sites[0].lifetimes, [0, 1, 0, 0, 0]);
        assert_eq!(r.sites[1].lifetimes, [4, 0, 0, 0, 0]);
        assert_eq!(r.peak_live.by_site, [2 * MAPPED, 32]);
        assert_eq!(r.peak_live.requested, 2 * MAPPED + 30);
        assert_eq!(r.moved, 1);
        assert_eq!(r.failed_extensions, 1);
        assert_eq!(r.end.extent, 4096);
        assert_eq!(r.end.live, 0);
    }

    #[test]
    fn the_mapping_includes_its_prefix() {
        let size = MAPPED + census::PAGE;
        let r = replay(&[
            [ACQUIRE, 0, 4160, MAPPED, size - 64],
            [EXTEND, 4160, 4096, size, size],
            [RELEASE, 4096, 0, 0, 0],
            [END; 5],
        ])
        .unwrap();
        assert_eq!(r.peak_extent.mapped, size);
        assert_eq!(r.extension_bytes, 0);
        assert_eq!(r.end.live, 0);
    }

    #[test]
    fn reject_incomplete_or_inconsistent_events() {
        let short = [ACQUIRE, 0, 4160, MAPPED + 16, MAPPED + 8];
        assert!(replay(&[short, [END; 5]]).is_err());
        let take = [ACQUIRE, 0, 8192, MAPPED, MAPPED];
        assert!(replay(&[take]).is_err());
        assert!(replay(&[[END; 5], take]).is_err());
        assert!(replay(&[take, take, [END; 5]]).is_err());
        assert!(replay(&[[RELEASE, 128, 0, 0, 0], [END; 5]]).is_err());
    }
}
