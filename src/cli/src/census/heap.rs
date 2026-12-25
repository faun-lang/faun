//! Follows the blocks of a program's heap through its events. Memory grows with
//! the blocks held at one time, and is independent of the number of events.

use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufReader, Read};

use faun_machine::ir::census::{Event, MAPPED, PAGE};
use serde::Serialize;

use super::invalid;

#[derive(Default, Debug, Serialize, Clone)]
pub(super) struct Report {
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
    bytes: Bytes,
}

/// The bytes that the program requested for a block, and those that the block
/// takes in the heap.
#[derive(Clone, Copy)]
struct Bytes {
    requested: u64,
    occupied: u64,
}

struct Collector {
    report: Report,
    held: HashMap<u64, Block>,
    now: Peak,
}

/// Reads the events that an instrumented program writes, until it ends.
/// `sites` names the function behind each site.
pub(super) fn collect(input: impl Read, sites: Vec<String>) -> io::Result<Report> {
    let mut collector = Collector::new(sites);
    let mut reader = BufReader::new(input);
    let mut bytes = [0; Event::BYTES];
    loop {
        reader
            .read_exact(&mut bytes)
            .map_err(|error| io::Error::other(format!("incomplete census: {error}")))?;
        match Event::decode(&bytes) {
            Some(Event::End) => break,
            Some(event) => collector.record(event)?,
            None => return Err(invalid("unknown census event")),
        }
    }
    if reader.read(&mut [0])? != 0 {
        return Err(invalid("events after census end"));
    }
    Ok(collector.finish())
}

impl Bytes {
    /// A block with its own mapping may begin after a cache line of padding, so
    /// it takes whole pages.
    fn of(requested: u64, granted: u64) -> io::Result<Self> {
        if granted < requested {
            return Err(invalid("allocation smaller than requested"));
        }
        let occupied = if granted < MAPPED {
            granted
        } else {
            granted
                .checked_next_multiple_of(PAGE)
                .ok_or_else(|| invalid("invalid mapping size"))?
        };
        Ok(Self {
            requested,
            occupied,
        })
    }
}

impl Collector {
    fn new(sites: Vec<String>) -> Self {
        let now = Peak {
            by_site: vec![0; sites.len()],
            blocks_by_site: vec![0; sites.len()],
            ..Peak::default()
        };
        let sites = sites
            .into_iter()
            .map(|caller| Site {
                caller,
                ..Site::default()
            })
            .collect();
        let report = Report {
            version: 1,
            sites,
            ..Report::default()
        };
        Self {
            report,
            held: HashMap::new(),
            now,
        }
    }

    fn finish(self) -> Report {
        Report {
            end: self.now,
            ..self.report
        }
    }

    fn take(&mut self, address: u64) -> io::Result<Block> {
        let block = self
            .held
            .remove(&address)
            .ok_or_else(|| invalid("untracked block"))?;
        let Bytes {
            requested,
            occupied,
        } = block.bytes;
        self.now.live -= occupied;
        self.now.requested -= requested;
        self.now.by_site[block.site] -= occupied;
        self.now.blocks_by_site[block.site] -= 1;
        if occupied >= MAPPED {
            self.now.mapped -= occupied;
            let count = self
                .now
                .mapping_sizes
                .get_mut(&occupied)
                .expect("live mapping");
            *count -= 1;
            if *count == 0 {
                self.now.mapping_sizes.remove(&occupied);
            }
        }
        Ok(block)
    }

    fn put(&mut self, address: u64, block: Block) -> io::Result<()> {
        if address == 0 {
            return Err(invalid("invalid allocation address"));
        }
        let Bytes {
            requested,
            occupied,
        } = block.bytes;
        self.now.live += occupied;
        self.now.requested += requested;
        self.now.by_site[block.site] += occupied;
        self.now.blocks_by_site[block.site] += 1;
        if occupied >= MAPPED {
            self.now.mapped += occupied;
            *self.now.mapping_sizes.entry(occupied).or_default() += 1;
        }
        if self.held.insert(address, block).is_some() {
            return Err(invalid("duplicate block"));
        }
        Ok(())
    }

    fn acquire(&mut self, site: u64, address: u64, bytes: Bytes) -> io::Result<()> {
        let index = usize::try_from(site).map_err(|_| invalid("invalid site"))?;
        let stats = self
            .report
            .sites
            .get_mut(index)
            .ok_or_else(|| invalid("unknown site"))?;
        stats.acquisitions += 1;
        stats.requested += bytes.requested;
        stats.granted += bytes.occupied;
        *stats.sizes.entry(bytes.occupied).or_default() += 1;
        self.report.acquisitions += 1;
        self.report.requested += bytes.requested;
        self.report.granted += bytes.occupied;
        self.put(
            address,
            Block {
                site: index,
                birth: self.report.acquisitions,
                bytes,
            },
        )
    }

    fn release(&mut self, address: u64) -> io::Result<()> {
        let block = self.take(address)?;
        let stats = &mut self.report.sites[block.site];
        let bin = match self.report.acquisitions - block.birth {
            0..=3 => 0,
            4..=15 => 1,
            16..=255 => 2,
            256..=4095 => 3,
            _ => 4,
        };
        stats.lifetimes[bin] += 1;
        stats.lifetime_bytes[bin] += block.bytes.occupied;
        self.report.releases += 1;
        Ok(())
    }

    fn extend(&mut self, from: u64, to: u64, bytes: Bytes) -> io::Result<()> {
        let old = self.take(from)?;
        let delta = bytes
            .occupied
            .checked_sub(old.bytes.occupied)
            .ok_or_else(|| invalid("extension shrank block"))?;
        self.report.extensions += 1;
        self.report.moved += u64::from(from != to);
        self.report.extension_bytes += delta;
        self.report.sites[old.site].extension_bytes += delta;
        self.put(to, Block { bytes, ..old })
    }

    fn record(&mut self, event: Event) -> io::Result<()> {
        self.now.event += 1;
        self.apply(event)?;
        self.update_peaks()
    }

    fn apply(&mut self, event: Event) -> io::Result<()> {
        match event {
            Event::End => {}
            Event::Arena { bytes } => self.report.arena_bytes += bytes,
            Event::Acquire {
                site,
                block,
                requested,
                granted,
            } => self.acquire(site, block, Bytes::of(requested, granted)?)?,
            Event::Release { block } => self.release(block)?,
            Event::Extend {
                block,
                extended: None,
                ..
            } => {
                if !self.held.contains_key(&block) {
                    self.report.failed_nonheap_extensions += 1;
                }
                self.report.failed_extensions += 1;
            }
            Event::Extend {
                block,
                extended: Some(extended),
                requested,
                granted,
            } => self.extend(block, extended, Bytes::of(requested, granted)?)?,
        }
        Ok(())
    }

    fn update_peaks(&mut self) -> io::Result<()> {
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

    fn replay(events: &[Event]) -> io::Result<Report> {
        let mut collector = Collector::new(vec!["a".into(), "b".into()]);
        for &event in events {
            collector.record(event)?;
        }
        Ok(collector.finish())
    }

    const fn acquire(site: u64, block: u64, requested: u64, granted: u64) -> Event {
        Event::Acquire {
            site,
            block,
            requested,
            granted,
        }
    }

    const fn release(block: u64) -> Event {
        Event::Release { block }
    }

    #[test]
    fn a_move_preserves_birth_and_reusing_the_address_starts_a_new_lifetime() {
        let small = acquire(1, 128, 30, 32);
        let report = replay(&[
            Event::Arena { bytes: 4096 },
            acquire(0, 8192, MAPPED, MAPPED),
            Event::Extend {
                block: 8192,
                extended: None,
                requested: 2 * MAPPED,
                granted: 0,
            },
            Event::Extend {
                block: 8192,
                extended: Some(16384),
                requested: 2 * MAPPED,
                granted: 2 * MAPPED,
            },
            small,
            release(128),
            small,
            release(128),
            small,
            release(128),
            small,
            release(16384),
            release(128),
        ])
        .unwrap();
        assert_eq!(report.acquisitions, 5);
        assert_eq!(report.releases, 5);
        assert_eq!(report.sites[0].lifetimes, [0, 1, 0, 0, 0]);
        assert_eq!(report.sites[1].lifetimes, [4, 0, 0, 0, 0]);
        assert_eq!(report.peak_live.by_site, [2 * MAPPED, 32]);
        assert_eq!(report.peak_live.requested, 2 * MAPPED + 30);
        assert_eq!(report.moved, 1);
        assert_eq!(report.failed_extensions, 1);
        assert_eq!(report.end.extent, 4096);
        assert_eq!(report.end.live, 0);
    }

    #[test]
    fn the_mapping_includes_its_prefix() {
        let size = MAPPED + PAGE;
        let report = replay(&[
            acquire(0, 4160, MAPPED, size - 64),
            Event::Extend {
                block: 4160,
                extended: Some(4096),
                requested: size,
                granted: size,
            },
            release(4096),
        ])
        .unwrap();
        assert_eq!(report.peak_extent.mapped, size);
        assert_eq!(report.extension_bytes, 0);
        assert_eq!(report.end.live, 0);
    }

    #[test]
    fn rejects_inconsistent_events() {
        let block = acquire(0, 8192, MAPPED, MAPPED);
        assert!(replay(&[acquire(0, 4160, MAPPED + 16, MAPPED + 8)]).is_err());
        assert!(replay(&[block, block]).is_err());
        assert!(replay(&[release(128)]).is_err());
        assert!(replay(&[acquire(2, 8192, MAPPED, MAPPED)]).is_err());
    }

    /// The bytes that a program writes for events of these words.
    fn stream(events: &[[u64; Event::WORDS]]) -> Vec<u8> {
        let words = events.iter().flatten();
        words.flat_map(|word| word.to_le_bytes()).collect()
    }

    #[test]
    fn a_stream_has_one_end_and_only_known_events() {
        let read = |events: &[_]| collect(&stream(events)[..], vec!["a".into()]);
        let end = [0; Event::WORDS];
        let taken = [1, 0, 8192, MAPPED, MAPPED];
        assert_eq!(read(&[taken, end]).unwrap().acquisitions, 1);
        assert!(read(&[taken]).is_err());
        assert!(read(&[end, taken]).is_err());
        assert!(read(&[[9, 0, 0, 0, 0], end]).is_err());
        assert!(collect(&stream(&[taken])[..Event::BYTES - 1], vec![]).is_err());
    }
}
