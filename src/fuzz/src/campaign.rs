//! Checks many seeds. Each seed gives a program, which is run in every
//! configuration. If the results disagree, the program is shrunk and written
//! down.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use crate::findings::Finding;
use crate::generate::generate;
use crate::oracle::{Difference, Disagreement, Observation, Oracle, Report, Sizes, Skip, Subject};
use crate::rng::Rng;
use crate::shrink::shrink;

/// The most findings that one run writes down. The summary still counts every
/// failing seed.
pub(crate) const WRITTEN_AT_MOST: usize = 300;

/// The compiler's passes are recursive, so a deeply nested program needs a
/// large stack.
const STACK: usize = 512 << 20;

pub(crate) struct Campaign {
    pub(crate) oracle: Oracle,
    pub(crate) seeds: Seeds,
    pub(crate) known: Known,
}

/// The failures that are already reported. Each is part of a failure's
/// description in the summary, from a `# fails: ` line of a program in `known`.
pub(crate) struct Known(Vec<String>);

impl Known {
    const MARK: &str = "# fails: ";

    /// Reads the `# fails: ` lines of the programs in `directory`. There are
    /// none if the directory can't be read.
    pub(crate) fn read(directory: &Path) -> Self {
        let programs = std::fs::read_dir(directory).into_iter().flatten().flatten();
        let ways = programs
            .filter_map(|entry| std::fs::read_to_string(entry.path()).ok())
            .flat_map(|text| {
                let ways = text
                    .lines()
                    .filter_map(|line| line.strip_prefix(Self::MARK));
                ways.map(str::to_owned).collect::<Vec<_>>()
            });
        Self(ways.collect())
    }

    /// Returns the known failures that match `disagreements`. Returns none if
    /// any of `disagreements` is new.
    fn ways(&self, disagreements: &[Disagreement]) -> Vec<String> {
        let known = disagreements.iter().map(|found| {
            let way = found.way();
            self.0.iter().find(|known| way.contains(known.as_str()))
        });
        known
            .collect::<Option<Vec<_>>>()
            .unwrap_or_default()
            .into_iter()
            .cloned()
            .collect()
    }
}

/// The seeds that a run checks, its limits, and the directories it writes to.
pub(crate) struct Seeds {
    pub(crate) first: u64,
    pub(crate) count: u64,
    pub(crate) budget: Duration,
    pub(crate) jobs: usize,
    pub(crate) findings: PathBuf,
    pub(crate) work: PathBuf,
    /// The longest time to spend shrinking one finding.
    pub(crate) shrinking: Duration,
}

impl Seeds {
    /// Calls `check` with each seed, until the count or the time runs out. Each
    /// worker thread passes a directory of its own.
    pub(crate) fn each(&self, check: &(dyn Fn(u64, &Path) + Sync)) {
        let next = AtomicU64::new(self.first);
        let started = Instant::now();
        std::thread::scope(|scope| {
            for worker in 0..self.jobs {
                let next = &next;
                let work = move || {
                    let directory = self.work.join(format!("worker-{worker}"));
                    loop {
                        let seed = next.fetch_add(1, Ordering::Relaxed);
                        let done = seed - self.first >= self.count;
                        if done || started.elapsed() > self.budget {
                            return;
                        }
                        check(seed, &directory);
                    }
                };
                std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(scope, work)
                    .expect("a worker starts");
            }
        });
    }
}

#[derive(Debug, Default)]
pub(crate) struct Summary {
    pub(crate) programs: u64,
    pub(crate) compared: usize,
    /// The seeds that failed, by [`Disagreement::way`].
    pub(crate) found: BTreeMap<String, Vec<u64>>,
    /// The number of findings written down.
    pub(crate) written: usize,
    /// The seeds that failed only in known ways, by the text of the `# fails: `
    /// line.
    pub(crate) known: BTreeMap<String, Vec<u64>>,
    pub(crate) skips: BTreeMap<Skip, usize>,
}

impl Summary {
    fn count(&mut self, seed: u64, report: &Report) {
        self.programs += 1;
        self.compared += report.compared;
        for skip in &report.skips {
            *self.skips.entry(*skip).or_default() += 1;
        }
        for found in &report.disagreements {
            let seeds = self.found.entry(found.way()).or_default();
            if seeds.last() != Some(&seed) {
                seeds.push(seed);
            }
        }
    }

    fn count_known(&mut self, seed: u64, ways: &[String]) {
        for way in ways {
            let seeds = self.known.entry(way.clone()).or_default();
            if seeds.last() != Some(&seed) {
                seeds.push(seed);
            }
        }
    }

    /// Counts `report`, whose worst disagreement is `worst`. Returns `None` if
    /// there is nothing to write down, and otherwise whether to shrink the
    /// program first.
    fn noted(&mut self, seed: u64, report: &Report, worst: Option<&Disagreement>) -> Option<bool> {
        let is_new = worst.map(|worst| self.is_new(worst));
        self.count(seed, report);
        let is_new = is_new?;
        (self.written < WRITTEN_AT_MOST).then(|| {
            self.written += 1;
            is_new
        })
    }

    /// Returns whether `found` is worth shrinking. The first failure of each
    /// kind is. So is every run that exited or timed out, because it has no
    /// message that would show whether the cause is the same.
    fn is_new(&self, found: &Disagreement) -> bool {
        let seen = self.found.get(&found.way()).map_or(0, Vec::len);
        seen == 0
            || matches!(
                found.observed,
                Observation::Ran { .. } | Observation::TimedOut
            )
    }
}

/// The sizes `seed`'s program runs at.
pub(crate) fn sizes(seed: u64) -> Sizes {
    const LARGE: [u64; 12] = [1, 2, 3, 15, 16, 17, 31, 32, 33, 63, 64, 65];
    let mut rng = Rng::new(seed ^ 0x51ce_5eed);
    let large = if rng.chance(50) {
        *rng.pick(&LARGE)
    } else {
        10 + rng.next() % 60
    };
    Sizes {
        small: rng.next() % 10,
        large,
    }
}

impl Campaign {
    /// Checks every seed, shrinking and writing down what disagrees.
    pub(crate) fn run(&self) -> Summary {
        let summary = Mutex::new(Summary::default());
        self.seeds
            .each(&|seed, work| self.check(seed, work, &summary));
        summary.into_inner().expect("no worker panicked")
    }

    fn check(&self, seed: u64, directory: &Path, summary: &Mutex<Summary>) {
        let program = generate(seed);
        let mut report = self.oracle.check(directory, &program.render(), sizes(seed));
        let known = self.known.ways(&report.disagreements);
        if !known.is_empty() {
            report.disagreements.clear();
            let mut summary = summary.lock().expect("no worker panicked");
            summary.count_known(seed, &known);
        }
        let worst = report
            .disagreements
            .iter()
            .min_by_key(|found| found.difference);
        let noted = summary
            .lock()
            .expect("no worker panicked")
            .noted(seed, &report, worst);
        let (Some(worst), Some(is_new)) = (worst, noted) else {
            return;
        };
        let minimized = if is_new {
            self.minimized(&program, worst, directory)
        } else {
            (program.clone(), worst.size)
        };
        let finding = Finding {
            seed,
            original: &program,
            minimized: &minimized.0,
            size: minimized.1,
            shown: worst,
            all: &report.disagreements,
        };
        let written = finding.write(&self.seeds.findings);
        eprintln!("seed {seed}: {}, in {}", worst.way(), written.display());
    }

    /// Shrinks `program` while it still fails as `found` did. Also returns the
    /// smallest size at which it fails. A full heap isn't shrunk, because
    /// almost any smaller program uses less of the heap.
    fn minimized(
        &self,
        program: &crate::program::Program,
        found: &Disagreement,
        directory: &Path,
    ) -> (crate::program::Program, u64) {
        if found.difference == Difference::Exhausted {
            return (program.clone(), found.size);
        }
        let started = Instant::now();
        let differs = |program: &crate::program::Program, size| {
            let mut subject = Subject::new(directory, &program.render());
            self.oracle.differs(&mut subject, found, size)
        };
        let size = (0..found.size)
            .find(|&size| differs(program, size))
            .unwrap_or(found.size);
        let smallest = shrink(program, &mut |trial| {
            (started.elapsed() < self.seeds.shrinking).then(|| differs(trial, size))
        });
        (smallest, size)
    }
}

#[cfg(test)]
mod tests {
    use super::Known;
    use crate::oracle::{Configuration, Difference, Disagreement, Machine, Observation};

    fn crashed(message: &str) -> Disagreement {
        Disagreement {
            difference: Difference::Wrong,
            size: 1,
            reference: Configuration::REFERENCE,
            configuration: Configuration::Built(Machine::X86),
            expected: Observation::Ran {
                status: 0,
                output: Vec::new(),
            },
            observed: Observation::Crashed(message.to_owned()),
        }
    }

    #[test]
    fn known_only_where_every_way_is() {
        let known = Known(vec!["the build stopped".to_owned()]);
        let stopped = crashed("the build stopped: panicked at 3");
        let other = crashed("a signal stopped it");
        assert_eq!(known.ways(std::slice::from_ref(&stopped)).len(), 1);
        assert!(known.ways(&[stopped, other.clone()]).is_empty());
        assert!(known.ways(&[other]).is_empty());
    }
}
