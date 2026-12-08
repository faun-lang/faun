//! Two compilers on the same programs: a program the candidate builds to
//! far more work or memory than the incumbent does is a cliff, which the
//! benchmark suite sees only in the programs someone wrote.
//!
//! Each program is built for wasm32 by both and run under the ratchet's
//! `eval/wasm.py`, which counts fuel and the memory touched exactly, with
//! the Python of the evaluator's shell.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::time::{Duration, Instant};

use crate::campaign::Seeds;
use crate::generate::generate;
use crate::oracle::{BUILD_MEMORY, Subject, finished, limited};
use crate::program::Program;
use crate::shrink::shrink;

pub(crate) struct Comparison {
    pub(crate) seeds: Seeds,
    pub(crate) candidate: PathBuf,
    pub(crate) incumbent: PathBuf,
    pub(crate) measurer: Measurer,
    /// The size every program runs at.
    pub(crate) size: u64,
    /// How many times the incumbent's cost is too much.
    pub(crate) factor: u64,
    /// The bytes of linear memory a module may grow to.
    pub(crate) memory: u64,
}

/// The ratchet's `eval/wasm.py` and a Python that has its `wasmtime`.
pub(crate) struct Measurer {
    python: PathBuf,
    script: PathBuf,
}

impl Measurer {
    /// The evaluator's shell's Python, asked for once, so that a run need
    /// not be started inside that shell.
    ///
    /// # Errors
    /// Where the shell does not start or its Python lacks `wasmtime`.
    pub(crate) fn find() -> Result<Self, String> {
        let asked = "import sys, wasmtime; print(sys.executable)";
        let found = Command::new("nix")
            .args(["develop", ".#eval", "--command", "python3", "-c", asked])
            .output()
            .map_err(|error| format!("nix does not start: {error}"))?;
        let python = String::from_utf8_lossy(&found.stdout).trim().to_owned();
        if !found.status.success() || python.is_empty() {
            let said = String::from_utf8_lossy(&found.stderr);
            return Err(format!(
                "the evaluator's shell has no Python with wasmtime: {said}"
            ));
        }
        Ok(Self {
            python: python.into(),
            script: "eval/wasm.py".into(),
        })
    }
}

/// What one run of a module took.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Cost {
    status: i32,
    fuel: u64,
    memory: u64,
    output: Vec<u8>,
}

/// How the candidate's program is worse.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Excess {
    Output,
    Fuel,
    Memory,
}

/// Below these a ratio is noise: a few thousand instructions, a few pages.
const FUEL_FLOOR: u64 = 20_000;
const MEMORY_FLOOR: u64 = 4 * 65_536;
const FUEL: u64 = 2_000_000_000;

#[derive(Debug, Default)]
pub(crate) struct Compared {
    pub(crate) programs: u64,
    /// Programs one compiler did not build or run to its end.
    pub(crate) unmeasured: u64,
    pub(crate) worse: Vec<(u64, Excess)>,
}

impl Comparison {
    pub(crate) fn run(&self) -> Compared {
        let compared = Mutex::new(Compared::default());
        self.seeds.each(&|seed, work| {
            let program = generate(seed);
            let costs = self.costs(&program, work);
            let excess = costs.as_ref().and_then(|costs| self.excess(costs));
            {
                let mut compared = compared.lock().expect("no worker panicked");
                compared.programs += 1;
                compared.unmeasured += u64::from(costs.is_none());
                compared.worse.extend(excess.map(|excess| (seed, excess)));
            }
            if let (Some(costs), Some(excess)) = (costs, excess) {
                self.write(seed, &program, excess, &costs, work);
            }
        });
        compared.into_inner().expect("no worker panicked")
    }

    /// The candidate's cost and the incumbent's, where both ran to the end.
    fn costs(&self, program: &Program, work: &Path) -> Option<[Cost; 2]> {
        let subject = Subject::new(work, &program.render());
        let candidate = self.cost(&self.candidate, &subject, "candidate")?;
        let incumbent = self.cost(&self.incumbent, &subject, "incumbent")?;
        Some([candidate, incumbent])
    }

    fn cost(&self, compiler: &Path, subject: &Subject, name: &str) -> Option<Cost> {
        let patience = Duration::from_mins(2);
        let directory = subject.directory();
        let mut build = limited(compiler, BUILD_MEMORY);
        build.args(["build", "--color=never", "--target", "wasm32-wasi", "-o"]);
        build.arg(directory.join(name)).arg(subject.source());
        let done = finished(&mut build, patience)?;
        let written = String::from_utf8_lossy(&done.stdout);
        let image = written.trim().strip_prefix("wrote ")?;
        let printed = directory.join(format!("{name}.out"));
        let mut run = Command::new(&self.measurer.python);
        run.arg(&self.measurer.script)
            .args([image, "/dev/null"])
            .arg(&printed);
        run.args([FUEL, self.memory, self.size].map(|number| number.to_string()));
        let ran = finished(&mut run, patience)?;
        let counts = String::from_utf8_lossy(&ran.stdout);
        let mut counts = counts.split_whitespace();
        let status = counts.next()?.parse().ok()?;
        let fuel = counts.next()?.parse().ok()?;
        let memory = counts.next()?.parse().ok()?;
        (fuel < FUEL).then_some(Cost {
            status,
            fuel,
            memory,
            output: fs::read(printed).ok()?,
        })
    }

    fn excess(&self, [candidate, incumbent]: &[Cost; 2]) -> Option<Excess> {
        let over = |new: u64, old: u64, floor: u64| new > old.max(floor) * self.factor;
        if (candidate.status, &candidate.output) != (incumbent.status, &incumbent.output) {
            Some(Excess::Output)
        } else if over(candidate.fuel, incumbent.fuel, FUEL_FLOOR) {
            Some(Excess::Fuel)
        } else if over(candidate.memory, incumbent.memory, MEMORY_FLOOR) {
            Some(Excess::Memory)
        } else {
            None
        }
    }

    fn write(&self, seed: u64, program: &Program, excess: Excess, costs: &[Cost; 2], work: &Path) {
        let started = Instant::now();
        let smallest = shrink(program, &mut |trial| {
            (started.elapsed() < self.seeds.shrinking).then(|| {
                let costs = self.costs(trial, work);
                costs.and_then(|costs| self.excess(&costs)) == Some(excess)
            })
        });
        let kind = format!("{excess:?}").to_lowercase();
        let directory = self.seeds.findings.join(format!("{seed}-more-{kind}"));
        fs::create_dir_all(&directory).expect("the findings directory can be created");
        let mut report = format!("seed {seed}, size {}: {excess:?}\n\n", self.size);
        let named = ["original, candidate", "original, incumbent"]
            .into_iter()
            .zip(costs);
        let after = self.costs(&smallest, work);
        let after = ["minimized, candidate", "minimized, incumbent"]
            .into_iter()
            .zip(after.iter().flatten());
        for (name, cost) in named.chain(after) {
            let Cost {
                status,
                fuel,
                memory,
                ..
            } = cost;
            let _ = writeln!(
                report,
                "{name}: status {status}, fuel {fuel}, memory {memory}"
            );
        }
        for (name, text) in [
            ("original.fn", program.render()),
            ("minimized.fn", smallest.render()),
            ("report.txt", report),
        ] {
            fs::write(directory.join(name), text).expect("a finding can be written");
        }
        eprintln!("seed {seed}: more {kind}, in {}", directory.display());
    }
}
