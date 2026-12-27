//! The `faun-fuzz` command. It generates random Faun programs, runs each one in
//! every configuration, and writes down those whose results disagree.

mod blame;
mod campaign;
mod compare;
mod findings;
mod generate;
mod library;
mod oracle;
mod program;
mod reference;
mod rng;
mod shrink;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use campaign::{Campaign, Known, Seeds, Summary};
use compare::{Comparison, find_measurer};
use oracle::{Configuration, Machine, Oracle, Sizes};
use reference::Schedule;

const USAGE: &str = "usage:
  faun-fuzz run [--targets x86_64-linux,wasm32-wasi,mos6502-sim65] [--faun PATH] [--known DIR] [SEEDS]
  faun-fuzz run --incumbent FAUN [--faun PATH] [--size N] [--factor N] [SEEDS]
  faun-fuzz check [--faun PATH] [--targets NAMES] [--size N] [--memory-mb N] PROGRAM
  faun-fuzz show SEED
SEEDS: [--seed N] [--count N] [--seconds N] [--jobs N] [--findings DIR] [--work DIR]
       [--shrink-seconds N] [--memory-mb N]";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match arguments.split_first() {
        Some((command, [seed])) if command == "show" => show(seed),
        Some((command, [source, schedule, size, fuel])) if command == "interpret" => {
            interpret(source, schedule, size, fuel)
        }
        Some((command, [source, schedule, size, fuel])) if command == "blame" => {
            blame(source, schedule, size, fuel)
        }
        Some((command, [options @ .., source])) if command == "check" => {
            Options::read(options).and_then(|options| check_program(options, source.as_ref()))
        }
        Some((command, options)) if command == "run" => Options::read(options).and_then(run),
        _ => Err(USAGE.to_owned()),
    };
    outcome.unwrap_or_else(|message| {
        eprintln!("{message}");
        ExitCode::from(2)
    })
}

fn show(seed: &str) -> Result<ExitCode, String> {
    let seed = number(seed)?;
    print!("{}", generate::generate(seed).render());
    let sizes = campaign::sizes(seed);
    eprintln!("sizes {} and {}", sizes.small, sizes.large);
    Ok(ExitCode::SUCCESS)
}

/// Evaluates one program. A run starts this command as a separate process, so
/// that it can stop an evaluation that hangs or takes too much memory.
fn interpret(source: &str, schedule: &str, size: &str, fuel: &str) -> Result<ExitCode, String> {
    let schedule = Schedule::named(schedule);
    reference::interpret(source.as_ref(), schedule, number(size)?, number(fuel)?);
    Ok(ExitCode::SUCCESS)
}

/// What `check` starts to find a pass at fault apart from itself.
fn blame(source: &str, schedule: &str, size: &str, fuel: &str) -> Result<ExitCode, String> {
    let schedule = Schedule::named(schedule);
    blame::blame(source.as_ref(), schedule, number(size)?, number(fuel)?);
    Ok(ExitCode::SUCCESS)
}

fn number(text: &str) -> Result<u64, String> {
    text.parse()
        .map_err(|_| format!("`{text}` is not a number\n{USAGE}"))
}

/// A command's options, each with a name and a value.
struct Options(Vec<(String, String)>);

impl Options {
    fn read(arguments: &[String]) -> Result<Self, String> {
        let pairs = arguments.chunks(2).map(|pair| match pair {
            [name, value] if name.starts_with("--") => Ok((name.clone(), value.clone())),
            _ => Err(format!(
                "`{}` is not an option with a value\n{USAGE}",
                pair[0]
            )),
        });
        pairs.collect::<Result<_, _>>().map(Self)
    }

    /// Removes the option and returns its value, if it was given.
    fn take(&mut self, name: &str) -> Option<String> {
        let at = self.0.iter().position(|(given, _)| given == name)?;
        Some(self.0.remove(at).1)
    }

    fn number(&mut self, name: &str, default: u64) -> Result<u64, String> {
        self.take(name).map_or(Ok(default), |value| number(&value))
    }

    /// The bytes that one run of a generated program may use.
    fn memory(&mut self) -> Result<u64, String> {
        Ok(self.number("--memory-mb", 256)? << 20)
    }

    fn path(&mut self, name: &str) -> Option<PathBuf> {
        self.take(name).map(PathBuf::from)
    }

    /// The compiler named, or the one beside this command.
    fn faun(&mut self) -> Result<PathBuf, String> {
        let beside = std::env::current_exe().map_err(|error| error.to_string())?;
        Ok(self
            .path("--faun")
            .unwrap_or_else(|| beside.with_file_name("faun")))
    }

    /// The directory named, or one of this run's own.
    fn work(&mut self) -> PathBuf {
        self.path("--work").unwrap_or_else(|| {
            std::env::temp_dir().join(format!("faun-fuzz-{}", std::process::id()))
        })
    }

    /// What checks a program every way, with a copy of `faun` in `work`.
    fn oracle(&mut self, faun: &Path, work: &Path) -> Result<Oracle, String> {
        let machines = self.take("--targets");
        Ok(Oracle {
            faun: kept(faun, work, "faun")?,
            machines: machines.map_or_else(|| Ok(Machine::ALL.to_vec()), |names| named(&names))?,
            limits: reference::Limits {
                fuel: 20_000_000,
                output: reference::Limits::OUTPUT,
            },
            patience: Duration::from_mins(1),
            held_at_exit: Some(0),
            memory: self.memory()?,
        })
    }

    fn seeds(&mut self) -> Result<Seeds, String> {
        Ok(Seeds {
            first: self.number("--seed", 0)?,
            count: self.number("--count", u64::MAX)?,
            budget: Duration::from_secs(self.number("--seconds", 60)?),
            jobs: usize::try_from(self.number("--jobs", 4)?)
                .unwrap_or(1)
                .max(1),
            findings: self
                .path("--findings")
                .unwrap_or_else(|| "fuzz-findings".into()),
            work: self.work(),
            shrinking: Duration::from_secs(self.number("--shrink-seconds", 120)?),
        })
    }

    /// # Errors
    /// Reports an option that the command does not have.
    fn finish(self) -> Result<(), String> {
        self.0.first().map_or(Ok(()), |(name, _)| {
            Err(format!("unknown option `{name}`\n{USAGE}"))
        })
    }
}

/// Runs a program written by hand every way, and names the first pass that
/// changes what it does.
fn check_program(mut options: Options, source: &Path) -> Result<ExitCode, String> {
    let text = std::fs::read_to_string(source)
        .map_err(|error| format!("{} cannot be read: {error}", source.display()))?;
    let faun = options.faun()?;
    let size = options.number("--size", 3)?;
    let work = options.work();
    let oracle = Oracle {
        held_at_exit: None,
        ..options.oracle(&faun, &work)?
    };
    options.finish()?;
    let report = oracle.check(&work, &text, Sizes::one(size));
    for skip in &report.skips {
        println!("skipped: {skip:?}");
    }
    for found in &report.disagreements {
        println!(
            "{}\n== {}\n{}\n== {}\n{}",
            found.way(),
            found.reference,
            found.expected,
            found.configuration,
            found.observed
        );
        if let Configuration::Interpreted(schedule) = found.configuration {
            println!("== passes\n{}", oracle.blamed(source, schedule, size));
        }
    }
    let _ = std::fs::remove_dir_all(&work);
    if report.disagreements.is_empty() {
        println!("{} runs agree", report.compared);
        return Ok(ExitCode::SUCCESS);
    }
    Ok(ExitCode::FAILURE)
}

/// Checks the compiler's targets against the reference. With `--incumbent`,
/// compares the compiler with another one instead.
fn run(mut options: Options) -> Result<ExitCode, String> {
    let faun = options.faun()?;
    match options.path("--incumbent") {
        Some(incumbent) => compare(options, &faun, &incumbent),
        None => check(options, &faun),
    }
}

/// Copies the compiler at `faun` into `work`. The run uses the copy, so
/// building the checkout meanwhile doesn't affect it.
fn kept(faun: &Path, work: &Path, name: &str) -> Result<PathBuf, String> {
    let copy = work.join(name);
    std::fs::create_dir_all(work)
        .and_then(|()| std::fs::copy(faun, &copy))
        .map_err(|error| format!("{} cannot be copied: {error}", faun.display()))?;
    Ok(copy)
}

fn check(mut options: Options, faun: &Path) -> Result<ExitCode, String> {
    let seeds = options.seeds()?;
    let campaign = Campaign {
        oracle: options.oracle(faun, &seeds.work)?,
        seeds,
        known: Known::read(
            &options
                .path("--known")
                .unwrap_or_else(|| "src/fuzz/known".into()),
        ),
    };
    options.finish()?;
    let started = Instant::now();
    let summary = campaign.run();
    print!("{}", described(&summary, started.elapsed()));
    let _ = std::fs::remove_dir_all(&campaign.seeds.work);
    if summary.found.is_empty() {
        return Ok(ExitCode::SUCCESS);
    }
    println!("findings in {}", campaign.seeds.findings.display());
    if summary.written == campaign::WRITTEN_AT_MOST {
        println!("only the first {} were written", campaign::WRITTEN_AT_MOST);
    }
    Ok(ExitCode::FAILURE)
}

fn compare(mut options: Options, candidate: &Path, incumbent: &Path) -> Result<ExitCode, String> {
    find_measurer()?;
    let seeds = options.seeds()?;
    let comparison = Comparison {
        candidate: kept(candidate, &seeds.work, "candidate")?,
        incumbent: kept(incumbent, &seeds.work, "incumbent")?,
        size: options.number("--size", 200)?,
        factor: options.number("--factor", 2)?,
        memory: options.memory()?,
        seeds,
    };
    options.finish()?;
    let compared = comparison.run();
    let _ = std::fs::remove_dir_all(&comparison.seeds.work);
    println!(
        "{} programs, {} not measured, {} worse by over {} times: {:?}",
        compared.programs,
        compared.unmeasured,
        compared.worse.len(),
        comparison.factor,
        compared.worse
    );
    Ok(if compared.worse.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn named(names: &str) -> Result<Vec<Machine>, String> {
    names
        .split(',')
        .filter(|name| !name.is_empty())
        .map(|name| {
            Machine::ALL
                .into_iter()
                .find(|machine| machine.name() == name)
                .ok_or_else(|| format!("unknown target `{name}`\n{USAGE}"))
        })
        .collect()
}

fn described(summary: &Summary, elapsed: Duration) -> String {
    let seconds = elapsed.as_secs_f64().max(0.001);
    let mut text = format!(
        "{} programs, {} runs compared, in {seconds:.0} s\n",
        summary.programs, summary.compared
    );
    for (skip, count) in &summary.skips {
        let _ = writeln!(text, "skipped {count}: {skip:?}");
    }
    for (way, seeds) in &summary.found {
        let shown = &seeds[..seeds.len().min(8)];
        let _ = writeln!(text, "{} programs: {way}\n  seeds {shown:?}", seeds.len());
    }
    for (way, seeds) in &summary.known {
        let shown = &seeds[..seeds.len().min(8)];
        let _ = writeln!(
            text,
            "{} programs, known: {way}\n  seeds {shown:?}",
            seeds.len()
        );
    }
    if summary.found.is_empty() {
        text.push_str("no new disagreement\n");
    }
    text
}
