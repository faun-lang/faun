//! The command line that every compiler shares.
use crate::{Target, modules, standard};
use std::{
    env, fs,
    io::Write,
    process::ExitCode,
    time::{Duration, Instant},
};

const USAGE: &str = "usage: build SOURCE -o OUTPUT [--target NAME], or library [NAME]";

/// Runs the command in the process's arguments with these targets.
///
/// `build` compiles for the machine it runs on unless `--target` names another.
#[must_use]
pub fn main(targets: &[&dyn Target]) -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    let args: Vec<_> = args.iter().map(String::as_str).collect();
    let result = match args.as_slice() {
        ["library"] => standard::report(None),
        ["library", name] => standard::report(Some(name)),
        ["build", source, "-o", output] => {
            native(targets).and_then(|target| build(target, source, output))
        }
        ["build", source, "-o", output, "--target", name] => {
            named(targets, name).and_then(|target| build(target, source, output))
        }
        _ => Err(USAGE.to_owned()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

fn named<'a>(targets: &[&'a dyn Target], name: &str) -> Result<&'a dyn Target, String> {
    let found = targets.iter().find(|t| t.name() == name);
    found.copied().ok_or_else(|| {
        let names: Vec<_> = targets.iter().map(|t| t.name()).collect();
        format!("unknown target {name}, expected {}", names.join(" or "))
    })
}

/// The target for this machine, or the only one.
fn native<'a>(targets: &[&'a dyn Target]) -> Result<&'a dyn Target, String> {
    if let [target] = targets {
        return Ok(*target);
    }
    named(
        targets,
        &format!("{}-{}", env::consts::ARCH, env::consts::OS),
    )
}

fn build(target: &dyn Target, source: &str, output: &str) -> Result<(), String> {
    let start = Instant::now();
    let text = fs::read_to_string(source).map_err(|e| format!("{source}: {e}"))?;
    let read = start.elapsed();
    let package = modules::load(source, &text)?;
    let loaded = start.elapsed();
    let mut emitter = package.compile(target)?;
    let compiled = start.elapsed();
    let image = emitter.finish();
    let finished = start.elapsed();
    write(output, image).map_err(|e| format!("{output}: {e}"))?;
    if env::var_os("TINY_TIME").is_some() {
        let times = [read, loaded, compiled, finished, start.elapsed()];
        eprintln!("{}", times.map(nanoseconds).join(" "));
    }
    Ok(())
}

fn nanoseconds(time: Duration) -> String {
    time.as_nanos().to_string()
}

/// Write a new executable file.
fn write(path: &str, image: &[u8]) -> std::io::Result<()> {
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o755);
    options.open(path)?.write_all(image)
}
