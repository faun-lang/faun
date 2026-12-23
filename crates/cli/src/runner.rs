//! Write an image and run it natively or through its target's runner.

use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Output};

use faun_frontend::Diagnostic;
use faun_machine::targets::Target;

use crate::output::report_line;
use crate::targets::NATIVE;

pub(crate) struct Runner<'a> {
    target: &'a dyn Target,
    command: &'static [&'static str],
}

impl<'a> Runner<'a> {
    pub(crate) fn for_target(target: &'a dyn Target) -> Result<Self, Diagnostic> {
        let command = runner_command(target)?;
        Ok(Self { target, command })
    }

    /// A program stopped by a signal exits as a shell reports it: 128 plus the
    /// signal's number.
    pub(crate) fn run(
        &self,
        source: &Path,
        image: &[u8],
        args: &[OsString],
    ) -> Result<ExitCode, Diagnostic> {
        let status = self.execute(source, image, |program| program.args(args).status())?;
        if let Some(signal) = stopping_signal(status) {
            report_line(format_args!("signal {signal} stopped the program"));
            let shell = 128 + signal;
            let byte = u8::try_from(shell).unwrap_or(u8::MAX);
            return Ok(ExitCode::from(byte));
        }
        let byte = status.code().and_then(|code| u8::try_from(code).ok());
        Ok(byte.map_or(ExitCode::FAILURE, ExitCode::from))
    }

    pub(crate) fn output(&self, source: &Path, image: &[u8]) -> Result<Output, Diagnostic> {
        self.execute(source, image, Command::output)
    }

    pub(crate) fn execute<T>(
        &self,
        source: &Path,
        image: &[u8],
        start: impl FnOnce(&mut Command) -> io::Result<T>,
    ) -> Result<T, Diagnostic> {
        let directory = std::env::temp_dir().join(format!("faun-run-{}", std::process::id()));
        fs::create_dir_all(&directory).map_err(|error| file_error("create", &directory, &error))?;
        let path = directory.join(image_name(source));
        let outcome = write(self.target, image, &path).and_then(|program| {
            let mut process = self.command_for(&program);
            start(&mut process).map_err(|error| self.run_error(&process, &error))
        });
        fs::remove_dir_all(&directory).map_err(|error| file_error("remove", &directory, &error))?;
        outcome
    }

    fn command_for(&self, program: &Path) -> Command {
        match self.command {
            [] => Command::new(program),
            [bin, flags @ ..] => {
                let mut command = Command::new(bin);
                command.args(flags).arg(program);
                command
            }
        }
    }

    fn run_error(&self, process: &Command, error: &io::Error) -> Diagnostic {
        let command = Path::new(process.get_program());
        let diagnostic = file_error("run", command, error);
        if self.command.is_empty() || error.kind() != io::ErrorKind::NotFound {
            return diagnostic;
        }
        let runner = command.display();
        diagnostic
            .note(format!("{} programs run in `{runner}`", self.target.name()))
            .help(format!("install `{runner}`, and add it to the `PATH`"))
    }
}

#[cfg(unix)]
fn stopping_signal(status: std::process::ExitStatus) -> Option<i32> {
    use std::os::unix::process::ExitStatusExt;
    status.signal()
}

#[cfg(not(unix))]
fn stopping_signal(_status: std::process::ExitStatus) -> Option<i32> {
    None
}

/// An empty runner means the image runs natively.
fn runner_command(target: &dyn Target) -> Result<&'static [&'static str], Diagnostic> {
    if NATIVE.is_some_and(|native| native.name() == target.name()) {
        return Ok(&[]);
    }
    match target.name() {
        "x86_64-windows" => Ok(&["wine"]),
        "wasm32-wasi" => Ok(&["wasmtime", "run", "--dir", "."]),
        "mos6502-sim65" => Ok(&["sim65"]),
        "mos6502-nes" => Ok(&["Mesen"]),
        name => Err(
            Diagnostic::new(format!("{name} programs cannot run on this machine")).help(format!(
                "build the program instead: `faun build --target {name}`"
            )),
        ),
    }
}

/// The package's name as a file name: its folder's where the entry is
/// `main.fn`, the entry's stem otherwise. A process list and the kernel's log
/// show a running program by this name.
fn image_name(source: &Path) -> String {
    let stem = source.file_stem().unwrap_or_default();
    let folder = (source.file_name() == Some("main.fn".as_ref()))
        .then(|| fs::canonicalize(source).ok())
        .flatten()
        .and_then(|entry| Some(entry.parent()?.file_name()?.to_owned()));
    let name = folder.as_deref().unwrap_or(stem).to_string_lossy();
    let safe: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.') {
                c
            } else {
                '-'
            }
        })
        .collect();
    if safe.trim_matches(['-', '.']).is_empty() {
        "program".to_owned()
    } else {
        safe.trim_start_matches(['-', '.']).to_owned()
    }
}

/// Rejects an output path that names the program's source or another Faun file.
pub(crate) fn keep_sources(source: &Path, output: &Path) -> Result<(), Diagnostic> {
    let Ok(replaced) = fs::canonicalize(output) else {
        return Ok(());
    };
    let is_entry = fs::canonicalize(source).is_ok_and(|source| source == replaced);
    let is_module = replaced.is_file() && replaced.extension() == Some("fn".as_ref());
    if !is_entry && !is_module {
        return Ok(());
    }
    let error = Diagnostic::new(format!("output `{}` is a source file", output.display()));
    let free = output.with_extension("");
    Err(if free.exists() {
        error.help("write to another path")
    } else {
        error.help(format!("write to another path: `-o {}`", free.display()))
    })
}

pub(crate) fn write(
    target: &dyn Target,
    image: &[u8],
    output: &Path,
) -> Result<PathBuf, Diagnostic> {
    target
        .write(image, output)
        .map_err(|error| file_error("write", output, &error))
}

fn file_error(action: &str, path: &Path, error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot {action} `{}`: {error}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::image_name;
    use std::path::Path;

    #[test]
    fn image_is_named_after_its_package() {
        let folder = std::env::temp_dir().join(format!("tree map {}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let entry = folder.join("main.fn");
        std::fs::write(&entry, "").unwrap();
        let named = format!("tree-map-{}", std::process::id());
        assert_eq!(image_name(&entry), named);
        std::fs::remove_dir_all(&folder).unwrap();

        for (source, name) in [
            ("examples/nbody.fn", "nbody"),
            ("a b/sum of $x.fn", "sum-of--x"),
            ("../.hidden.fn", "hidden"),
            ("-.fn", "program"),
            ("missing/main.fn", "main"),
        ] {
            assert_eq!(image_name(Path::new(source)), name, "{source}");
        }
    }
}
