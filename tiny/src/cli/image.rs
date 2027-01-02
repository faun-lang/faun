//! Writes executables and runs them.
use super::{Result, report};
use crate::Target;
use std::{
    env,
    ffi::OsString,
    fs::{self, File, OpenOptions},
    io::{self, ErrorKind, Write},
    path::{Path, PathBuf},
    process::{self, Child, Command, ExitCode, ExitStatus, Output, Stdio},
};

/// The name of a program's executable: the folder's for a `main.fn`, and the
/// file's otherwise.
pub(super) fn name(target: &dyn Target, source: &Path) -> String {
    let name = stem(source);
    match target.extension() {
        Some(extension) => format!("{name}.{extension}"),
        None => name,
    }
}

fn stem(source: &Path) -> String {
    let stem = source.file_stem().unwrap_or_default();
    let folder = (source.file_name() == Some(super::ROOT_MODULE.as_ref()))
        .then(|| fs::canonicalize(source).ok())
        .flatten()
        .and_then(|file| Some(file.parent()?.file_name()?.to_owned()));
    let name = folder.as_deref().unwrap_or(stem).to_string_lossy();
    let is_safe = |c: char| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.');
    let safe = name.replace(|c| !is_safe(c), "-");
    match safe.trim_start_matches(['-', '.']) {
        "" => "program".to_owned(),
        name => name.to_owned(),
    }
}

/// Writes an executable. It replaces an older one, even while that is running.
pub(super) fn write(source: &Path, output: &Path, image: &[u8]) -> Result<()> {
    let result = match create(output) {
        Err(error) if error.kind() == ErrorKind::AlreadyExists => {
            keep_sources(source, output)?;
            replace(output, image)
        }
        created => created.and_then(|mut file| file.write_all(image)),
    };
    result.map_err(|error| format!("cannot write `{}`: {error}", output.display()).into())
}

fn create(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o755);
    options.open(path)
}

fn replace(output: &Path, image: &[u8]) -> io::Result<()> {
    // A device or a link is written to, and stays what it is.
    if !fs::symlink_metadata(output)?.is_file() {
        return fs::write(output, image);
    }
    let mut unfinished = output.as_os_str().to_owned();
    unfinished.push(format!(".{}.tmp", process::id()));
    let unfinished = PathBuf::from(unfinished);
    let result = create(&unfinished)
        .and_then(|mut file| file.write_all(image))
        .and_then(|()| fs::rename(&unfinished, output));
    if result.is_err() {
        // The first error is the one to report.
        fs::remove_file(&unfinished).ok();
    }
    result
}

/// Rejects an output path that names a source file.
fn keep_sources(source: &Path, output: &Path) -> Result<()> {
    let Ok(replaced) = fs::canonicalize(output) else {
        return Ok(());
    };
    let is_main = fs::canonicalize(source).is_ok_and(|source| source == replaced);
    let is_module = replaced.is_file() && replaced.extension() == Some("fn".as_ref());
    if is_main || is_module {
        return Err(format!("output `{}` is a source file", output.display()).into());
    }
    Ok(())
}

/// Runs an executable and returns its exit status. If a signal stops the
/// program, this is 128 plus the signal's number, as in a shell.
pub(super) fn run(
    target: &dyn Target,
    source: &Path,
    image: &[u8],
    args: &[OsString],
) -> Result<ExitCode> {
    let status = start(target, source, image, |command| command.args(args))?.status;
    if let Some(signal) = stopping_signal(status) {
        report(format_args!("signal {signal} stopped the program\n"));
        return Ok(ExitCode::from(
            u8::try_from(128 + signal).unwrap_or(u8::MAX),
        ));
    }
    let code = status.code().and_then(|code| u8::try_from(code).ok());
    Ok(code.map_or(ExitCode::FAILURE, ExitCode::from))
}

/// Runs an executable and returns what it writes to standard output.
pub(super) fn stdout(
    target: &dyn Target,
    source: &Path,
    image: &[u8],
) -> Result<(ExitStatus, Vec<u8>)> {
    let output = start(target, source, image, |command| {
        command.stdout(Stdio::piped())
    })?;
    Ok((output.status, output.stdout))
}

/// Runs an executable and returns what it writes to standard error, even if it stops early.
pub(super) fn stderr(target: &dyn Target, source: &Path, image: &[u8]) -> Result<Vec<u8>> {
    let output = start(target, source, image, |command| {
        command.stdout(Stdio::null()).stderr(Stdio::piped())
    })?;
    Ok(output.stderr)
}

fn start(
    target: &dyn Target,
    source: &Path,
    image: &[u8],
    set_up: impl FnOnce(&mut Command) -> &mut Command,
) -> Result<Output> {
    let folder =
        temporary_folder().map_err(|error| format!("cannot create a temporary folder: {error}"))?;
    let path = folder.join(name(target, source));
    let mut command = match target.runner() {
        [] => Command::new(&path),
        [runner, options @ ..] => {
            let mut command = Command::new(runner);
            command.args(options).arg(&path);
            command
        }
    };
    let child = create(&path)
        .and_then(|mut file| file.write_all(image))
        .and_then(|()| set_up(&mut command).spawn());
    // A running program doesn't need its file, and Ctrl-C would leave it here. Another
    // program may not have read it yet.
    if target.runner().is_empty() {
        fs::remove_dir_all(&folder).ok();
    }
    let output = child.and_then(Child::wait_with_output);
    fs::remove_dir_all(&folder).ok();
    output.map_err(|error| {
        let program = command.get_program().display();
        format!("cannot run `{program}`: {error}").into()
    })
}

/// Creates a folder that only this user can read.
fn temporary_folder() -> io::Result<PathBuf> {
    let path = env::temp_dir().join(format!("faun-run-{}", process::id()));
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder.create(&path)?;
    Ok(path)
}

#[cfg(unix)]
fn stopping_signal(status: ExitStatus) -> Option<i32> {
    std::os::unix::process::ExitStatusExt::signal(&status)
}

#[cfg(not(unix))]
fn stopping_signal(_: ExitStatus) -> Option<i32> {
    None
}

#[test]
fn executables_are_named_after_their_programs() {
    for (source, expected) in [
        ("examples/nbody.fn", "nbody"),
        ("a b/sum of $x.fn", "sum-of--x"),
        ("../.hidden.fn", "hidden"),
        ("-.fn", "program"),
        ("missing/main.fn", "main"),
    ] {
        assert_eq!(stem(Path::new(source)), expected, "{source}");
    }
}
