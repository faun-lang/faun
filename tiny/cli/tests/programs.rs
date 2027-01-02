//! Compiles and runs the programs in `tiny/tests`.
//!
//! Every file in `programs` that defines `main!` is a test, and the files
//! beside it are modules that it can import. Those in `system` need an x86-64
//! Linux target. A program runs in a new directory. Comments at the top say how to run
//! it. `# run: 1, 2` runs it with the argument 1, then with 2. `# count: 0, 3`
//! passes that many arguments. `# input: "a\n"` runs it with that input. A
//! program without any of these runs once. `<name>.out` has what it writes and
//! its exit status if that isn't 0.
//!
//! Each file in `rejected` has several programs. A line `# error:` starts each
//! and has the message that the compiler must give and its place, which counts
//! lines from the next one. After `# file: ops.fn`
//! comes a module that the program can import.
//!
//! `FAUN_BLESS=1` writes the expected results. `COMPILER=target/release/faun`
//! runs `programs` with the full compiler instead, to check or write them.
//! `TARGET=aarch64-linux RUNNER=qemu-aarch64` compiles for another machine and
//! runs the programs in an emulator. So does `TARGET=wasm32-wasi
//! RUNNER=$PWD/tiny/cli/tests/wasi.mjs`.
#![cfg_attr(
    not(unix),
    allow(dead_code, unused_imports, reason = "the programs only run on Unix")
)]

mod support;

use libtest_mimic::{Arguments, Failed, Trial};
use std::{
    env,
    fmt::Write as _,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

type Check<T = ()> = Result<T, Failed>;

#[cfg(unix)]
fn main() {
    let arguments = Arguments::from_args();
    let mut trials = Vec::new();
    let root = tests().join("programs");
    let system = root.join("system");
    for path in files(&root, "fn") {
        if path.starts_with(&system) && !has_system(&path) {
            continue;
        }
        if fs::read_to_string(&path).unwrap().contains("main!") {
            trials.push(Trial::test(name(&path), move || program(&path)));
        }
    }
    let found = tests().join("../../src/cli/tests/found");
    for path in files(&found, "fn") {
        let name = format!("found/{}", path.file_stem().unwrap().to_string_lossy());
        trials.push(Trial::test(name, move || regression(&path)));
    }
    trials.push(Trial::test("every_result_has_a_program", orphans));
    // The full compiler gives other messages and generates other code.
    if env::var_os("COMPILER").is_none() {
        for path in files(&tests().join("rejected"), "fn") {
            trials.push(Trial::test(name(&path), move || rejected(&path)));
        }
        trials.extend(support::generated::trials());
    }
    libtest_mimic::run(&arguments, trials).exit();
}

#[cfg(not(unix))]
fn main() {}

/// Whether the target has the part of the library that a program uses.
fn has_system(path: &Path) -> bool {
    let name = path.file_stem().unwrap().to_str().unwrap();
    let is_macos = env::var("TARGET").map_or(cfg!(target_os = "macos"), |t| t.ends_with("macos"));
    let parts = [
        "directories",
        "programs",
        "shared_state",
        "sockets",
        "tasks",
        "time_limits",
        "unnamed_errors",
    ];
    if env::var("TARGET").is_ok_and(|t| t.starts_with("wasm")) {
        return !parts.contains(&name);
    }
    match name {
        // QEMU 8 lacks the call that opens files.
        "files" => env::var_os("RUNNER").is_none(),
        "directories" => env::var_os("RUNNER").is_none() && !is_macos,
        "programs" => !is_macos,
        _ => true,
    }
}

fn tests() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests")
}

fn name(path: &Path) -> String {
    let path = path.strip_prefix(tests()).unwrap().with_extension("");
    path.to_str().unwrap().to_owned()
}

fn orphans() -> Check {
    for path in files(&tests().join("programs"), "out") {
        if !path.with_extension("fn").exists() {
            return Err(format!("{} has no program", path.display()).into());
        }
    }
    Ok(())
}

/// Every file with an extension in a directory and those inside it.
fn files(dir: &Path, extension: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            found.extend(files(&path, extension));
        } else if path.extension().is_some_and(|e| e == extension) {
            found.push(path);
        }
    }
    found.sort();
    found
}

fn blessing() -> bool {
    env::var_os("FAUN_BLESS").is_some()
}

/// A new directory, deleted with the value.
struct Folder(PathBuf);

impl Folder {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let path =
            Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}-{n}", std::process::id()));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    /// Compile a file, and give the path of the program in this directory.
    fn compile(&self, source: &str) -> Check<Result<PathBuf, String>> {
        let compiler = env::var_os("COMPILER").map_or_else(
            || PathBuf::from(env!("CARGO_BIN_EXE_tiny-core")),
            |path| fs::canonicalize(path).unwrap(),
        );
        let image = self.0.join("program");
        let result = Command::new(compiler)
            .current_dir(&self.0)
            .env("FAUN_CACHE", self.0.join("cache"))
            .args(["build", source, "-o", "program"])
            .args(env::var("TARGET").map(|name| format!("--target={name}")))
            .output()?;
        match (result.status.code(), image.exists()) {
            (Some(0), true) => Ok(Ok(image)),
            (Some(1), false) => Ok(Err(String::from_utf8(result.stderr)?)),
            _ => Err(format!("the compiler failed: {result:?}").into()),
        }
    }

    /// Compile a program that must be valid.
    fn build(&self, text: &str) -> Check<PathBuf> {
        fs::write(self.0.join("main.fn"), text)?;
        Ok(self.compile("main.fn")??)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn execute(image: &Path, args: &[String], input: &[u8]) -> Check<Output> {
    // This limit works on every system.
    let mut child = Command::new("sh")
        .args(["-c", "ulimit -t 20; exec \"$@\"", "sh"])
        .args(env::var_os("RUNNER"))
        .arg(image)
        .args(args)
        .current_dir(image.parent().unwrap())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    // A program can exit without reading its input.
    let result = std::thread::scope(|s| {
        s.spawn(move || {
            let _ = stdin.write_all(input);
        });
        child.wait_with_output()
    })?;
    // A signal ended the program.
    if result.status.code().is_none() {
        return Err(format!("the program failed: {result:?}").into());
    }
    Ok(result)
}

/// How to run a program: its arguments, its input and a description of both.
struct Run {
    args: Vec<String>,
    input: Vec<u8>,
    title: String,
}

fn runs(text: &str) -> Vec<Run> {
    let mut runs = Vec::new();
    for line in text.lines().map_while(|l| l.strip_prefix("# ")) {
        let values = |list: &str| list.split(", ").map(str::to_owned).collect::<Vec<_>>();
        if let Some(list) = line.strip_prefix("run: ") {
            runs.extend(values(list).into_iter().map(|arg| Run {
                title: arg.clone(),
                args: vec![arg],
                input: vec![],
            }));
        } else if let Some(list) = line.strip_prefix("count: ") {
            runs.extend(values(list).into_iter().map(|n| Run {
                args: vec!["x".to_owned(); n.parse().unwrap()],
                input: vec![],
                title: format!("{n} arguments"),
            }));
        } else if let Some(input) = line.strip_prefix("input: ") {
            runs.push(Run {
                args: vec![],
                input: unescape(input),
                title: input.to_owned(),
            });
        }
    }
    if runs.is_empty() {
        runs.push(Run {
            args: vec![],
            input: vec![],
            title: "no arguments".to_owned(),
        });
    }
    runs
}

/// The bytes of a quoted string with `\n`, `\r`, `\0` and `\x80`.
fn unescape(quoted: &str) -> Vec<u8> {
    let text = quoted.strip_prefix('"').and_then(|t| t.strip_suffix('"'));
    let mut parts = text.expect("a quoted string").split('\\');
    let mut bytes = parts.next().unwrap().as_bytes().to_vec();
    for part in parts {
        let (byte, rest) = match part.split_at(1) {
            ("n", rest) => (b'\n', rest),
            ("r", rest) => (b'\r', rest),
            ("0", rest) => (0, rest),
            ("x", rest) => (u8::from_str_radix(&rest[..2], 16).unwrap(), &rest[2..]),
            (other, _) => panic!("unknown escape {other}"),
        };
        bytes.push(byte);
        bytes.extend(rest.as_bytes());
    }
    bytes
}

/// The first line of a fuzzer regression gives its single argument.
/// The rest is the expected output, shared with the full compiler.
fn regression(path: &Path) -> Check {
    let expected = fs::read_to_string(path.with_extension("out"))?;
    let (arg, printed) = expected.split_once('\n').unwrap();
    let folder = Folder::new();
    let image = folder.compile(fs::canonicalize(path)?.to_str().unwrap())??;
    let result = execute(&image, &[arg.to_owned()], &[])?;
    if !result.status.success() {
        return Err(format!("the program failed: {result:?}").into());
    }
    same(printed, &String::from_utf8(result.stdout)?)
}

fn program(path: &Path) -> Check {
    let text = fs::read_to_string(path)?;
    let folder = Folder::new();
    let image = folder.compile(fs::canonicalize(path)?.to_str().unwrap())??;
    let mut actual = String::new();
    for run in runs(&text) {
        let result = execute(&image, &run.args, &run.input)?;
        writeln!(actual, "> {}", run.title)?;
        for (name, bytes) in [("", &result.stdout), ("stderr: ", &result.stderr)] {
            for line in bytes.split_inclusive(|&b| b == b'\n') {
                let line = std::str::from_utf8(line)?;
                let (line, end) = line.strip_suffix('\n').map_or((line, "%"), |l| (l, ""));
                let line = line.replace('\0', "\\0").replace('\r', "\\r");
                writeln!(actual, "{name}{line}{end}")?;
            }
        }
        if let Some(code @ 1..) = result.status.code() {
            writeln!(actual, "exit {code}")?;
        }
    }
    let golden = path.with_extension("out");
    if blessing() {
        return Ok(fs::write(golden, actual)?);
    }
    let expected = fs::read_to_string(&golden).map_err(|e| format!("{}: {e}", golden.display()))?;
    same(&expected, &actual)
}

fn same(expected: &str, actual: &str) -> Check {
    if expected == actual {
        return Ok(());
    }
    Err(format!("expected\n{expected}\nbut got\n{actual}").into())
}

/// The message of an error, and the place in the source file if it has one.
fn summary(error: &str) -> String {
    let mut lines = error.lines();
    let message = lines.next().unwrap_or_default();
    let message = message.strip_prefix("error: ").unwrap_or(message);
    let place = lines
        .next()
        .and_then(|l| l.trim_start().strip_prefix("--> "));
    place.map_or_else(|| message.to_owned(), |at| format!("{message} at {at}"))
}

fn rejected(path: &Path) -> Check {
    let text = fs::read_to_string(path)?;
    let mut actual = String::new();
    for case in text.split("# error:").skip(1) {
        let (_, program) = case.split_once('\n').unwrap();
        let folder = Folder::new();
        let mut files = program.split("# file: ");
        fs::write(folder.0.join("main.fn"), files.next().unwrap().trim_end())?;
        for file in files {
            let (name, text) = file.split_once('\n').unwrap();
            fs::write(folder.0.join(name), text)?;
        }
        let Err(error) = folder.compile("main.fn")? else {
            return Err(format!("this compiles:\n{program}").into());
        };
        write!(actual, "# error: {}\n{program}", summary(&error))?;
    }
    if blessing() {
        return Ok(fs::write(path, actual)?);
    }
    same(&text, &actual)
}
