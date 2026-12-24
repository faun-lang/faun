//! Checks that every Faun example in the repository's Markdown and in the
//! library's comments passes.
//!
//! A ```` ```ruby ```` block in a note or a README is written to a file of
//! its own and run with `faun test`, so a definition that no longer checks,
//! or an `expect` that no longer passes, fails here rather than misleading
//! a reader. A block that is not a whole program (an excerpt, a fragment
//! that needs names around it, rejected or historical syntax shown on
//! purpose) says so in its fence, ```` ```ruby ignore ````, as Rust's
//! documentation tests do.
//!
//! A ```` ```faun ```` block in a comment of the library is a program that
//! uses what it is above, and is built for the target whose host it is in, or
//! for Linux.
//!
//! Each block is its own test, named by its file and line, so one can run
//! alone and one failure does not hide another.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use libtest_mimic::{Arguments, Failed, Trial};

fn main() {
    let arguments = Arguments::from_args();
    let root = root();
    let mut trials = Vec::new();
    for file in find_files(&root, "md") {
        let text = fs::read_to_string(&file).expect("a Markdown file is readable");
        for Block { line, code } in extract_blocks(&text, "```ruby") {
            let name = name_of(&file, &root, line);
            trials.push(Trial::test(name.clone(), move || run_block(&name, &code)));
        }
    }
    for file in find_files(&root.join("library"), "fn") {
        let text = fs::read_to_string(&file).expect("a module is readable");
        let target = target_of(&file);
        for Block { line, code } in extract_blocks(&comments(&text), "```faun") {
            let name = name_of(&file, &root, line);
            let target = target.clone();
            trials.push(Trial::test(name.clone(), move || {
                build_block(&name, &code, &target)
            }));
        }
    }
    libtest_mimic::run(&arguments, trials).exit();
}

fn name_of(file: &Path, root: &Path, line: usize) -> String {
    let shown = file.strip_prefix(root).unwrap_or(file).display();
    format!("{shown}:{line}")
}

/// The text of a module's comments, on the lines they are on.
fn comments(module: &str) -> String {
    module
        .lines()
        .map(|line| line.trim_start().strip_prefix('#').unwrap_or_default())
        .flat_map(|text| [text.strip_prefix(' ').unwrap_or(text), "\n"])
        .collect()
}

/// The target of a module in `library/targets/<target>/`, and Linux for what
/// several targets share.
fn target_of(module: &Path) -> String {
    let host = module.with_file_name("host.fn").is_file();
    let directory = module.parent().and_then(Path::file_name);
    match directory {
        Some(target) if host => target.to_string_lossy().into_owned(),
        _ => "x86_64-linux".to_owned(),
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn find_files(directory: &Path, extension: &str) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let Ok(entries) = fs::read_dir(directory) else {
        return files;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name.starts_with('.') || name == "target" || name == "node_modules" {
            continue;
        }
        if path.is_dir() {
            files.extend(find_files(&path, extension));
        } else if path.extension().is_some_and(|found| found == extension) {
            files.push(path);
        }
    }
    files.sort();
    files
}

struct Block {
    line: usize,
    code: String,
}

fn extract_blocks(text: &str, fence: &str) -> Vec<Block> {
    let mut blocks = Vec::new();
    let mut open: Option<Block> = None;
    for (index, line) in text.lines().enumerate() {
        match &mut open {
            None if line == fence => {
                open = Some(Block {
                    line: index + 1,
                    code: String::new(),
                });
            }
            None => {}
            Some(_) if line == "```" => blocks.extend(open.take()),
            Some(Block { code, .. }) => {
                code.push_str(line);
                code.push('\n');
            }
        }
    }
    blocks
}

fn run_block(name: &str, code: &str) -> Result<(), Failed> {
    run_faun(name, code, |entry| {
        vec![
            "test".into(),
            "--target".into(),
            "x86_64-linux".into(),
            entry.into(),
        ]
    })
    .map_err(|error| {
        format!("{error}\nWhere it is not a whole program, mark its fence ```ruby ignore.").into()
    })
}

fn build_block(name: &str, code: &str, target: &str) -> Result<(), Failed> {
    run_faun(name, code, |entry| {
        vec![
            "build".into(),
            "--deny-warnings".into(),
            "--target".into(),
            target.into(),
            "-o".into(),
            entry.with_extension("out").into(),
            entry.into(),
        ]
    })
    .map_err(Failed::from)
}

/// Runs `faun` with the `arguments` for a file that holds `code`.
fn run_faun(
    name: &str,
    code: &str,
    arguments: impl Fn(&Path) -> Vec<OsString>,
) -> Result<(), String> {
    let slug: String = name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
        .collect();
    let directory = std::env::temp_dir().join(format!("faun-docs-{}-{slug}", std::process::id()));
    fs::create_dir_all(&directory).map_err(|error| format!("cannot write a scratch: {error}"))?;
    let entry = directory.join("main.fn");
    fs::write(&entry, code).map_err(|error| format!("cannot write the block: {error}"))?;
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(arguments(&entry))
        .env("FAUN_CACHE", directory.join("cache"))
        .output()
        .map_err(|error| format!("cannot run faun: {error}"));
    let _ = fs::remove_dir_all(&directory);
    let output = output?;
    if output.status.success() {
        return Ok(());
    }
    Err(format!(
        "this example does not hold:\n\n{code}\n{}",
        String::from_utf8_lossy(&output.stderr)
    ))
}
