//! `faun bundle`: a package as one file, named by its hash, for a URL
//! dependency to name.
//!
//! Each entry is written alike wherever it is made, so a package bundled
//! twice is the same bytes. The root's header gets the compiler's language
//! version where it names none, since a bundle never changes. The package's
//! license files go in too, so its license travels with it.

use std::fs;
use std::path::{Path, PathBuf};

use faun_frontend::ast::{HeaderValue, Item, Module};
use faun_frontend::diagnostic::Diagnostic;
use faun_frontend::modules::LoadedProgram;
use faun_frontend::packages::{self, DependencySpec, PackageUrl};
use faun_machine::targets::Target;

use crate::fetch::Fetcher;

/// The highest zstd level short of its slowest ones.
const COMPRESSION_LEVEL: i32 = 19;

pub(crate) fn bundle(
    source: &Path,
    directory: &Path,
    target: &dyn Target,
) -> Result<PathBuf, Diagnostic> {
    let packages = Fetcher::new()?.resolve(source)?;
    let program = faun_frontend::load_program(source, &faun_driver::platform(target), packages)?;
    for DependencySpec {
        name,
        written,
        location,
        ..
    } in program.declared_dependencies()?
    {
        if !PackageUrl::is_url(&written) {
            return Err(
                Diagnostic::new(format!("dependency `{name}` is a path, not a URL"))
                    .at_location(location)
                    .note("a bundle contains one package")
                    .help("bundle that package too, and depend on its URL"),
            );
        }
    }
    let mut files = collect_files(&program)?;
    files.sort();
    let bytes = build_archive(&files)?;
    let hash = packages::base58(blake3::hash(&bytes).as_bytes());
    fs::create_dir_all(directory).map_err(|error| {
        Diagnostic::new(format!(
            "cannot write into `{}`: {error}",
            directory.display()
        ))
    })?;
    let written = directory.join(format!("{hash}.tar.zst"));
    fs::write(&written, bytes).map_err(|error| {
        Diagnostic::new(format!("cannot write `{}`: {error}", written.display()))
    })?;
    Ok(written)
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct File {
    path: String,
    text: String,
}

fn collect_files(program: &LoadedProgram) -> Result<Vec<File>, Diagnostic> {
    let root = program.module(program.entry);
    let text = program.source(program.entry).text();
    let base = root.path.parent().unwrap_or_else(|| Path::new("."));
    let mut files = vec![File {
        path: "main.fn".to_owned(),
        text: add_language_version(text, &root.syntax),
    }];
    for &id in &program.package {
        if id == program.entry {
            continue;
        }
        let path = &program.module(id).path;
        let relative = path
            .strip_prefix(base)
            .map_err(|_| {
                Diagnostic::new(format!(
                    "module `{}` is outside the package's directory",
                    path.display()
                ))
            })?
            .to_string_lossy()
            .replace('\\', "/");
        if relative == "main.fn" {
            return Err(
                Diagnostic::new("module `main.fn` is not the root of this package")
                    .note("a bundle stores the root module as `main.fn`")
                    .help("rename the module, or bundle it as the root"),
            );
        }
        files.push(File {
            path: relative,
            text: program.source(id).text().to_owned(),
        });
    }
    files.extend(find_licenses(base));
    Ok(files)
}

/// The nearest directory with license files wins, up to the repository's
/// root, so a library in a repository of its own carries the repository's.
fn find_licenses(base: &Path) -> Vec<File> {
    for directory in base.ancestors() {
        let mut found: Vec<File> = fs::read_dir(directory)
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|entry| {
                let name = entry.file_name().into_string().ok()?;
                let upper = name.to_ascii_uppercase();
                let licensing = ["LICENSE", "LICENCE", "COPYING"]
                    .iter()
                    .any(|prefix| upper.starts_with(prefix));
                let text = fs::read_to_string(entry.path()).ok()?;
                (licensing && entry.path().is_file()).then_some(File { path: name, text })
            })
            .collect();
        if !found.is_empty() {
            found.sort();
            return found;
        }
        if directory.join(".git").exists() {
            break;
        }
    }
    Vec::new()
}

fn add_language_version(text: &str, module: &Module) -> String {
    let header = module.items.iter().find_map(|item| match item {
        Item::Header(header) => Some(header),
        _ => None,
    });
    let version = concat!(
        "faun: \"",
        env!("CARGO_PKG_VERSION_MAJOR"),
        ".",
        env!("CARGO_PKG_VERSION_MINOR"),
        "\""
    );
    let Some(header) = header else {
        return format!("package {{{version}}}\n\n{text}");
    };
    let has_version = module.tree[header.fields].iter().any(|field| {
        field.name.text(text) == "faun" && matches!(field.value, HeaderValue::Text(_))
    });
    if has_version {
        return text.to_owned();
    }
    let start = usize::try_from(header.span.start).expect("a span fits usize");
    let open = start + text[start..].find('{').expect("a header opens");
    let after = &text[open + 1..];
    let inserted = if after.starts_with('\n') {
        format!("\n  {version},")
    } else if after.trim_start().starts_with('}') {
        version.to_owned()
    } else {
        format!("{version}, ")
    };
    format!("{}{inserted}{after}", &text[..=open])
}

fn build_archive(files: &[File]) -> Result<Vec<u8>, Diagnostic> {
    let failed =
        |error: std::io::Error| Diagnostic::new(format!("cannot write the bundle: {error}"));
    let mut builder = tar::Builder::new(Vec::new());
    builder.mode(tar::HeaderMode::Deterministic);
    for File { path, text } in files {
        let mut header = tar::Header::new_ustar();
        header.set_entry_type(tar::EntryType::Regular);
        header.set_size(u64::try_from(text.len()).unwrap_or(u64::MAX));
        header.set_mode(0o644);
        header.set_mtime(0);
        header.set_uid(0);
        header.set_gid(0);
        builder
            .append_data(&mut header, path, text.as_bytes())
            .map_err(failed)?;
    }
    let tarred = builder.into_inner().map_err(failed)?;
    zstd::encode_all(tarred.as_slice(), COMPRESSION_LEVEL).map_err(failed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn root_names_language_version() {
        let versioned =
            |text: &str| add_language_version(text, &faun_frontend::parse(text).unwrap());
        let version = concat!(
            "\"",
            env!("CARGO_PKG_VERSION_MAJOR"),
            ".",
            env!("CARGO_PKG_VERSION_MINOR"),
            "\""
        );
        assert_eq!(
            versioned("double(n) -> n * 2\n"),
            format!("package {{faun: {version}}}\n\ndouble(n) -> n * 2\n")
        );
        assert_eq!(
            versioned("package {}\n"),
            format!("package {{faun: {version}}}\n")
        );
        assert_eq!(
            versioned("package {uses: {}}\n"),
            format!("package {{faun: {version}, uses: {{}}}}\n")
        );
        assert_eq!(
            versioned("package {\n  uses: {},\n}\n"),
            format!("package {{\n  faun: {version},\n  uses: {{}},\n}}\n")
        );
        assert_eq!(
            versioned("package {faun: \"0.0\"}\n"),
            "package {faun: \"0.0\"}\n"
        );
    }
}
