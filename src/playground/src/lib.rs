//! The compiler as <https://faun-lang.org/play/> calls it. It builds a single
//! file as `faun run` and `faun test` do, and the page runs the result.

use std::path::{Path, PathBuf};

use faun_diagnostics::{Diagnostic, commands};
use faun_driver::Ran;
use faun_frontend::highlight::highlight;
use faun_frontend::packages::{self, Fetch, OpenFiles, PackageUrl};
use faun_frontend::{Reporting, WithWarnings};
use faun_machine::targets::{SymbolTable, Target};
use faun_wasm32::Wasm32Wasi;

#[cfg(target_arch = "wasm32")]
mod page;

const TARGET: &dyn Target = &Wasm32Wasi;
/// The name of the program in diagnostics.
const NAME: &str = "main.fn";

/// The bytes before a module's first section.
const HEADER: usize = 8;
const MEMORY_SECTION: u8 = 5;
const HAS_MAXIMUM: u8 = 1;
/// 4096 pages, 256 MiB, as LEB128.
const LARGEST_MEMORY: [u8; 2] = [0x80, 0x20];

pub trait Page {
    /// Runs a WebAssembly module.
    fn execute(&mut self, module: &[u8]) -> Ran;
    /// Shows text that the command would write to standard error.
    fn report(&mut self, text: &str);
}

/// Shows the program's diagnostics, or builds and executes it.
pub fn run(source: &str, page: &mut impl Page) {
    if let Err(error) = build_and_run(source, page) {
        report_line(page, error.colored(highlight));
    }
}

/// Runs the program's expectations.
pub fn test(source: &str, page: &mut impl Page) {
    if let Err(error) = run_expectations(source, page) {
        report_line(page, error.colored(highlight));
    }
}

fn build_and_run(source: &str, page: &mut impl Page) -> Result<(), Diagnostic> {
    let platform = faun_driver::platform(TARGET);
    let packages = open(source)?;
    let checked = faun_frontend::lower_to_barb_using(Path::new(NAME), &platform, packages)?;
    let barb = report_warnings(checked, page);
    let module = faun_driver::compile_barb(barb, TARGET, SymbolTable::Omitted)?;
    page.execute(&limit_memory(&module));
    Ok(())
}

fn run_expectations(source: &str, page: &mut impl Page) -> Result<(), Diagnostic> {
    let platform = faun_driver::platform(TARGET);
    let checked = faun_frontend::lower_tests_to_barb_using(
        Path::new(NAME),
        &platform,
        open(source)?,
        None,
        Reporting::Each,
    )?;
    let tests = report_warnings(checked, page);
    let report = faun_driver::test(tests, &platform, TARGET, |module| {
        Ok(page.execute(&limit_memory(module)))
    })?;
    page.report(&String::from_utf8_lossy(&report.stderr));
    for failure in report.failures {
        report_line(page, format_args!("{}\n", failure.colored()));
    }
    if let Some(error) = report.unexplained {
        report_line(page, format_args!("{}\n", error.colored(highlight)));
    }
    report_line(page, report.summary?);
    Ok(())
}

/// Limits how far the module's memory can grow, because a browser that runs out
/// of memory ends the whole page. The target writes one memory with no maximum.
fn limit_memory(module: &[u8]) -> Vec<u8> {
    let mut at = HEADER;
    while let Some(&section) = module.get(at) {
        let (size, start) = uleb(module, at + 1);
        let end = start + size;
        if section == MEMORY_SECTION {
            let [_count, _no_maximum, minimum @ ..] = &module[start..end] else {
                break;
            };
            let limits = [&[1, HAS_MAXIMUM], minimum, &LARGEST_MEMORY].concat();
            let size = u8::try_from(limits.len()).expect("two numbers are a few bytes");
            let section = [MEMORY_SECTION, size];
            return [&module[..at], &section, &limits, &module[end..]].concat();
        }
        at = end;
    }
    module.to_vec()
}

/// Reads an unsigned LEB128 number at `at`. Returns the number and the position
/// after it.
fn uleb(bytes: &[u8], mut at: usize) -> (usize, usize) {
    let mut number = 0;
    let mut shift = 0;
    loop {
        number |= usize::from(bytes[at] & 0x7F) << shift;
        shift += 7;
        at += 1;
        if bytes[at - 1] < 0x80 {
            return (number, at);
        }
    }
}

fn report_warnings<T>(checked: WithWarnings<T>, page: &mut impl Page) -> T {
    for warning in checked.warnings {
        report_line(page, format_args!("{}\n", warning.colored(highlight)));
    }
    checked.output
}

fn report_line(page: &mut impl Page, line: impl std::fmt::Display) {
    page.report(&format!("{line}\n"));
}

fn open(source: &str) -> Result<packages::Packages, Diagnostic> {
    faun_driver::load_standard();
    let open = OpenFiles::from_iter([(PathBuf::from(NAME), source.to_owned())]);
    packages::resolve_open(Path::new(NAME), &mut NoNetwork, open)
}

struct NoNetwork;

impl Fetch for NoNetwork {
    fn fetch(&mut self, url: &PackageUrl) -> Result<PathBuf, Diagnostic> {
        Err(commands::no_network_in_playground(&url.written))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Records the modules and the text that it receives. Every module it runs
    /// prints `prints` and succeeds.
    struct Recorded {
        prints: &'static str,
        modules: Vec<Vec<u8>>,
        reported: String,
    }

    impl Recorded {
        fn printing(prints: &'static str) -> Self {
            Self {
                prints,
                modules: Vec::new(),
                reported: String::new(),
            }
        }
    }

    impl Page for Recorded {
        fn execute(&mut self, module: &[u8]) -> Ran {
            self.modules.push(module.to_vec());
            Ran {
                stdout: self.prints.as_bytes().to_vec(),
                stderr: Vec::new(),
                failed_with: None,
            }
        }

        fn report(&mut self, text: &str) {
            self.reported.push_str(text);
        }
    }

    #[test]
    fn builds_a_module_with_capped_memory() {
        let mut page = Recorded::printing("");
        let source = "main!(host) -> (\n  host.println!(\"hi\")\n  host.exit!(0)\n)";
        run(source, &mut page);
        assert_eq!(page.reported, "");
        let [module] = &page.modules[..] else {
            panic!("one module");
        };
        assert!(module.starts_with(b"\0asm"));
        let capped = [MEMORY_SECTION, 5, 1, HAS_MAXIMUM, 1, 0x80, 0x20];
        assert!(module.windows(7).any(|bytes| bytes == capped));
    }

    #[test]
    fn reports_an_error_as_the_command_does() {
        let mut page = Recorded::printing("");
        run("main!(host) -> host.println!(1 + \"a\")", &mut page);
        assert_eq!(page.modules.len(), 0);
        assert!(page.reported.contains("error"), "{}", page.reported);
        assert!(page.reported.contains("main.fn:1:"), "{}", page.reported);
    }

    #[test]
    fn runs_a_failure_again_for_its_values() {
        let mut page = Recorded::printing("1-\u{1e}");
        test("expect 1 + 1 == 3", &mut page);
        assert_eq!(page.modules.len(), 2, "{}", page.reported);
        assert!(page.reported.contains("1 of 1 expectation fails"));
    }

    #[test]
    fn declines_a_package_on_the_network() {
        let mut page = Recorded::printing("");
        let hash = "1".repeat(32);
        let url = format!("https://example.org/{hash}.tar.zst");
        run(
            &format!("package {{uses: {{a: \"{url}\"}}}}\nmain!(_) -> {{}}"),
            &mut page,
        );
        assert!(page.reported.contains("no network"), "{}", page.reported);
    }
}
