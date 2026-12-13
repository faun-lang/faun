//! Measure one application without changing discovery order or reparsing files.

use std::path::Path;
use std::time::{Duration, Instant};

use crate::{Diagnostic, Packages, Platform, Source, WithWarnings};

/// Disjoint wall times. Discovery reads and parses each module in turn.
#[derive(Debug, Default)]
pub struct Timings {
    /// Library setup, file reads, declarations and import linking.
    pub load: Duration,
    pub tokenize: Duration,
    pub parse: Duration,
    pub resolve: Duration,
    pub check: Duration,
    pub lower: Duration,
}

impl Timings {
    fn module(&mut self, file: &Source) -> Result<crate::ast::Module, Diagnostic> {
        let start = Instant::now();
        let mut lexed = start;
        let syntax = crate::parse::parse_watched(file.text(), file.id(), || lexed = Instant::now())
            .map_err(|error| error.into_diagnostic(file))?;
        self.tokenize += lexed - start;
        self.parse += lexed.elapsed();
        Ok(syntax)
    }
}

/// Like [`crate::lower_to_barb_using`], with timings for each frontend phase.
///
/// # Errors
/// Reports frontend errors or a missing application entry point.
pub fn lower_to_barb_timed(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<(WithWarnings<barb::Program>, Timings), Diagnostic> {
    let mut times = Timings::default();
    let start = Instant::now();
    let host = crate::host_path(platform)?;
    let loaded =
        crate::library::load_package(source, &host, packages, &mut |file| times.module(file))?;
    let loaded_at = Instant::now();
    times.load = (loaded_at - start).saturating_sub(times.tokenize + times.parse);
    let resolved = crate::analysis::resolve_loaded(loaded, platform.debug())?;
    let resolved_at = Instant::now();
    times.resolve = resolved_at - loaded_at;
    let checked = crate::check_resolved(resolved)?;
    let checked_at = Instant::now();
    times.check = checked_at - resolved_at;
    let application = crate::application(crate::lower_checked(checked, platform)?)?;
    times.lower = checked_at.elapsed();
    Ok((application, times))
}

#[cfg(test)]
mod tests {
    use crate::packages::Packages;
    use crate::scratch::Scratch;

    #[test]
    fn timing_preserves_the_program_warnings_and_parse_errors() {
        let files = Scratch::new("timed");
        let entry = files.write(
            "main.fn",
            "identity(x) -> x\nmain!(host) -> host.exit!(0)\n",
        );
        let platform = crate::test_platform();
        let normal = || crate::lower_to_barb_using(&entry, &platform, Packages::default());
        let timed = || super::lower_to_barb_timed(&entry, &platform, Packages::default());
        let expected = normal().unwrap();
        let (actual, _) = timed().unwrap();
        assert_eq!(actual.output, expected.output);
        assert!(!actual.warnings.is_empty());
        assert_eq!(actual.warnings, expected.warnings);
        files.write("main.fn", "main!(host) -> )\n");
        assert_eq!(timed().unwrap_err(), normal().unwrap_err());
    }
}
