//! Writes a disagreement to files for a person to read: the generated program,
//! the shrunk program, and the output of both runs.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::oracle::Disagreement;
use crate::program::Program;

pub(crate) struct Finding<'a> {
    pub(crate) seed: u64,
    pub(crate) original: &'a Program,
    pub(crate) minimized: &'a Program,
    /// The size at which the minimized program fails.
    pub(crate) size: u64,
    /// The disagreement the program was shrunk for.
    pub(crate) shown: &'a Disagreement,
    pub(crate) all: &'a [Disagreement],
}

impl Finding<'_> {
    /// Writes the finding to a directory of its own under `findings`, and
    /// returns that directory.
    ///
    /// # Panics
    /// Panics if the directory cannot be written.
    pub(crate) fn write(&self, findings: &Path) -> PathBuf {
        let kind = format!("{:?}", self.shown.difference).to_lowercase();
        let directory = findings.join(format!("{}-{kind}", self.seed));
        fs::create_dir_all(&directory).expect("the findings directory can be created");
        let write = |name: &str, text: String| {
            fs::write(directory.join(name), text).expect("a finding can be written");
        };
        write("original.fn", self.original.render());
        write("minimized.fn", self.minimized.render());
        write("report.txt", self.report());
        directory
    }

    fn report(&self) -> String {
        let Disagreement {
            reference,
            configuration,
            expected,
            observed,
            ..
        } = self.shown;
        let mut report = format!(
            "seed {}\nreplay: just fuzz --seed {} --count 1\n\n\
             minimized.fn differs at size {} between\n  {}\n  {configuration}\n\n\
             The original program's runs at size {}:\n\n\
             == {}\n{expected}\n\n== {configuration}\n{observed}\n",
            self.seed, self.seed, self.size, reference, self.shown.size, reference,
        );
        let _ = writeln!(report, "\nEvery disagreement of the original program:");
        for found in self.all {
            let _ = writeln!(
                report,
                "  size {}: {} ({:?})",
                found.size, found.configuration, found.difference
            );
        }
        report
    }
}
