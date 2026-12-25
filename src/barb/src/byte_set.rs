//! Sets of bytes that a search can test for a whole word or vector at once.

/// The most runs in a set. Each one adds a few instructions for every word or
/// vector that a search reads.
const RUNS: usize = 4;

/// A range of bytes, including both ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ByteRun {
    pub low: u8,
    pub high: u8,
}

impl ByteRun {
    /// Returns whether a search can test this run by comparing the low seven
    /// bits of a byte. It must be a single byte, contain only ASCII, or contain
    /// every byte above ASCII.
    const fn is_testable(self) -> bool {
        self.low == self.high || self.high < 128 || (self.low <= 128 && self.high == u8::MAX)
    }
}

/// A set of one to four runs of bytes, in ascending order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ByteSet {
    runs: [ByteRun; RUNS],
    count: u8,
}

impl ByteSet {
    /// Returns the set of bytes that `test` accepts, if a search can test it.
    #[must_use]
    pub fn of(test: impl Fn(u8) -> bool) -> Option<Self> {
        let mut set = Self {
            runs: [ByteRun { low: 0, high: 0 }; RUNS],
            count: 0,
        };
        for byte in (0..=u8::MAX).filter(|&byte| test(byte)) {
            let last = set.runs[..usize::from(set.count)].last_mut();
            match last {
                Some(run) if run.high.checked_add(1) == Some(byte) => run.high = byte,
                _ => {
                    *set.runs.get_mut(usize::from(set.count))? = ByteRun {
                        low: byte,
                        high: byte,
                    };
                    set.count += 1;
                }
            }
        }
        (set.count > 0 && set.runs().iter().all(|run| run.is_testable())).then_some(set)
    }

    #[must_use]
    pub fn runs(&self) -> &[ByteRun] {
        &self.runs[..usize::from(self.count)]
    }

    #[must_use]
    pub fn contains(&self, byte: u8) -> bool {
        self.runs()
            .iter()
            .any(|run| (run.low..=run.high).contains(&byte))
    }
}

#[cfg(test)]
mod tests {
    use super::{ByteRun, ByteSet};

    #[test]
    fn holds_the_bytes_its_test_does() {
        let test = |byte: u8| byte < 0x20 || byte == b'"' || byte == b'\\' || byte >= 0x80;
        let set = ByteSet::of(test).unwrap();
        assert_eq!(set.runs().len(), 4);
        assert_eq!(set.runs()[0], ByteRun { low: 0, high: 31 });
        assert!((0..=u8::MAX).all(|byte| set.contains(byte) == test(byte)));
    }

    #[test]
    fn declines_sets_a_search_cannot_test() {
        assert_eq!(ByteSet::of(|_| false), None);
        assert_eq!(ByteSet::of(|byte| b"acegi".contains(&byte)), None);
        assert_eq!(ByteSet::of(|byte| (100..200).contains(&byte)), None);
        assert_eq!(ByteSet::of(|byte| (130..=140).contains(&byte)), None);
    }
}
