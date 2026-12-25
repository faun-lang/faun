//! Combines a package's documentation for several targets. A part that is the
//! same on several targets is shown once. Other parts are marked with their
//! targets.

use std::mem;

/// A value, and the titles of the targets that have it, in the order they are
/// documented.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct On<T> {
    pub targets: Vec<&'static str>,
    pub value: T,
}

/// The variants of one thing on its targets. There is always at least one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Variants<T>(Vec<On<T>>);

impl<T> Variants<T> {
    pub(crate) fn on(target: &'static str, value: T) -> Self {
        Self(vec![On {
            targets: vec![target],
            value,
        }])
    }

    /// Returns the first target's variant, for a place that shows only one.
    pub(crate) fn first(&self) -> &T {
        &self.0[0].value
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter().map(|variant| &variant.value)
    }

    pub(crate) fn targets(&self) -> Vec<&'static str> {
        let targets = self.0.iter().flat_map(|variant| &variant.targets);
        targets.copied().collect()
    }

    /// Adds the variants of targets documented after these.
    pub(crate) fn extend(&mut self, others: Self) {
        self.0.extend(others.0);
    }

    pub(crate) fn map<U>(&self, change: impl Fn(&T) -> U) -> Variants<U> {
        let variants = self.0.iter().map(|On { targets, value }| On {
            targets: targets.clone(),
            value: change(value),
        });
        Variants(variants.collect())
    }

    /// Splits each variant with `split`. A part that several variants have is
    /// returned once, with the targets of them all.
    pub(crate) fn parts<P: PartialEq>(&self, split: impl Fn(&T) -> Vec<P>) -> Vec<On<P>> {
        let mut parts = Vec::new();
        for On { targets, value } in &self.0 {
            let more = split(value).into_iter().map(|value| On {
                targets: targets.clone(),
                value,
            });
            merge(
                &mut parts,
                more.collect(),
                // A part that is twice in one variant is also twice in the
                // result.
                |known, found| {
                    known.value == found.value
                        && known
                            .targets
                            .iter()
                            .all(|target| !found.targets.contains(target))
                },
                |known, found| known.targets.extend(found.targets),
            );
        }
        parts
    }
}

/// Merges `more` into `list`, and joins the items that are the `same` in both.
/// An item that only `more` has goes before the next item they share, or at the
/// end. This keeps the order of both lists.
pub(crate) fn merge<T>(
    list: &mut Vec<T>,
    more: Vec<T>,
    same: impl Fn(&T, &T) -> bool,
    join: impl Fn(&mut T, T),
) {
    let mut waiting = Vec::new();
    for item in more {
        if let Some(at) = list.iter().position(|known| same(known, &item)) {
            let after = at + waiting.len();
            list.splice(at..at, mem::take(&mut waiting));
            join(&mut list[after], item);
        } else {
            waiting.push(item);
        }
    }
    list.append(&mut waiting);
}

/// Groups neighbouring parts that are on the same targets.
pub(crate) fn runs<T>(parts: Vec<On<T>>) -> Vec<On<Vec<T>>> {
    let mut runs: Vec<On<Vec<T>>> = Vec::new();
    for On { targets, value } in parts {
        match runs.last_mut() {
            Some(run) if run.targets == targets => run.value.push(value),
            _ => runs.push(On {
                targets,
                value: vec![value],
            }),
        }
    }
    runs
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(variants: &[(&'static str, &str)]) -> Vec<(String, String)> {
        let mut variants = variants
            .iter()
            .map(|&(target, text)| Variants::on(target, text.to_owned()));
        let mut all = variants.next().unwrap();
        variants.for_each(|more| all.extend(more));
        let split = |text: &String| text.split(' ').map(str::to_owned).collect();
        runs(all.parts(split))
            .into_iter()
            .map(|run| (run.targets.join("+"), run.value.join(" ")))
            .collect()
    }

    fn pair(targets: &str, text: &str) -> (String, String) {
        (targets.to_owned(), text.to_owned())
    }

    #[test]
    fn equal_parts_are_shown_once() {
        assert_eq!(words(&[("A", "x y"), ("B", "x y")]), [pair("A+B", "x y")]);
        assert_eq!(words(&[("A", "x x"), ("B", "x x")]), [pair("A+B", "x x")]);
    }

    #[test]
    fn a_part_of_one_target_keeps_its_place() {
        assert_eq!(
            words(&[("A", "open one two close"), ("B", "open two three close")]),
            [
                pair("A+B", "open"),
                pair("A", "one"),
                pair("A+B", "two"),
                pair("B", "three"),
                pair("A+B", "close"),
            ]
        );
    }

    #[test]
    fn unlike_things_follow_each_other() {
        assert_eq!(
            words(&[("A", "x"), ("B", "y"), ("C", "x")]),
            [pair("A+C", "x"), pair("B", "y")]
        );
    }
}
