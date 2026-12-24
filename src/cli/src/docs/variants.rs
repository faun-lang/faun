//! What a package documented for several targets has on each. What is the same
//! on several is one thing, and what is not says where it is.

use std::mem;

/// A value, and the titles of the targets it is on, in the order they are
/// documented.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct On<T> {
    pub targets: Vec<&'static str>,
    pub value: T,
}

/// One thing as each of its targets has it. There is always one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Variants<T>(Vec<On<T>>);

impl<T> Variants<T> {
    pub(crate) fn on(target: &'static str, value: T) -> Self {
        Self(vec![On {
            targets: vec![target],
            value,
        }])
    }

    /// The first target's, for what need not be shown for each.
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

    /// The parts that `split` finds in each, equal ones as one part.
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
                // A part repeated in one variant is as many parts.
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

/// Merges `more` into `list`, joining what is the `same` in both. What only
/// `more` has goes before what follows it there, or last, so both keep their
/// order.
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

/// Neighbours on the same targets, together.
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
