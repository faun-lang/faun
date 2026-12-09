//! What `faun emit` prints for a program, read one function at a time, so a
//! test can count the instructions of one kind in a function, and how
//! many of them are inside a loop.
//!
//! Enter through [`Emitted::of`]. A count is of lines containing a
//! pattern, such as `"claim "` or `"call nat.allocate"`.

use std::collections::{BTreeMap, BTreeSet};

use super::{Package, Ran, faun};

#[derive(Clone, Copy)]
pub(crate) enum Stage {
    /// Machine IR with every claim and release placed.
    Claims,
    /// The x86-64 target's program, counts and buffers written as loads,
    /// stores and calls.
    Target,
}

pub(crate) struct Emitted {
    functions: Vec<Function>,
}

pub(crate) struct Function {
    signature: String,
    lines: Vec<Line>,
}

struct Line {
    text: String,
    in_loop: bool,
    /// The regions it lies in, outermost first.
    within: Vec<String>,
}

impl Emitted {
    pub(crate) fn of(stage: Stage, source: &str) -> Self {
        Self::of_target(stage, "x86_64-linux", source)
    }

    /// [`Emitted::of`], for the target named as `faun emit --target` takes it.
    pub(crate) fn of_target(stage: Stage, target: &str, source: &str) -> Self {
        let package = Package::new("emitted", source);
        let stage = match stage {
            Stage::Claims => "claims",
            Stage::Target => "target",
        };
        let target = format!("--target={target}");
        let Ran {
            status,
            stdout: text,
            stderr,
        } = faun(&["emit", &target, stage], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{stderr}");
        let regions = regions_of(&text);
        let functions = text
            .lines()
            .filter_map(|line| {
                let (signature, entry) = line.strip_prefix("fn ")?.rsplit_once(" = ")?;
                let mut lines = Vec::new();
                let mut within = Vec::new();
                let mut seen = BTreeSet::new();
                let walk = Walk {
                    regions: &regions,
                    seen: &mut seen,
                    within: &mut within,
                    lines: &mut lines,
                };
                walk.collect(entry, false);
                Some(Function {
                    signature: signature.to_owned(),
                    lines,
                })
            })
            .collect();
        Self { functions }
    }

    /// Whether a function named `name` is emitted.
    pub(crate) fn has(&self, name: &str) -> bool {
        self.functions
            .iter()
            .any(|function| function.name() == name)
    }

    /// Lines containing `pattern`, in every function.
    pub(crate) fn count(&self, pattern: &str) -> usize {
        self.functions
            .iter()
            .map(|function| function.count(pattern))
            .sum()
    }

    /// The one function named `name`.
    ///
    /// # Panics
    ///
    /// Panics, listing the functions emitted, where none or several are:
    /// the program is then compiled another way than its test expects.
    pub(crate) fn function(&self, name: &str) -> &Function {
        let named: Vec<&Function> = self
            .functions
            .iter()
            .filter(|function| function.name() == name)
            .collect();
        let [function] = named[..] else {
            let emitted: Vec<&str> = self.functions.iter().map(Function::name).collect();
            panic!("{} functions named {name} among {emitted:?}", named.len());
        };
        function
    }
}

impl Function {
    fn name(&self) -> &str {
        let named = self
            .signature
            .split_once('(')
            .map_or(&*self.signature, |(named, _)| named);
        named.rsplit(' ').next().unwrap_or(named)
    }

    /// The parameters and results, as `name(v0: cell) -> (word)`.
    pub(crate) fn signature(&self) -> &str {
        self.signature
            .split_once(' ')
            .map_or(&*self.signature, |(_, rest)| rest)
            .trim_start_matches("start ")
    }

    pub(crate) fn count(&self, pattern: &str) -> usize {
        self.lines
            .iter()
            .filter(|line| line.text.contains(pattern))
            .count()
    }

    pub(crate) fn count_in_loops(&self, pattern: &str) -> usize {
        self.lines
            .iter()
            .filter(|line| line.in_loop && line.text.contains(pattern))
            .count()
    }

    /// Lines containing `pattern` that lie in a region holding, itself, a
    /// line containing `beside`, or inside such a region.
    pub(crate) fn count_within(&self, pattern: &str, beside: &str) -> usize {
        let holding: BTreeSet<&str> = self
            .lines
            .iter()
            .filter(|line| line.text.contains(beside))
            .filter_map(|line| line.within.last().map(String::as_str))
            .collect();
        self.lines
            .iter()
            .filter(|line| line.text.contains(pattern))
            .filter(|line| line.within.iter().any(|region| holding.contains(&**region)))
            .count()
    }

    /// Whether a line containing `first` comes before one containing
    /// `second`.
    pub(crate) fn has_before(&self, first: &str, second: &str) -> bool {
        let at = |pattern: &str| {
            self.lines
                .iter()
                .position(|line| line.text.contains(pattern))
        };
        matches!((at(first), at(second)), (Some(first), Some(second)) if first < second)
    }

    fn text(&self) -> String {
        let lines: Vec<&str> = self.lines.iter().map(|line| &*line.text).collect();
        format!("{}\n{}", self.signature, lines.join("\n"))
    }
}

/// Each region's instructions, by its name, `r12`. A region held by an
/// instruction is printed beneath it, indented, and the instructions after
/// it at the outer indentation are the outer region's again.
fn regions_of(text: &str) -> BTreeMap<&str, Vec<&str>> {
    let mut regions: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    // The regions a line lies in, each with how far its header is indented.
    let mut open: Vec<(&str, usize)> = Vec::new();
    for line in text.lines() {
        let content = line.trim_start();
        let indent = line.len() - content.len();
        let header = content
            .strip_suffix("):")
            .and_then(|header| header.split_once('('))
            .map(|(name, _)| name)
            .filter(|name| is_region(name));
        if let Some(region) = header {
            open.retain(|&(_, outer)| outer < indent);
            open.push((region, indent));
            regions.entry(region).or_default();
        } else if indent == 0 {
            open.clear();
        } else {
            open.retain(|&(_, outer)| outer < indent);
            if let Some(&(region, _)) = open.last() {
                regions.entry(region).or_default().push(content);
            }
        }
    }
    regions
}

fn is_region(word: &str) -> bool {
    word.strip_prefix('r')
        .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

/// What [`Walk::collect`] reads and writes as it walks a function's regions.
struct Walk<'a, 'b> {
    regions: &'a BTreeMap<&'b str, Vec<&'b str>>,
    seen: &'a mut BTreeSet<String>,
    /// The regions the walk is in, outermost first.
    within: &'a mut Vec<String>,
    lines: &'a mut Vec<Line>,
}

impl Walk<'_, '_> {
    /// The instructions of `region` and of every region it names, in the
    /// order they are named: a loop's body, and all inside it, marked as in
    /// a loop.
    fn collect(self, region: &str, in_loop: bool) {
        let Walk {
            regions,
            seen,
            within,
            lines,
        } = self;
        let Some(instructions) = regions.get(region) else {
            return;
        };
        if !seen.insert(region.to_owned()) {
            return;
        }
        within.push(region.to_owned());
        for instruction in instructions {
            lines.push(Line {
                text: (*instruction).to_owned(),
                in_loop,
                within: within.clone(),
            });
        }
        for instruction in instructions {
            let loops = instruction.contains("loop r");
            let named = instruction
                .split(|c: char| !c.is_ascii_alphanumeric())
                .filter(|word| is_region(word));
            for inner in named {
                let walk = Walk {
                    regions,
                    seen: &mut *seen,
                    within: &mut *within,
                    lines: &mut *lines,
                };
                walk.collect(inner, in_loop || loops);
            }
        }
        within.pop();
    }
}

impl std::fmt::Debug for Function {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text())
    }
}
