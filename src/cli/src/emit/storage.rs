//! `faun emit storage` prints each definition with its parameters, its
//! operations and their tags, in columns.

use std::fmt::{self, Display, Formatter};
use std::path::Path;

use faun_driver::memory::{Function, Memory, Place, Tag, Tone, Type};

use crate::diagnostics::working_directory;

/// The greatest width of the column of names. A longer name moves only the tags
/// on its own line.
const WIDEST: usize = 40;

pub(super) struct Listing {
    lines: Vec<Line>,
    is_colored: bool,
}

/// A line of the listing. A `File` line names the file of the lines after it.
enum Line {
    File(String),
    Tagged {
        number: Option<u32>,
        depth: usize,
        label: String,
        tags: Vec<Tag>,
    },
}

impl Listing {
    /// Lists the package's own definitions, or with `only`, those of that name
    /// in any package. Returns `None` if `only` names no definition.
    pub(super) fn of(memory: &Memory, only: Option<&str>, is_colored: bool) -> Option<Self> {
        // `Stack` and `Stack(U8)` both find the type `Stack(U8)`.
        let is_named = |name: &str, only| name == only || name.split('(').next() == Some(only);
        let is_shown =
            |name: &str, in_package: bool| only.map_or(in_package, |only| is_named(name, only));
        let functions = memory.functions.iter();
        let functions = functions.filter(|function| is_shown(&function.name, function.in_package));
        let types = memory.types.iter();
        let types = types.filter(|ty| is_shown(&ty.name, ty.in_package));
        let mut found: Vec<(&Place, Vec<Line>)> = functions
            .map(|function| (&function.at, function_lines(function)))
            .chain(types.map(|ty| (&ty.at, type_lines(ty))))
            .collect();
        if found.is_empty() && only.is_some() {
            return None;
        }
        found.sort_by_key(|(at, _)| *at);
        let mut lines = Vec::new();
        let mut file = None;
        for (at, definition) in found {
            if file != Some(&at.file) {
                file = Some(&at.file);
                lines.push(Line::File(shown(&at.file)));
            }
            lines.extend(definition);
        }
        Some(Self { lines, is_colored })
    }
}

/// Returns the path relative to the working directory, if the file is in it.
fn shown(file: &str) -> String {
    let here = working_directory();
    let inside = here.and_then(|here| Path::new(file).strip_prefix(here).ok());
    inside.map_or_else(|| file.to_owned(), |path| path.display().to_string())
}

fn type_lines(ty: &Type) -> Vec<Line> {
    vec![Line::Tagged {
        number: Some(ty.at.line),
        depth: 0,
        label: ty.name.to_string(),
        tags: ty.tags.clone(),
    }]
}

fn function_lines(function: &Function) -> Vec<Line> {
    let mut lines = vec![Line::Tagged {
        number: Some(function.at.line),
        depth: 0,
        label: format!("{} : {}", function.name, function.signature),
        tags: function.tags.clone(),
    }];
    let parameters = function.parameters.iter().map(|parameter| {
        let label = parameter.name.as_ref().unwrap_or(&parameter.ty);
        (shortened(label), &parameter.tags)
    });
    let held = parameters.chain([("result".to_owned(), &function.result)]);
    let held = held.filter(|(_, tags)| !tags.is_empty());
    lines.extend(held.map(|(label, tags)| Line::Tagged {
        number: None,
        depth: 2,
        label,
        tags: tags.clone(),
    }));
    let operations = function.operations.iter();
    lines.extend(operations.map(|operation| Line::Tagged {
        number: operation.at.as_ref().map(|at| at.line),
        depth: 1,
        label: shortened(&operation.text),
        tags: operation.tags.clone(),
    }));
    lines
}

fn shortened(text: &str) -> String {
    let room = WIDEST - 2;
    if text.chars().count() <= room {
        return text.to_owned();
    }
    let kept: String = text.chars().take(room - 3).collect();
    format!("{}...", kept.trim_end_matches(['.', ' ']))
}

impl Line {
    fn width(&self) -> usize {
        match self {
            Self::File(_) => 0,
            Self::Tagged { depth, label, .. } => 2 * depth + label.chars().count(),
        }
    }
}

impl Display for Listing {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let widths = self.lines.iter().map(Line::width);
        let width = widths.max().unwrap_or_default().min(WIDEST);
        for (at, line) in self.lines.iter().enumerate() {
            match line {
                Line::File(file) => {
                    let gap = if at == 0 { "" } else { "\n" };
                    writeln!(out, "{gap}{file}")?;
                }
                Line::Tagged {
                    number,
                    depth,
                    label,
                    tags,
                } => {
                    let number = number.map_or_else(String::new, |number| number.to_string());
                    let label = format!("{}{label}", "  ".repeat(*depth));
                    let tags = tags.iter().map(|tag| self.tag(tag));
                    let tags = tags.collect::<Vec<_>>().join(" · ");
                    writeln!(out, "{number:>5}  {label:width$}  {tags}")?;
                }
            }
        }
        Ok(())
    }
}

impl Listing {
    fn tag(&self, tag: &Tag) -> String {
        let style = match tag.tone() {
            _ if !self.is_colored => return tag.to_string(),
            Tone::Good => 32,
            Tone::Cost => 33,
            Tone::Neutral => return tag.to_string(),
            Tone::Muted => 2,
        };
        format!("\x1b[{style}m{tag}\x1b[0m")
    }
}
