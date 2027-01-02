//! Draw a failed expectation with each value beneath the code it came from.
//!
//! ```text
//! expect double(3) == 7
//!        |         |
//!        6         False
//! ```

mod difference;

use std::fmt;
use std::ops::Range;
use std::path::Path;

use unicode_width::UnicodeWidthChar;

use crate::Span;
use crate::diagnostic::{Highlight, Location, Paint, WIDTH, cells, painted, shown, visible};
use difference::{Change, Difference, differences};

const TAB: &str = "    ";

/// A value near the right edge still gets this many columns.
const VALUE: usize = WIDTH / 2;

/// If neither value is wider than this, the reader can compare them in the
/// diagram.
const COMPARED: usize = WIDTH / 2;

/// How much of the text that both values share is shown before the first
/// difference.
const SHARED: usize = WIDTH / 4;

/// Differences are lined up in one column after paths that are at most this
/// wide.
const ALIGNED: usize = WIDTH / 3;

/// The most differences to list. The rest are only counted.
const LISTED: usize = 10;

const NOT_EVALUATED: &str = "(not evaluated)";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expectation {
    pub location: Location,
    pub source: String,
    /// The byte offset of `source` in its file.
    pub start: u32,
    /// The definition that this is an example of, as a caller writes it, such
    /// as `trim` or `Str.trim`.
    pub example_of: Option<String>,
}

impl Expectation {
    #[must_use]
    pub fn lines(&self) -> Range<usize> {
        let first = self.location.line;
        first..first + self.source.lines().count()
    }
}

/// A false expectation and what its parts evaluated to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    pub expectation: Expectation,
    /// In the order of their places.
    notes: Vec<(Range<usize>, Seen)>,
    left: Option<String>,
    right: Option<String>,
}

/// What running a part of an expectation showed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seen {
    Value(String),
    /// The value isn't shown because this type has no `inspect`.
    Unshown(String),
    Skipped,
    /// The sides of the `==` that made the expectation false.
    Left(String),
    Right(String),
}

impl Failure {
    #[must_use]
    pub const fn of(expectation: Expectation) -> Self {
        Self {
            expectation,
            notes: Vec::new(),
            left: None,
            right: None,
        }
    }

    /// Adds what the part at `span` of the file showed. An enclosing expression
    /// comes after its parts. If a part starts at the same place, the enclosing
    /// expression replaces it.
    ///
    /// # Panics
    /// If `usize` is smaller than 32 bits.
    pub fn add(&mut self, span: Span, seen: Seen) {
        match seen {
            Seen::Left(text) => self.left = Some(text),
            Seen::Right(text) => self.right = Some(text),
            seen => {
                let offset = |at: u32| {
                    usize::try_from(at.saturating_sub(self.expectation.start))
                        .expect("u32 fits usize")
                };
                let at = offset(span.start)..offset(span.end);
                self.notes.retain(|note| note.0.start != at.start);
                let place = self.notes.partition_point(|note| note.0.start < at.start);
                self.notes.insert(place, (at, seen));
            }
        }
    }

    /// Makes the path of the expectation relative to `base`, if it's inside it.
    #[must_use]
    pub fn relative_to(mut self, base: &Path) -> Self {
        self.expectation.location.make_relative_to(base);
        self
    }

    #[must_use]
    pub const fn colored(&self, highlight: Highlight) -> Colored<'_> {
        Colored(self, highlight)
    }

    fn render(&self, f: &mut fmt::Formatter<'_>, paint: Paint) -> fmt::Result {
        self.write_header(f, paint)?;
        let source = self.expectation.source.trim_end();
        let indent = self.expectation.location.column - 1;
        let mut start = 0;
        for line in source.split_inclusive('\n') {
            let range = start..start + line.trim_end().len();
            start += line.len();
            // Remove the first line's indentation from the later lines too, so
            // that they stay aligned.
            let outer = if range.start == 0 {
                0
            } else {
                leading_space(&source[range.clone()]).min(indent)
            };
            let range = range.start + outer..range.end;
            let text = source[range.clone()].replace('\t', TAB);
            write!(f, "\n{}", highlighted(&visible(&text), paint))?;
            let notes = self.notes(source, &range);
            write_notes(f, &notes, paint)?;
            if !notes.is_empty() && start < source.len() {
                writeln!(f)?;
            }
        }
        if let (Some(left), Some(right)) = (&self.left, &self.right) {
            write_difference(f, &visible(left), &visible(right), paint)?;
        }
        if let Some(definition) = &self.expectation.example_of {
            write!(f, "\n\nThis is an example of `{definition}`.")?;
        }
        Ok(())
    }

    fn write_header(&self, f: &mut fmt::Formatter<'_>, paint: Paint) -> fmt::Result {
        let at = &self.expectation.location;
        let path = shown(&at.path);
        let place = format!("{path}:{}:{}", at.line, at.column);
        let used = cells("── ✗ fail  ") + cells(&place);
        let rule = "─".repeat(WIDTH.saturating_sub(used).max(2));
        writeln!(
            f,
            "{} {} {} {}",
            paint.with(DIM, "──"),
            paint.with(FAIL, "✗ fail"),
            paint.with(DIM, rule),
            paint.with(PLACE, place),
        )
    }

    fn notes(&self, source: &str, line: &Range<usize>) -> Vec<Note> {
        let column = |at: usize| cells(&visible(&source[line.start..at]));
        let mut notes = Vec::new();
        for (at, seen) in &self.notes {
            let text = match seen {
                Seen::Skipped => {
                    let begins = line.contains(&at.start);
                    let start = if begins {
                        at.start
                    } else {
                        line.start + leading_space(&source[line.clone()])
                    };
                    let end = at.end.min(line.end);
                    if start < at.start || start >= end {
                        continue;
                    }
                    let start = column(start);
                    notes.push(Note {
                        column: start,
                        skipped: Some(column(end) - start),
                        text: if begins { NOT_EVALUATED } else { "" }.to_owned(),
                    });
                    continue;
                }
                Seen::Value(text) => text.clone(),
                Seen::Unshown(ty) => format!("(`{ty}` has no `inspect`)"),
                Seen::Left(_) | Seen::Right(_) => continue,
            };
            if line.contains(&at.start) {
                let column = column(at.start);
                let text = visible(&text.replace('\n', "\\n").replace('\t', "\\t"));
                notes.push(Note {
                    column,
                    skipped: None,
                    text: cut(&text, WIDTH.saturating_sub(column).max(VALUE)),
                });
            }
        }
        notes
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.render(f, Paint::Plain)
    }
}

#[derive(Debug)]
pub struct Colored<'a>(&'a Failure, Highlight);

impl fmt::Display for Colored<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.render(f, Paint::Ansi(self.1))
    }
}

/// Text to write beneath a column of a line.
struct Note {
    column: usize,
    /// The width of the code that did not run.
    skipped: Option<usize>,
    text: String,
}

/// Returns the row for each note.
///
/// Going from right to left, each note takes the first row where it ends before
/// everything on its right. That may be a note in the same row, or the `|`
/// above a note in a lower row.
fn rows(notes: &[Note]) -> Vec<usize> {
    let mut rows = vec![0; notes.len()];
    for at in (0..notes.len()).rev() {
        let end = notes[at].column + cells(&notes[at].text);
        rows[at] = (0..notes.len())
            .find(|&row| {
                let mut right = at + 1..notes.len();
                right.all(|other| rows[other] < row || end < notes[other].column)
            })
            .expect("the row below every other is free");
    }
    rows
}

fn write_notes(f: &mut fmt::Formatter<'_>, notes: &[Note], paint: Paint) -> fmt::Result {
    if notes.is_empty() {
        return Ok(());
    }
    let mut marks = Line::default();
    for note in notes {
        let mark = note
            .skipped
            .map_or_else(|| "|".to_owned(), |width| "~".repeat(width));
        marks.write(note.column, &mark, &paint.with(DIM, &mark));
    }
    write!(f, "\n{}", marks.text)?;
    let rows = rows(notes);
    let last = (rows.iter().zip(notes))
        .filter(|(_, note)| !note.text.is_empty())
        .map(|(row, _)| *row)
        .max();
    for row in 0..last.map_or(0, |last| last + 1) {
        let mut line = Line::default();
        for (note, &placed) in notes.iter().zip(&rows) {
            if placed > row {
                line.write(note.column, "|", &paint.with(DIM, "|"));
            } else if placed == row {
                let text = if note.text.starts_with("(`") || note.skipped.is_some() {
                    paint.with(DIM, &note.text)
                } else {
                    highlighted(&note.text, paint)
                };
                line.write(note.column, &note.text, &text);
            }
        }
        write!(f, "\n{}", line.text)?;
    }
    Ok(())
}

/// A line written from left to right, with each piece at a given column.
#[derive(Default)]
struct Line {
    text: String,
    column: usize,
}

impl Line {
    fn write(&mut self, column: usize, plain: &str, painted: &str) {
        if plain.is_empty() {
            return;
        }
        let space = column.saturating_sub(self.column);
        self.text.push_str(&" ".repeat(space));
        self.text.push_str(painted);
        self.column = column + cells(plain);
    }
}

/// Compares two long values under the diagram, where they are hard to tell
/// apart. It lists the parts that differ, or shows both from just before their
/// first difference.
fn write_difference(
    f: &mut fmt::Formatter<'_>,
    left: &str,
    right: &str,
    paint: Paint,
) -> fmt::Result {
    if left == right {
        return write!(f, "\n\nBoth sides print the same.");
    }
    if cells(left).max(cells(right)) <= COMPARED {
        return Ok(());
    }
    let found = differences(left, right).unwrap_or_default();
    let is_whole = |difference: &Difference<'_>| {
        difference.path.is_empty() && matches!(difference.change, Change::Changed { .. })
    };
    if found.is_empty() || found.iter().any(is_whole) {
        writeln!(f)?;
        return write_windows(f, left, right, "", paint);
    }
    write!(f, "\n\n{}", paint.with(DIM, "left → right"))?;
    let listed = &found[..found.len().min(LISTED)];
    let column = (listed.iter())
        .map(|difference| cells(&difference.path) + 2)
        .filter(|&width| width <= ALIGNED)
        .max()
        .unwrap_or(0);
    for difference in listed {
        write_part(f, difference, column, paint)?;
    }
    match found.len() - listed.len() {
        0 => Ok(()),
        1 => write!(f, "\n{}", paint.with(DIM, "and 1 more")),
        more => write!(f, "\n{}", paint.with(DIM, format!("and {more} more"))),
    }
}

/// Writes one difference. The values start at `column`, or after the path if
/// it's longer.
fn write_part(
    f: &mut fmt::Formatter<'_>,
    difference: &Difference<'_>,
    column: usize,
    paint: Paint,
) -> fmt::Result {
    let path = &difference.path;
    let label = if path.is_empty() {
        String::new()
    } else {
        format!("{path}: ")
    };
    let used = cells(&label).max(column);
    let space = " ".repeat(used - cells(&label));
    let (value, remark) = match difference.change {
        Change::Changed { left, right } => {
            if used + cells(left) + cells(" → ") + cells(right) > WIDTH {
                write!(f, "\n{path}:")?;
                return write_windows(f, left, right, "  ", paint);
            }
            let (left, right) = (highlighted(left, paint), highlighted(right, paint));
            let arrow = paint.with(DIM, "→");
            return write!(f, "\n{label}{space}{left} {arrow} {right}");
        }
        Change::OnlyLeft(value) => (value, "(only on the left)"),
        Change::OnlyRight(value) => (value, "(only on the right)"),
    };
    let room = WIDTH.saturating_sub(used + 1 + remark.len()).max(SHARED);
    let value = highlighted(&cut(value, room), paint);
    let remark = paint.with(DIM, remark);
    write!(f, "\n{label}{space}{value} {remark}")
}

/// Writes both values, from just before their first difference.
fn write_windows(
    f: &mut fmt::Formatter<'_>,
    left: &str,
    right: &str,
    indent: &str,
    paint: Paint,
) -> fmt::Result {
    let pairs = left.chars().zip(right.chars());
    let shared = pairs.take_while(|(left, right)| left == right).count();
    let room = WIDTH - "right: ".len() - indent.len();
    // If both values fit whole, don't cut the start.
    let skipped = if cells(left).max(cells(right)) <= room {
        0
    } else {
        shared.saturating_sub(SHARED)
    };
    let before = if skipped > 0 { "…" } else { "" };
    let same: String = left.chars().skip(skipped).take(shared - skipped).collect();
    let left = highlighted_from(left, skipped, room - cells(before), paint);
    let right = highlighted_from(right, skipped, room - cells(before), paint);
    write!(
        f,
        "\n{indent}left:  {before}{left}\n{indent}right: {before}{right}\n{indent}       {}{}",
        " ".repeat(cells(before) + cells(&same)),
        paint.with(FAIL, "^"),
    )
}

/// Returns `code` without its first `skipped` characters, cut to `width`. The
/// colours are the ones it has as a whole.
fn highlighted_from(code: &str, skipped: usize, width: usize, paint: Paint) -> String {
    let rest: String = code.chars().skip(skipped).collect();
    let fitting = cut(&rest, width);
    let is_cut = fitting != rest;
    let kept = fitting.chars().count() - usize::from(is_cut);
    let mut shown = painted(code, skipped, kept, paint);
    if is_cut {
        shown.push('…');
    }
    shown
}

/// Returns `text`, or if it's too wide, as much as fits before an ellipsis.
fn cut(text: &str, width: usize) -> String {
    if cells(text) <= width {
        return text.to_owned();
    }
    let mut used = 1;
    let mut shown: String = text
        .chars()
        .take_while(|character| {
            used += character.width().unwrap_or(0);
            used <= width
        })
        .collect();
    shown.push('…');
    shown
}

fn leading_space(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

const FAIL: &str = "1;31";
const PLACE: &str = "36";
const DIM: &str = "90";

fn highlighted(code: &str, paint: Paint) -> String {
    painted(code, 0, usize::MAX, paint)
}
