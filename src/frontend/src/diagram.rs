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

use crate::Expectation;
use crate::diagnostic::{Paint, WIDTH, cells, shown, visible};
use crate::expectations::UNIT;
use crate::highlight::{Class, highlight};
use crate::observe::{Mark, MarkKind};
use difference::{Change, Difference, differences};

const TAB: &str = "    ";

/// A value near the right edge still gets this many columns.
const VALUE: usize = WIDTH / 2;

/// Two shorter values are compared by eye.
const COMPARED: usize = WIDTH / 2;

/// How much that both sides share is shown before they differ.
const SHARED: usize = WIDTH / 4;

/// Paths up to this wide have what differs in one column.
const ALIGNED: usize = WIDTH / 3;

/// More differences than this are counted.
const LISTED: usize = 10;

const NOT_EVALUATED: &str = "(not evaluated)";

/// A false expectation and what its parts evaluated to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    pub expectation: Expectation,
    seen: Vec<Seen>,
    left: Option<String>,
    right: Option<String>,
}

/// Something to write beneath the source.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Seen {
    /// Bytes of the expectation's source.
    at: Range<usize>,
    what: What,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum What {
    Value(String),
    Remark(String),
    Skipped,
}

impl Failure {
    #[must_use]
    pub const fn of(expectation: Expectation) -> Self {
        Self {
            expectation,
            seen: Vec::new(),
            left: None,
            right: None,
        }
    }

    pub(crate) fn read(&mut self, record: &str, marks: &[Mark]) {
        for unit in record.split(char::from(UNIT)).skip(1) {
            let (number, text) = unit.split_once(':').unwrap_or((unit, ""));
            let Some(mark) = number.parse().ok().and_then(|at: usize| marks.get(at)) else {
                continue;
            };
            let what = match &mark.kind {
                MarkKind::Left => {
                    self.left = Some(text.to_owned());
                    continue;
                }
                MarkKind::Right => {
                    self.right = Some(text.to_owned());
                    continue;
                }
                MarkKind::Value => What::Value(text.to_owned()),
                MarkKind::Unshown(ty) => What::Remark(format!("(`{ty}` has no `inspect`)")),
                MarkKind::Skipped => What::Skipped,
            };
            let offset = |at: u32| {
                usize::try_from(at.saturating_sub(self.expectation.start)).expect("u32 fits usize")
            };
            let at = offset(mark.span.start)..offset(mark.span.end);
            // What encloses a part is seen after it, and replaces it.
            self.seen.retain(|seen| seen.at.start != at.start);
            self.seen.push(Seen { at, what });
        }
        self.seen.sort_by_key(|seen| seen.at.start);
    }

    /// A path beneath `base` becomes relative.
    #[must_use]
    pub fn relative_to(mut self, base: &Path) -> Self {
        self.expectation.location.make_relative_to(base);
        self
    }

    #[must_use]
    pub const fn colored(&self) -> Colored<'_> {
        Colored(self)
    }

    fn render(&self, f: &mut fmt::Formatter<'_>, paint: Paint) -> fmt::Result {
        self.write_header(f, paint)?;
        let source = self.expectation.source.trim_end();
        let indent = self.expectation.location.column - 1;
        let mut start = 0;
        for line in source.split_inclusive('\n') {
            let range = start..start + line.trim_end().len();
            start += line.len();
            // The lines below the first keep their place beside it.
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
        for seen in &self.seen {
            let end = seen.at.end.min(line.end);
            match &seen.what {
                What::Skipped => {
                    let begins = line.contains(&seen.at.start);
                    let start = if begins {
                        seen.at.start
                    } else {
                        line.start + leading_space(&source[line.clone()])
                    };
                    if start < seen.at.start || start >= end {
                        continue;
                    }
                    let start = column(start);
                    notes.push(Note {
                        column: start,
                        skipped: Some(column(end) - start),
                        text: if begins { NOT_EVALUATED } else { "" }.to_owned(),
                    });
                }
                What::Value(text) | What::Remark(text) if line.contains(&seen.at.start) => {
                    let column = column(seen.at.start);
                    let text = visible(&text.replace('\n', "\\n").replace('\t', "\\t"));
                    notes.push(Note {
                        column,
                        skipped: None,
                        text: cut(&text, WIDTH.saturating_sub(column).max(VALUE)),
                    });
                }
                What::Value(_) | What::Remark(_) => {}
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
pub struct Colored<'a>(&'a Failure);

impl fmt::Display for Colored<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.render(f, Paint::Ansi)
    }
}

/// Text to write beneath a column of a line.
struct Note {
    column: usize,
    /// The width of the code that did not run.
    skipped: Option<usize>,
    text: String,
}

/// Each note goes in the first row where it ends before what is right of it:
/// a note in the same row, or the bar of one in a lower row.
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

/// A line written from left to right at given columns.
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

/// Two long values are hard to tell apart in place, so list the parts that
/// differ, or show both from just before their first difference.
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

/// What differs begins at `column`, unless the path to it is longer.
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

/// Both values, from just before their first difference.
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
    // A shared start that fits with what follows is shown whole.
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

/// `code` without its first characters, cut to `width`, in the colours it has
/// as a whole.
fn highlighted_from(code: &str, mut skipped: usize, width: usize, paint: Paint) -> String {
    let rest: String = code.chars().skip(skipped).collect();
    let fitting = cut(&rest, width);
    let is_cut = fitting != rest;
    let mut left = fitting.chars().count() - usize::from(is_cut);
    let mut shown = String::new();
    for (class, text) in highlight(code) {
        let length = text.chars().count();
        let text: String = text.chars().skip(skipped).take(left).collect();
        skipped = skipped.saturating_sub(length);
        left -= text.chars().count();
        if !text.is_empty() {
            shown.push_str(&painted(class, &text, paint));
        }
    }
    if is_cut {
        shown.push('…');
    }
    shown
}

/// `text`, or as much of it as fits before an ellipsis.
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
    highlight(code)
        .into_iter()
        .map(|(class, text)| painted(class, text, paint))
        .collect()
}

fn painted(class: Option<Class>, text: &str, paint: Paint) -> String {
    class.map_or_else(|| text.to_owned(), |class| paint.with(style(class), text))
}

const fn style(class: Class) -> &'static str {
    match class {
        Class::Keyword => "35",
        Class::Type | Class::Effect => "34",
        Class::Number => "33",
        Class::String => "32",
        Class::Comment => DIM,
    }
}
