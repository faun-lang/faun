//! `faun emit`: print a stage of a program, whole or one function of it,
//! or what one machine IR pass changed.
//!
//! Enter through [`emit`]. A [`View`] says which part of the stage to print
//! and how.

use std::fmt::Write as _;
use std::path::Path;

use faun_core::ir::{Detail, FunctionId, Program, Rendering, Residue};
use faun_core::targets::{PREPARATION_PASSES, Target};
use faun_frontend::diagnostic::Diagnostic;

use crate::args::Stage;
use crate::resolve_packages;

/// Which part of a stage `emit` prints, and how.
#[derive(Clone, Debug, Default)]
pub(crate) struct View {
    /// The function to print, in place of the whole program.
    pub(crate) only: Option<String>,
    pub(crate) reach: Reach,
    pub(crate) detail: Detail,
    /// The machine IR pass whose result is printed, in place of the stage's.
    pub(crate) after: Option<String>,
    pub(crate) shown: Shown,
}

/// Whether the functions a chosen function calls are printed with it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Reach {
    #[default]
    Itself,
    Callees,
}

/// What is printed of the pass `--after` names.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Shown {
    /// The program the pass returned.
    #[default]
    Result,
    /// Each function the pass changed, its lines marked as removed or added.
    Changes,
}

pub(crate) fn emit(
    stage: Stage,
    source: &Path,
    target: &dyn Target,
    view: &View,
) -> Result<(), Diagnostic> {
    let barb = faun_frontend::lower_to_barb_using(
        source,
        &faun_driver::platform(target),
        &resolve_packages(source)?,
    )?
    .output;
    let barb = faun_driver::optimize(barb, target);
    let machine = || faun_driver::lower_to_machine_ir(&barb, target);
    if let Some(refused) = refused(stage, view) {
        return Err(refused);
    }
    let text = match stage {
        Stage::Barb => match &view.only {
            Some(name) => barb_definitions(&barb.render(), name, view.reach)?,
            None => barb.render(),
        },
        Stage::Residue => residue(&barb, target)?,
        Stage::Machine | Stage::Target if view.after.is_some() => {
            let pass = view.after.as_deref().unwrap_or_default();
            let around = Around::pass(&barb, target, pass)?;
            match view.shown {
                Shown::Result => rendered(&around.after, view)?,
                Shown::Changes => changes(&around, pass, view)?,
            }
        }
        Stage::Machine => rendered(&machine()?, view)?,
        Stage::Claims => rendered(
            &faun_core::ir::elide_claims(
                &faun_core::ir::place_claims(&machine()?, target.word(), target.heap()),
                target.word(),
            ),
            view,
        )?,
        Stage::Target => rendered(&target.prepare(&machine()?).map_err(Diagnostic::new)?, view)?,
    };
    print!("{text}");
    Ok(())
}

/// Why `view` cannot be printed of `stage`, if it cannot.
fn refused(stage: Stage, view: &View) -> Option<Diagnostic> {
    let of_passes = view.after.is_some() || view.detail == Detail::Compact;
    match stage {
        _ if view.shown == Shown::Changes && view.after.is_none() => Some(
            Diagnostic::new("`--changes` needs the pass whose changes to print")
                .help("name it with `--after PASS`; `faun emit residue` lists the passes"),
        ),
        Stage::Barb | Stage::Residue if of_passes => Some(
            Diagnostic::new("`--after` and `--compact` are for machine IR")
                .help("print the `machine`, `claims` or `target` stage"),
        ),
        Stage::Claims if view.after.is_some() => Some(
            Diagnostic::new("`--after` prints a pass in place of a stage")
                .help("print the `machine` or `target` stage with it"),
        ),
        _ => None,
    }
}

fn rendered(program: &Program, view: &View) -> Result<String, Diagnostic> {
    let chosen = chosen(program, view)?;
    Ok(program.render_with(Rendering {
        functions: chosen.as_deref(),
        detail: view.detail,
    }))
}

/// The functions `view` asks for, or none where it asks for all.
fn chosen(program: &Program, view: &View) -> Result<Option<Vec<FunctionId>>, Diagnostic> {
    let Some(name) = &view.only else {
        return Ok(None);
    };
    let named = program.functions_named(name);
    if named.is_empty() {
        let defined: Vec<&str> = program
            .functions()
            .iter()
            .filter(|function| function.body().is_some())
            .map(|function| program.name(function.name))
            .collect();
        return Err(no_definition(name, &defined));
    }
    Ok(Some(match view.reach {
        Reach::Itself => named,
        Reach::Callees => program.reached_from(&named),
    }))
}

fn no_definition(name: &str, names: &[&str]) -> Diagnostic {
    Diagnostic::new(format!("this stage has no definition named `{name}`"))
        .note("a definition called in one place is written into its caller, and a copy made for one use is named for that use")
        .help(format!("it has: {}", names.join(", ")))
}

/// The program before and after one pass.
struct Around {
    before: Option<Program>,
    after: Program,
}

impl Around {
    fn pass(barb: &barb::Optimized, target: &dyn Target, pass: &str) -> Result<Self, Diagnostic> {
        let mut last: Option<Program> = None;
        let mut found: Option<Self> = None;
        let mut watch = |name: &'static str, program: &Program| {
            if found.is_none() && name == pass {
                found = Some(Self {
                    before: last.take(),
                    after: program.clone(),
                });
            } else if found.is_none() {
                last = Some(program.clone());
            }
        };
        let machine = faun_driver::lower_to_machine_ir_watched(barb, target, &mut watch)?;
        if PREPARATION_PASSES.contains(&pass) {
            target
                .prepare_watched(&machine, &mut watch)
                .map_err(Diagnostic::new)?;
        }
        found.ok_or_else(|| {
            let passes: Vec<&str> = faun_core::MACHINE_PASSES
                .into_iter()
                .chain(PREPARATION_PASSES)
                .collect();
            Diagnostic::new(format!("no machine IR pass is named `{pass}`"))
                .help(format!("the passes are: {}", passes.join(", ")))
        })
    }
}

/// Each function `pass` changed, every line of it marked: ` ` where the
/// pass kept it, `-` where it was only before and `+` where it is only
/// after. A pass renumbers values, so two lines are the same line where
/// they differ only in the numbers of values and regions.
fn changes(around: &Around, pass: &str, view: &View) -> Result<String, Diagnostic> {
    let after = &around.after;
    let chosen = chosen(after, view)?;
    let before = around
        .before
        .as_ref()
        .map(|program| program.render_bodies(view.detail))
        .unwrap_or_default();
    let mut out = String::new();
    for (at, body) in after.render_bodies(view.detail).iter().enumerate() {
        let id = FunctionId::at(at);
        let Some(body) = body else { continue };
        if chosen.as_ref().is_some_and(|ids| !ids.contains(&id)) {
            continue;
        }
        let old = before.get(at).and_then(Option::as_deref).unwrap_or("");
        let marked = Marked::of(old, body);
        if marked.changed != 0 {
            let _ = writeln!(
                out,
                "# {pass} changed {} lines of {}",
                marked.changed,
                after.name(after.function(id).name)
            );
            out.push_str(&marked.text);
            out.push('\n');
        }
    }
    if out.is_empty() {
        let _ = writeln!(out, "# {pass} changed nothing");
    }
    Ok(out)
}

/// Two texts as one, line by line.
struct Marked {
    text: String,
    changed: usize,
}

impl Marked {
    fn of(before: &str, after: &str) -> Self {
        let old: Vec<&str> = before.lines().collect();
        let new: Vec<&str> = after.lines().collect();
        let old_keys: Vec<String> = old.iter().map(|line| unnumbered(line)).collect();
        let new_keys: Vec<String> = new.iter().map(|line| unnumbered(line)).collect();
        let mut marked = Self {
            text: String::new(),
            changed: 0,
        };
        let Some(common) = CommonRuns::of(&old_keys, &new_keys) else {
            for line in old {
                marked.line('-', line);
            }
            for line in new {
                marked.line('+', line);
            }
            return marked;
        };
        let (mut i, mut j) = (0, 0);
        while i < old.len() || j < new.len() {
            if i < old.len() && j < new.len() && old_keys[i] == new_keys[j] {
                marked.line(' ', new[j]);
                (i, j) = (i + 1, j + 1);
            } else if j == new.len()
                || (i < old.len() && common.at(i + 1, j) >= common.at(i, j + 1))
            {
                marked.line('-', old[i]);
                i += 1;
            } else {
                marked.line('+', new[j]);
                j += 1;
            }
        }
        marked
    }

    fn line(&mut self, mark: char, line: &str) {
        self.changed += usize::from(mark != ' ');
        let _ = writeln!(self.text, "{mark} {line}");
    }
}

/// For each pair of positions in two texts, how many lines the longest
/// run common to what follows both has.
struct CommonRuns {
    width: usize,
    lengths: Vec<u32>,
}

impl CommonRuns {
    /// Beyond this many pairs of lines no table is built, and the texts
    /// are printed one after the other.
    const MOST_PAIRS: usize = 16_000_000;

    fn of(old: &[String], new: &[String]) -> Option<Self> {
        if old.len().saturating_mul(new.len()) > Self::MOST_PAIRS {
            return None;
        }
        let width = new.len() + 1;
        let mut lengths = vec![0u32; (old.len() + 1) * width];
        for i in (0..old.len()).rev() {
            for j in (0..new.len()).rev() {
                lengths[i * width + j] = if old[i] == new[j] {
                    lengths[(i + 1) * width + j + 1] + 1
                } else {
                    lengths[(i + 1) * width + j].max(lengths[i * width + j + 1])
                };
            }
        }
        Some(Self { width, lengths })
    }

    fn at(&self, old: usize, new: usize) -> u32 {
        self.lengths[old * self.width + new]
    }
}

/// `line` with the number of each value and region left out.
fn unnumbered(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut after_word = false;
    let mut chars = line.chars().peekable();
    while let Some(c) = chars.next() {
        out.push(c);
        let names = matches!(c, 'v' | 'r') && !after_word;
        if names && chars.peek().is_some_and(char::is_ascii_digit) {
            while chars.next_if(char::is_ascii_digit).is_some() {}
        }
        after_word = c.is_ascii_alphanumeric() || c == '_';
    }
    out
}

/// The definitions of Barb's text called `name`, and with [`Reach::Callees`]
/// every definition they call. Barb prints a definition as a block that a
/// blank line ends, its first line starting with its name.
fn barb_definitions(text: &str, name: &str, reach: Reach) -> Result<String, Diagnostic> {
    let blocks: Vec<&str> = text.split("\n\n").collect();
    let mut wanted: Vec<bool> = blocks
        .iter()
        .map(|block| definition_name(block) == Some(name))
        .collect();
    if !wanted.contains(&true) {
        let names: Vec<&str> = blocks
            .iter()
            .filter_map(|block| definition_name(block))
            .collect();
        return Err(no_definition(name, &names));
    }
    let mut grew = reach == Reach::Callees;
    while grew {
        grew = false;
        for at in 0..blocks.len() {
            let Some(callee) = definition_name(blocks[at]).filter(|_| !wanted[at]) else {
                continue;
            };
            let call = format!("{callee}(");
            let is_read = blocks.iter().zip(&wanted).any(|(block, &wanted)| {
                wanted && block.lines().skip(1).any(|line| calls(line, &call))
            });
            if is_read {
                wanted[at] = true;
                grew = true;
            }
        }
    }
    let chosen: Vec<&str> = blocks
        .iter()
        .zip(wanted)
        .filter(|&(_, wanted)| wanted)
        .map(|(&block, _)| block.trim_end())
        .collect();
    Ok(format!("{}\n", chosen.join("\n\n")))
}

/// The name of the definition a block of Barb's text prints, if it prints
/// one and not a type.
fn definition_name(block: &str) -> Option<&str> {
    let header = block.lines().next().unwrap_or("");
    let (named, _) = header.split_once('(')?;
    (!named.contains(" = ")).then(|| named.trim_start_matches("start "))
}

/// Whether `line` calls what `call` names, and not a definition whose
/// name only ends with it.
fn calls(line: &str, call: &str) -> bool {
    line.match_indices(call).any(|(at, _)| {
        line[..at]
            .chars()
            .next_back()
            .is_none_or(|before| !(before.is_alphanumeric() || matches!(before, '.' | '_' | '+')))
    })
}

/// A table of what each machine IR pass left behind: a row for each pass,
/// a column for each kind.
fn residue(barb: &barb::Optimized, target: &dyn Target) -> Result<String, Diagnostic> {
    let mut table = format!("pass\t{}\n", Residue::NAMES.join("\t"));
    let mut row = |pass: &'static str, program: &Program| {
        let counts = Residue::of(program).counts().map(|count| count.to_string());
        let _ = writeln!(table, "{pass}\t{}", counts.join("\t"));
    };
    let machine = faun_driver::lower_to_machine_ir_watched(barb, target, &mut row)?;
    target
        .prepare_watched(&machine, &mut row)
        .map_err(Diagnostic::new)?;
    Ok(table)
}
