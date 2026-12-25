//! Generates random programs that pass files around, and checks that every path
//! through each one consumes each file exactly once.
//!
//! Each program opens one to three files and passes them to `run!`. The body of
//! `run!` reads them, closes them, passes them to helpers, groups them in
//! tuples, lists, a `Chain`, a `Result` or a `Bundle`, and branches on a
//! `Bool`.
//!
//! Some bodies are then broken on one path: a file is left open, consumed
//! twice, or read after it was consumed or moved. The checker must reject each
//! broken program and accept the others.
//!
//! An accepted program is also run. It must leave no file open and use none
//! that it closed. This finds a program that the checker shouldn't have
//! accepted, even if the generator made it by mistake.

use std::fmt::Write as _;

use crate::support::{Package, Tracked, run_tracking_files};
use faun_x86_64::X86_64_LINUX;

/// `FAUN_RESOURCE_CASES` overrides this count.
const CASES: usize = 80;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    File,
    Tuple(Box<Self>, Box<Self>),
    Chain,
    Result,
    /// `Bundle` and `Wrapper` refer to each other, so each can contain a file
    /// through the other.
    Bundle,
    Wrapper,
}

#[derive(Clone, Debug)]
enum Step {
    Read(String),
    Peek(String),
    Close(String),
    CloseVia(String),
    ClosePair(String, String),
    CloseList(Vec<String>),
    Tuple(String, String, String),
    Split(String, String, String),
    Link(String, String, Option<String>),
    CloseChain(String),
    Wrap(String, String),
    Release(String),
    Bind(String, String),
    Wrap2(String, String),
    CloseBundle(String),
    CloseWrapper(String),
}

impl Step {
    /// Returns the names that this step closes, passes on or moves into another
    /// value.
    fn consumed_names(&self) -> Vec<String> {
        match self {
            Self::Read(_) | Self::Peek(_) => Vec::new(),
            Self::Close(name)
            | Self::CloseVia(name)
            | Self::Split(name, _, _)
            | Self::CloseChain(name)
            | Self::Wrap(_, name)
            | Self::Release(name)
            | Self::Bind(_, name)
            | Self::Wrap2(_, name)
            | Self::CloseBundle(name)
            | Self::CloseWrapper(name) => vec![name.clone()],
            Self::ClosePair(first, second) | Self::Tuple(_, first, second) => {
                vec![first.clone(), second.clone()]
            }
            Self::CloseList(names) => names.clone(),
            Self::Link(_, file, onto) => {
                std::iter::once(file.clone()).chain(onto.clone()).collect()
            }
        }
    }

    /// Returns whether this step closes what it consumes. Other steps move it.
    const fn is_consuming(&self) -> bool {
        matches!(
            self,
            Self::Close(_)
                | Self::CloseVia(_)
                | Self::ClosePair(..)
                | Self::CloseList(_)
                | Self::CloseChain(_)
                | Self::Release(_)
                | Self::CloseBundle(_)
                | Self::CloseWrapper(_)
        )
    }
}

#[derive(Clone, Debug)]
struct Block {
    steps: Vec<Step>,
    branch: Option<Branch>,
}

#[derive(Clone, Debug)]
struct Branch {
    condition: usize,
    yes: Box<Block>,
    no: Box<Block>,
}

#[derive(Clone, Debug)]
struct Owned {
    name: String,
    kind: Kind,
}

#[derive(Clone, Copy, Debug)]
enum Broken {
    LeftOpen,
    ConsumedTwice,
    ReadMoved,
}

/// Draws the same numbers every run.
struct Draw(u64);

impl Draw {
    const fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound).expect("a small bound"))
            .expect("below a usize")
    }
}

/// `name_count` counts every name created so far, so each new name is unique.
struct BodyBuilder<'a> {
    draw: &'a mut Draw,
    name_count: &'a mut usize,
}

impl BodyBuilder<'_> {
    fn create_name(&mut self, kind: &Kind) -> String {
        *self.name_count += 1;
        let prefix = match kind {
            Kind::File => "f",
            Kind::Tuple(..) => "t",
            Kind::Chain => "k",
            Kind::Result => "r",
            Kind::Bundle => "u",
            Kind::Wrapper => "w",
        };
        format!("{prefix}{}", self.name_count)
    }

    fn draw_step(&mut self, open: &mut Vec<Owned>) -> Step {
        loop {
            // Types that refer to each other are drawn twice as often, because
            // a file inside the other type is the hardest case to check.
            let choice = self.draw.below(20);
            let drawn = match choice {
                0..=5 => self.draw_file_step(choice, open),
                6..=11 => self.draw_container_step(choice, open),
                _ => self.draw_bundle_step(choice % 4, open),
            };
            if let Some(step) = drawn {
                apply_step(&step, open);
                return step;
            }
        }
    }

    fn pick_name(&mut self, open: &[Owned], predicate: fn(&Kind) -> bool) -> Option<String> {
        let names: Vec<&String> = open
            .iter()
            .filter(|held| predicate(&held.kind))
            .map(|held| &held.name)
            .collect();
        (!names.is_empty()).then(|| names[self.draw.below(names.len())].clone())
    }

    fn draw_file_step(&mut self, choice: usize, open: &[Owned]) -> Option<Step> {
        let file = self.pick_name(open, |kind| *kind == Kind::File)?;
        Some(match choice {
            0 => Step::Read(file),
            1 => Step::Peek(file),
            2 => Step::Close(file),
            3 => Step::CloseVia(file),
            4 => {
                let other = open
                    .iter()
                    .find(|held| held.kind == Kind::File && held.name != file)?;
                Step::ClosePair(file, other.name.clone())
            }
            _ => Step::CloseList(
                open.iter()
                    .filter(|held| held.kind == Kind::File)
                    .filter(|_| self.draw.below(2) == 0)
                    .map(|held| held.name.clone())
                    .collect(),
            ),
        })
    }

    fn draw_container_step(&mut self, choice: usize, open: &[Owned]) -> Option<Step> {
        let file = |builder: &mut Self| builder.pick_name(open, |kind| *kind == Kind::File);
        Some(match choice {
            6 if open.len() >= 2 => {
                let first = self.draw.below(open.len());
                let second = (first + 1 + self.draw.below(open.len() - 1)) % open.len();
                let kind = Kind::Tuple(
                    Box::new(open[first].kind.clone()),
                    Box::new(open[second].kind.clone()),
                );
                let name = self.create_name(&kind);
                Step::Tuple(name, open[first].name.clone(), open[second].name.clone())
            }
            7 => {
                let tuple = self.pick_name(open, |kind| matches!(kind, Kind::Tuple(..)))?;
                let Some(Owned {
                    kind: Kind::Tuple(first, second),
                    ..
                }) = open.iter().find(|held| held.name == tuple)
                else {
                    unreachable!("the selected resource must be an open tuple")
                };
                let (first, second) = (*first.clone(), *second.clone());
                Step::Split(tuple, self.create_name(&first), self.create_name(&second))
            }
            8 => {
                let file = file(self)?;
                let onto = self
                    .pick_name(open, |kind| *kind == Kind::Chain)
                    .filter(|_| self.draw.below(2) == 0);
                Step::Link(self.create_name(&Kind::Chain), file, onto)
            }
            9 => Step::CloseChain(self.pick_name(open, |kind| *kind == Kind::Chain)?),
            10 => {
                let file = file(self)?;
                Step::Wrap(self.create_name(&Kind::Result), file)
            }
            11 => Step::Release(self.pick_name(open, |kind| *kind == Kind::Result)?),
            _ => return None,
        })
    }

    fn draw_bundle_step(&mut self, choice: usize, open: &[Owned]) -> Option<Step> {
        Some(match choice {
            0 => {
                let file = self.pick_name(open, |kind| *kind == Kind::File)?;
                Step::Bind(self.create_name(&Kind::Bundle), file)
            }
            1 => {
                let bundle = self.pick_name(open, |kind| *kind == Kind::Bundle)?;
                Step::Wrap2(self.create_name(&Kind::Wrapper), bundle)
            }
            2 => Step::CloseBundle(self.pick_name(open, |kind| *kind == Kind::Bundle)?),
            _ => Step::CloseWrapper(self.pick_name(open, |kind| *kind == Kind::Wrapper)?),
        })
    }

    fn finish(&mut self, open: &mut Vec<Owned>) -> Vec<Step> {
        let mut steps = Vec::new();
        while let Some(Owned { name, kind }) = open.first().cloned() {
            let step = match kind {
                Kind::File if self.draw.below(2) == 0 => Step::Close(name),
                Kind::File => Step::CloseVia(name),
                Kind::Chain => Step::CloseChain(name),
                Kind::Result => Step::Release(name),
                Kind::Bundle => Step::CloseBundle(name),
                Kind::Wrapper => Step::CloseWrapper(name),
                Kind::Tuple(first, second) => {
                    Step::Split(name, self.create_name(&first), self.create_name(&second))
                }
            };
            apply_step(&step, open);
            steps.push(step);
        }
        steps
    }

    /// Every path through the block consumes each of `open` exactly once.
    fn draw_block(&mut self, mut open: Vec<Owned>, depth: usize) -> Block {
        let mut steps = Vec::new();
        for _ in 0..self.draw.below(5) {
            if open.is_empty() {
                break;
            }
            steps.push(self.draw_step(&mut open));
        }
        if !open.is_empty() && depth > 0 && self.draw.below(2) == 0 {
            let condition = self.draw.below(2);
            let yes = self.draw_block(open.clone(), depth - 1);
            let no = self.draw_block(open, depth - 1);
            return Block {
                steps,
                branch: Some(Branch {
                    condition,
                    yes: Box::new(yes),
                    no: Box::new(no),
                }),
            };
        }
        steps.extend(self.finish(&mut open));
        Block {
            steps,
            branch: None,
        }
    }
}

fn apply_step(step: &Step, open: &mut Vec<Owned>) {
    let kind_of = |open: &[Owned], name: &str| {
        open.iter()
            .find(|held| held.name == name)
            .map(|held| held.kind.clone())
            .expect("the resource must have an open binding")
    };
    let held = |name: &String, kind| Owned {
        name: name.clone(),
        kind,
    };
    let created = match step {
        Step::Tuple(name, first, second) => vec![held(
            name,
            Kind::Tuple(
                Box::new(kind_of(open, first)),
                Box::new(kind_of(open, second)),
            ),
        )],
        Step::Split(tuple, first, second) => {
            let Kind::Tuple(first_kind, second_kind) = kind_of(open, tuple) else {
                unreachable!("only a tuple is split")
            };
            vec![held(first, *first_kind), held(second, *second_kind)]
        }
        Step::Link(name, _, _) => vec![held(name, Kind::Chain)],
        Step::Wrap(name, _) => vec![held(name, Kind::Result)],
        Step::Bind(name, _) => vec![held(name, Kind::Bundle)],
        Step::Wrap2(name, _) => vec![held(name, Kind::Wrapper)],
        _ => Vec::new(),
    };
    let taken = step.consumed_names();
    open.retain(|held| !taken.contains(&held.name));
    open.extend(created);
}

fn consume_again(name: &str, kind: &Kind, name_count: &mut usize) -> Step {
    *name_count += 1;
    match kind {
        Kind::File => Step::Close(name.to_owned()),
        Kind::Chain => Step::CloseChain(name.to_owned()),
        Kind::Result => Step::Release(name.to_owned()),
        Kind::Bundle => Step::CloseBundle(name.to_owned()),
        Kind::Wrapper => Step::CloseWrapper(name.to_owned()),
        Kind::Tuple(..) => Step::Split(
            name.to_owned(),
            format!("x{name_count}"),
            format!("y{name_count}"),
        ),
    }
}

/// Breaks `block` in the way that `broken` names, and returns false if that
/// isn't possible. `open` contains the names that are live at the start of
/// `block`.
fn break_one(
    draw: &mut Draw,
    block: &mut Block,
    mut open: Vec<Owned>,
    broken: Broken,
    name_count: &mut usize,
) -> bool {
    let mut before = Vec::with_capacity(block.steps.len());
    for step in &block.steps {
        before.push(open.clone());
        apply_step(step, &mut open);
    }
    if let Some(Branch { yes, no, .. }) = &mut block.branch
        && draw.below(2) == 0
    {
        let (first, second) = if draw.below(2) == 0 {
            (yes, no)
        } else {
            (no, yes)
        };
        if break_one(draw, first, open.clone(), broken, name_count)
            || break_one(draw, second, open, broken, name_count)
        {
            return true;
        }
    }
    let is_breakable = |step: &Step, open_before: &[Owned]| match broken {
        Broken::LeftOpen => step.is_consuming() && !step.consumed_names().is_empty(),
        Broken::ConsumedTwice => !step.consumed_names().is_empty(),
        Broken::ReadMoved => step.consumed_names().iter().any(|name| {
            open_before
                .iter()
                .any(|held| held.name == *name && held.kind == Kind::File)
        }),
    };
    let candidates: Vec<usize> = (0..block.steps.len())
        .filter(|&at| is_breakable(&block.steps[at], &before[at]))
        .collect();
    if candidates.is_empty() {
        return false;
    }
    let at = candidates[draw.below(candidates.len())];
    break_at(draw, block, at, &before[at], broken, name_count);
    true
}

fn break_at(
    draw: &mut Draw,
    block: &mut Block,
    at: usize,
    open_before: &[Owned],
    broken: Broken,
    name_count: &mut usize,
) {
    let taken = block.steps[at].consumed_names();
    let is_file = |name: &String| {
        open_before
            .iter()
            .any(|held| held.name == *name && held.kind == Kind::File)
    };
    match broken {
        Broken::LeftOpen => {
            block.steps.remove(at);
        }
        Broken::ConsumedTwice => {
            let name = &taken[draw.below(taken.len())];
            let kind = open_before
                .iter()
                .find(|held| held.name == *name)
                .map(|held| held.kind.clone())
                .expect("a consumed resource must have an open binding");
            block
                .steps
                .insert(at + 1, consume_again(name, &kind, name_count));
        }
        Broken::ReadMoved => {
            let file = taken
                .iter()
                .find(|name| is_file(name))
                .expect("a file taken");
            block.steps.insert(at + 1, Step::Read(file.clone()));
        }
    }
}

fn spell_step(step: &Step, at: usize) -> String {
    match step {
        Step::Read(file) => format!("seen{at} = {file}.write_some!([])"),
        Step::Peek(file) => format!("seen{at} = peek!({file})"),
        Step::Close(file) => format!("closed{at} = {file}.close!()"),
        Step::CloseVia(file) => format!("closed{at} = close_it!({file})"),
        Step::ClosePair(first, second) => format!("closed{at} = close_both!(({first}, {second}))"),
        Step::CloseList(files) => format!("closed{at} = close_all!([{}])", files.join(", ")),
        Step::Tuple(name, first, second) => format!("{name} = ({first}, {second})"),
        Step::Split(tuple, first, second) => format!("({first}, {second}) = {tuple}"),
        Step::Link(name, file, onto) => {
            format!(
                "{name} = Link({file}, {})",
                onto.as_deref().unwrap_or("End")
            )
        }
        Step::CloseChain(chain) => format!("closed{at} = close_chain!({chain})"),
        Step::Wrap(name, file) => format!("{name} = Ok({file})"),
        Step::Release(result) => format!("released{at} = release!({result})"),
        Step::Bind(name, file) => format!("{name} = Bound(Empty, {file})"),
        Step::Wrap2(name, bundle) => format!("{name} = Wrap({bundle})"),
        Step::CloseBundle(bundle) => format!("closed{at} = close_bundle!({bundle})"),
        Step::CloseWrapper(wrapper) => format!("closed{at} = close_wrapper!({wrapper})"),
    }
}

/// The last line is the result of the block. `next` numbers the names that the
/// lines bind.
fn spell_block(block: &Block, indent: usize, next: &mut usize) -> String {
    let pad = " ".repeat(indent);
    let mut written = String::new();
    for step in &block.steps {
        *next += 1;
        writeln!(written, "{pad}{}", spell_step(step, *next)).expect("writing to a string");
    }
    match &block.branch {
        None => writeln!(written, "{pad}0").expect("writing to a string"),
        Some(Branch { condition, yes, no }) => {
            let yes = spell_block(yes, indent + 2, next);
            let no = spell_block(no, indent + 2, next);
            writeln!(
                written,
                "{pad}if c{condition} then (\n{yes}{pad}) else (\n{no}{pad})"
            )
            .expect("writing to a string");
        }
    }
    written
}

const HELPERS: &str = "Chain : [Link(OutputFile, Chain), End]
Bundle : [Bound(Wrapper, OutputFile)]
Wrapper : [Wrap(Bundle), Empty]

close_bundle! : Bundle => Nat
close_bundle!(Bound(inner, file)) -> (
  closed = file.close!()
  count = close_wrapper!(inner)
  count + 1
)

close_wrapper! : Wrapper => Nat
close_wrapper!(Empty) -> 0
close_wrapper!(Wrap(bundle)) -> (
  count = close_bundle!(bundle)
  count
)

peek! : OutputFile => Nat
peek!(file) -> (
  seen = file.write_some!([])
  0
)

close_it! : OutputFile => Nat
close_it!(file) -> (
  closed = file.close!()
  0
)

close_both! : ((OutputFile, OutputFile)) => Nat
close_both!((first, second)) -> (
  a = first.close!()
  b = second.close!()
  0
)

close_all! : List(OutputFile) => Nat
close_all!([]) -> 0
close_all!([file, *rest]) -> (
  closed = file.close!()
  count = close_all!(rest)
  count + 1
)

close_chain! : Chain => Nat
close_chain!(End) -> 0
close_chain!(Link(file, rest)) -> (
  closed = file.close!()
  count = close_chain!(rest)
  count + 1
)

release! : Result(OutputFile, IoError) => Nat
release!(Ok(file)) -> (
  closed = file.close!()
  0
)
release!(Error(_)) -> 0
";

fn join_as_tuple(parts: &[String]) -> String {
    match parts {
        [one] => one.clone(),
        many => format!("({})", many.join(", ")),
    }
}

fn write_program(files: usize, conditions: [bool; 2], body: &Block) -> String {
    let names =
        |prefix: &str| -> Vec<String> { (0..files).map(|at| format!("{prefix}{at}")).collect() };
    let mut written = format!(
        "import faun.host {{OutputFile, IoError, OutputMode.*}}\n\n{HELPERS}\nrun! : ({}, Bool, Bool) => Nat\n",
        vec!["OutputFile"; files].join(", ")
    );
    let mut next = 0;
    let body = spell_block(body, 2, &mut next);
    let parameters = names("f0_").join(", ");
    write!(written, "run!({parameters}, c0, c1) -> (\n{body})\n\n").expect("writing");
    written.push_str(&write_start(files, conditions));
    written
}

fn write_start(files: usize, conditions: [bool; 2]) -> String {
    let names =
        |prefix: &str| -> Vec<String> { (0..files).map(|at| format!("{prefix}{at}")).collect() };
    let mut written = String::new();
    // A tuple of results is one parameter: `((A, B)) -> U8`.
    let results = vec!["Result(OutputFile, IoError)".to_owned(); files];
    let results = if files == 1 {
        results[0].clone()
    } else {
        format!("({})", join_as_tuple(&results))
    };
    writeln!(written, "start! : {results} => U8").expect("writing");
    let [first, second] = conditions.map(|value| if value { "True" } else { "False" });
    let oks: Vec<String> = names("f")
        .iter()
        .map(|name| format!("Ok({name})"))
        .collect();
    write!(
        written,
        "start!({}) -> (\n  n = run!({}, {first}, {second})\n  U8.wrap(n)\n)\n",
        join_as_tuple(&oks),
        names("f").join(", ")
    )
    .expect("writing");
    writeln!(written, "start!({}) -> (", join_as_tuple(&names("r"))).expect("writing");
    for at in 0..files {
        writeln!(written, "  released{at} = release!(r{at})").expect("writing");
    }
    written.push_str("  1\n)\n\n");
    written.push_str(&write_main(files));
    written
}

fn write_main(files: usize) -> String {
    let mut written = "main!(host) -> (\n".to_owned();
    for at in 0..files {
        writeln!(
            written,
            "  o{at} = host.files.open_output!(\"f{at}.tmp\", Overwrite)"
        )
        .expect("writing");
    }
    let opened: Vec<String> = (0..files).map(|at| format!("o{at}")).collect();
    let opened = join_as_tuple(&opened);
    write!(
        written,
        "  status = start!({opened})\n  host.exit!(status)\n)\n"
    )
    .expect("writing");
    written
}

fn judge(at: usize, source: &str, broken: Option<Broken>) -> Option<String> {
    let package = Package::new(&format!("resources-{at}"), source);
    let lowered = std::panic::catch_unwind(|| {
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
    });
    match (lowered, broken) {
        (Err(_), _) => Some(format!("{source}broke the compiler")),
        (Ok(Err(_)), Some(_)) => None,
        (Ok(Err(error)), None) => Some(format!(
            "{source}refused as `{}`, where it is whole",
            error.message
        )),
        (Ok(Ok(_)), Some(broken)) => {
            Some(format!("{source}accepted, where it is broken: {broken:?}"))
        }
        (Ok(Ok(program)), None) => {
            let Tracked { status, usage } = run_tracking_files(program);
            (status != 0 || usage.left_open != 0 || usage.misused != 0).then(|| {
                format!(
                    "{source}ran to {status}, leaving {} open and misusing {}",
                    usage.left_open, usage.misused
                )
            })
        }
    }
}

#[test]
fn every_path_consumes_file_once() {
    let cases = std::env::var("FAUN_RESOURCE_CASES")
        .ok()
        .and_then(|cases| cases.parse().ok())
        .unwrap_or(CASES);
    let mut draw = Draw(0x2545_f491_4f6c_dd1d);
    let mut wrong = Vec::new();
    let (mut whole_seen, mut broken_seen) = (0, 0);
    for at in 0..cases {
        let Drawn { broken, source } = draw_program(&mut draw);
        if broken.is_some() {
            broken_seen += 1;
        } else {
            whole_seen += 1;
        }
        wrong.extend(judge(at, &source, broken));
    }
    assert!(whole_seen > 0 && broken_seen > 0, "both kinds are drawn");
    assert!(
        wrong.is_empty(),
        "{} of {cases} programs disagree with how they were made:\n\n{}",
        wrong.len(),
        wrong.iter().take(4).cloned().collect::<Vec<_>>().join("\n")
    );
}

struct Drawn {
    broken: Option<Broken>,
    source: String,
}

fn draw_program(draw: &mut Draw) -> Drawn {
    let files = 1 + draw.below(3);
    let open: Vec<Owned> = (0..files)
        .map(|file| Owned {
            name: format!("f0_{file}"),
            kind: Kind::File,
        })
        .collect();
    let mut name_count = 0;
    let mut body = BodyBuilder {
        draw,
        name_count: &mut name_count,
    }
    .draw_block(open.clone(), 2);
    let broken = match draw.below(4) {
        0 => Some(Broken::LeftOpen),
        1 => Some(Broken::ConsumedTwice),
        2 => Some(Broken::ReadMoved),
        _ => None,
    }
    .filter(|&broken| break_one(draw, &mut body, open, broken, &mut name_count));
    let conditions = [draw.below(2) == 0, draw.below(2) == 0];
    Drawn {
        broken,
        source: write_program(files, conditions, &body),
    }
}
