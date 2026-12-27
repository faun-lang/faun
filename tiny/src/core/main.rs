mod check;
#[path = "../header.rs"]
mod elf;
mod facts;
mod front;
mod index;
mod lower;
mod modules;
mod native;
mod parallel;
mod peano;
mod recognize;
mod standard;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bin {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    UDiv,
    URem,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    FCompare(u8),
    FAdd,
    FSub,
    FMul,
    FDiv,
    Sqrt,
    Float,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Ult,
    Ugt,
    Ule,
    Uge,
}

#[derive(Debug)]
pub(crate) enum Expr {
    Num(i64),
    Bool(bool),
    Binary(Bin, usize, usize),
    If(usize, usize, usize),
    Argc,
    Param(usize),
    Resolved(usize, Vec<usize>),
    Range(usize),
    Items(usize, Option<usize>),
    Literal(Vec<i64>),
    Map(usize, usize),
    Filter(usize, usize),
    Sum(usize),
    Levels(usize, u32, i64, i64),
    Element,
    Empty,
    Node(Vec<usize>, u8),
    Uniform(usize, u8, u8), // child expression, child mask, field count
    Case {
        empty: usize,
        node: usize,
        mask: u8,
        fields: u8,
    },
    Field(usize),
}
#[derive(Debug, Default)]
pub(crate) struct Fun {
    owned: u64,
    arity: usize,
    body: usize,
}
#[derive(Debug, Default)]
pub(crate) struct Module {
    funs: Vec<Fun>,
    exprs: Vec<Expr>,
}

// Entry block 0. Parameters occupy first arity values. Other blocks
// take one parameter from Jump, or consecutive parameters from Pair or Triple.
// Each instruction defines one value.
#[derive(Debug, Default)]
pub(crate) struct Ssa {
    arity: usize,
    values: usize,
    blocks: Vec<Block>,
    operands: Vec<usize>,
    literals: Vec<i64>,
    copies: bool,
    loops: u32,
    code: Vec<(usize, Inst)>,
    edits: Vec<(usize, Inst)>,
}
#[derive(Debug)]
pub(crate) struct Block {
    param: Option<usize>,
    code: std::ops::Range<u32>,
    end: End,
}
impl Block {
    fn range(&self) -> std::ops::Range<usize> {
        wide(self.code.start)..wide(self.code.end)
    }
}
#[derive(Debug, Copy, Clone)]
pub(crate) struct Args(u32);

#[derive(Debug, Clone, Copy)]
pub(crate) enum Inst {
    Alloc(Args, u8),
    Field(usize, u32),
    Retain(usize),
    Release(usize),
    Recycle(usize),
    Literal(u32, u32),
    Length(usize),
    Read(u32, u32),
    Store(u32, u32, u32),
    Num(i64),
    Argc,
    Binary(Bin, u32, u32),
    Call(usize, Args),
    Second, // second result of the preceding call
}
const _: () = assert!(size_of::<Inst>() == 16);

fn wide(index: u32) -> usize {
    usize::try_from(index).unwrap()
}

#[derive(Debug)]
pub(crate) enum End {
    Return(usize),
    ReturnPair(usize, usize),
    Branch(usize, usize, usize),
    Jump(usize, usize), // target, value
    Triple(usize, usize, usize, usize),
    Pair(usize, usize, usize), // target, two values
}

use std::{
    env, fs,
    io::Write,
    os::unix::fs::OpenOptionsExt,
    time::{Duration, Instant},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let mode = args
        .next()
        .ok_or("expected demand, ssa, front-ssa, front-stream, syntax, library or parse")?;
    if mode == "library" {
        return Ok(standard::report(args.next().as_deref())?);
    }
    let jobs = env::var("TINY_JOBS").map_or(Ok(1), |v| v.parse::<usize>())?;
    if !(1..=64).contains(&jobs) {
        return Err("TINY_JOBS must be 1..64".into());
    }
    let paths: Vec<_> = args.collect();
    if mode == "syntax" {
        for path in paths {
            let text = fs::read_to_string(&path)?;
            let (module, tokens) = modules::syntax(path.as_ref(), &text)?;
            println!("{path} {} {}", tokens.len(), module.items.len());
        }
        return Ok(());
    }
    if mode == "parse" {
        return parse_bench(&paths, jobs);
    }
    let [inputs @ .., flag, path] = paths.as_slice() else {
        return Err("expected SOURCES -o OUTPUT".into());
    };
    if inputs.is_empty() || flag != "-o" {
        return Err("expected a mode and SOURCES -o OUTPUT".into());
    }
    build(inputs, path, jobs, &mode)
}

fn parse_bench(paths: &[String], jobs: usize) -> Result<(), Box<dyn std::error::Error>> {
    let files = read(paths)?;
    for i in 0..=20 {
        let start = Instant::now();
        let counts = parallel::map(&files, jobs, |text| {
            faun_syntax::parse(text)
                .map(|m| m.items.len())
                .map_err(|_| "invalid syntax")
        });
        let count = counts.into_iter().sum::<Result<usize, _>>()?;
        let elapsed = start.elapsed();
        if i > 0 {
            println!("{jobs},{i},{},{}", elapsed.as_nanos(), count);
        }
    }
    Ok(())
}

fn build(
    inputs: &[String],
    path: &str,
    jobs: usize,
    mode: &str,
) -> Result<(), Box<dyn std::error::Error>> {
    let start = Instant::now();
    let root = &inputs[0];
    let text = match (mode, inputs) {
        ("ssa" | "demand", [_, _, ..]) => read(inputs)?.join("\n"),
        ("ssa" | "demand" | "front-ssa" | "front-stream", [_]) => fs::read_to_string(root)?,
        _ => {
            return Err("expected ssa, demand, front-ssa or front-stream and one root".into());
        }
    };
    let read = start.elapsed();
    let (image, count, [parsed, checked, lowered]) = compile(root, &text, jobs, mode, start)?;
    let compiled = start.elapsed();
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o755)
        .open(path)?
        .write_all(&image)?;
    let written = start.elapsed();
    if env::var_os("TINY_TIME").is_some() {
        eprintln!(
            "{} {} {} {} {} {} {}",
            read.as_nanos(),
            parsed.as_nanos(),
            checked.as_nanos(),
            lowered.as_nanos(),
            compiled.as_nanos(),
            written.as_nanos(),
            count
        );
    }
    Ok(())
}

type Output = (Vec<u8>, usize, [Duration; 3]);

fn compile(
    root: &str,
    text: &str,
    jobs: usize,
    mode: &str,
    start: Instant,
) -> Result<Output, String> {
    let mut package = modules::load(root, text, mode == "ssa")?;
    let files = package.index()?;
    emit(&files, jobs, mode, start)
}

// Check any syntax the final schedule did not reach, including after a type error.
fn checked(
    files: &[index::Index<'_>],
    result: Result<(Module, Vec<u32>), String>,
) -> Result<Module, String> {
    for file in files {
        let Some((path, count)) = file.unchecked else {
            continue;
        };
        let full = || {
            faun_syntax::parse_batches(file.source, &file.tokens, |_| {})
                .map_err(|errors| modules::diagnostic(path, &errors))
        };
        let Ok((_, heads)) = &result else {
            full()?;
            continue;
        };
        let heads = &heads[file.base..file.base + count];
        if !heads.contains(&0) {
            if count == file.defs.len() {
                faun_syntax::validate_tokens(&file.tokens, file.source)
                    .map_err(|error| modules::diagnostic(path, &[error]))?;
            }
            continue;
        }
        // Only unvisited bodies need a syntax check. Signatures and all
        // definitions after the simple ones have already been checked.
        let end = file.tokens.len() - 1;
        let missing = file
            .defs
            .iter()
            .zip(heads)
            .filter(|(_, head)| **head == 0)
            .map(|(d, _)| d.start()..d.end());
        let mut start = 0;
        let checked = missing.chain([end..end]).filter_map(|body| {
            let skip = start..body.start;
            start = body.end;
            (!skip.is_empty()).then_some(skip)
        });
        if !faun_syntax::try_batches(file.source, &file.tokens, checked, |_| {}) {
            full()?;
        }
    }
    result.map(|(module, _)| module)
}

fn emit(
    files: &[index::Index<'_>],
    jobs: usize,
    mode: &str,
    start: Instant,
) -> Result<Output, String> {
    let parsed = start.elapsed();
    if mode == "front-ssa" {
        let module = checked(files, front::check::<false>(files, None))?;
        let checked = start.elapsed();
        let workers = if module.funs.len() < 256 { 1 } else { jobs };
        let functions = parallel::map(&module.funs, workers, |f| lower::lower(&module, f));
        let lowered = start.elapsed();
        return Ok((
            native::emit(&functions, 0),
            functions.len(),
            [parsed, checked, lowered],
        ));
    }
    let mut code = native::Code::new(0);
    let result = if mode == "front-stream" {
        front::check::<false>(files, Some(&mut |id, f| code.push(id, f)))
    } else {
        let direct = front::check::<true>(files, Some(&mut |id, f| code.push(id, f)));
        if direct.is_err() && mode == "demand" && env::var_os("TINY_NO_RECOGNITION").is_none() {
            code = native::Code::new(0);
            front::check::<false>(files, Some(&mut |id, f| code.push(id, f)))
        } else {
            direct
        }
    };
    checked(files, result)?;
    let done = start.elapsed();
    let count = code.count();
    Ok((code.finish(), count, [parsed, done, done]))
}

fn read(paths: &[String]) -> std::io::Result<Vec<String>> {
    paths.iter().map(fs::read_to_string).collect()
}

#[cfg(test)]
mod tests {
    use super::{Inst, front, modules};

    #[test]
    fn keep_length_facts_after_releasing_the_callee() {
        for (name, expected) in [("fixed", (0, 1)), ("varying", (1, 1)), ("empty", (0, 0))] {
            let path = format!("{}/stream/{name}.fn", env!("CARGO_MANIFEST_DIR"));
            let text = std::fs::read_to_string(&path).unwrap();
            let loads = loads::<false>(&path, &text);
            assert_eq!(loads, expected, "{name}");
        }
    }

    #[test]
    fn reuse_map_lengths_until_a_filter_can_shorten_the_list() {
        for (tail, expected) in [("", 0), (".keep_if(|x| x < 5)", 1)] {
            let text =
                format!("main!(h) -> h.exit!(U8.wrap(List.range(10).map(|x| x + 1){tail}.size()))");
            assert_eq!(loads::<true>("main.fn", &text).0, expected);
        }
    }

    fn loads<const DIRECT: bool>(path: &str, text: &str) -> (usize, usize) {
        let mut package = modules::load(path, text, DIRECT).unwrap();
        let files = package.index().unwrap();
        let mut loads = (0, 0);
        let (module, _) = front::check::<DIRECT>(
            &files,
            Some(&mut |_, fun| {
                for block in &fun.blocks {
                    for (_, inst) in &fun.code[block.range()] {
                        match inst {
                            Inst::Length(_) => loads.0 += 1,
                            Inst::Read(..) => loads.1 += 1,
                            _ => {}
                        }
                    }
                }
            }),
        )
        .unwrap();
        assert!(module.exprs.is_empty() && module.funs.is_empty());
        loads
    }
}
