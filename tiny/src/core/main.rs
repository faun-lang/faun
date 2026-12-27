mod check;
#[path = "../header.rs"]
mod elf;
mod facts;
mod front;
mod index;
mod lower;
mod modules;
mod native;
#[cfg(test)]
mod oracle;
mod parallel;
mod peano;
mod recognize;
mod standard;
#[cfg(test)]
mod verify;

use check::Ty;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bin {
    Add,
    Sub,
    NatSub,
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

// Registers and memory use one word per value. Floating-point lists
// have the same stride but supply values to the floating-point registers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum Repr {
    Word,
    Double,
    Pointer,
    Doubles,
    Pending,
}

// Entry block 0. Parameters occupy first arity values. Other blocks
// take one parameter from Jump, or consecutive parameters from Pair or Triple.
// Each instruction defines one value.
#[derive(Debug, Default, Clone)]
pub(crate) struct Ssa {
    arity: usize,
    repr: Vec<Repr>,
    open: Vec<(u32, Ty)>, // deferred type constraints for this function
    blocks: Vec<Block>,
    operands: Vec<usize>,
    literals: Vec<i64>,
    constant: bool,
    copies: bool,
    loops: u32,
    code: Vec<(usize, Inst)>,
    edits: Vec<(usize, Inst)>,
}
#[derive(Debug, Clone)]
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
    Global(u16),
    Binary(Bin, u32, u32),
    Call(usize, Args),
    Second, // second result of the preceding call
}
const _: () = assert!(size_of::<Inst>() == 16);

fn wide(index: u32) -> usize {
    usize::try_from(index).unwrap()
}

#[derive(Debug, Clone)]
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
        .ok_or("expected demand, syntax, library or parse")?;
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
    if mode != "demand" || inputs.is_empty() || flag != "-o" {
        return Err("expected demand SOURCES -o OUTPUT".into());
    }
    build(inputs, path)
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

fn build(inputs: &[String], path: &str) -> Result<(), Box<dyn std::error::Error>> {
    let start = Instant::now();
    let root = &inputs[0];
    let text = if inputs.len() == 1 {
        fs::read_to_string(root)?
    } else {
        read(inputs)?.join("\n")
    };
    let read = start.elapsed();
    let (image, count, [parsed, checked, lowered]) = compile(root, &text, start)?;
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

fn compile(root: &str, text: &str, start: Instant) -> Result<Output, String> {
    let package = modules::load(root, text)?;
    let files = package.index()?;
    emit(&files, start)
}

// Check any syntax the checker did not reach, including after a type error.
fn checked(files: &[index::Index<'_>], result: Result<Vec<u32>, String>) -> Result<(), String> {
    for file in files {
        let Some((path, count)) = file.unchecked else {
            continue;
        };
        let full = || {
            faun_syntax::parse_batches(file.source, &file.tokens, |_| {})
                .map_err(|errors| modules::diagnostic(path, &errors))
        };
        let Ok(heads) = &result else {
            full()?;
            continue;
        };
        let heads = &heads[file.base..file.base + count];
        if !heads.contains(&0) {
            if count == file.lambda_start {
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
    result.map(|_| ())
}

fn emit(files: &[index::Index<'_>], start: Instant) -> Result<Output, String> {
    let parsed = start.elapsed();
    let mut code = native::Code::new();
    checked(files, front::check(files, &mut |id, f| code.push(id, f)))?;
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
            let loads = loads(&path, &text);
            assert_eq!(loads, expected, "{name}");
        }
    }

    #[test]
    fn reuse_map_lengths_until_a_filter_can_shorten_the_list() {
        assert_eq!(
            loads("main.fn", include_str!("../../fusion/chain.fn")),
            (0, 0)
        );
        for (tail, expected) in [("", 0), (".keep_if(|x| x < 5)", 1)] {
            let text =
                format!("main!(h) -> h.exit!(U8.wrap(List.range(10).map(|x| x + 1){tail}.size()))");
            assert_eq!(loads("main.fn", &text).0, expected);
        }
    }

    #[test]
    fn fusion_preserves_a_call_between_the_builder_and_reader() {
        let text = r"Chain : [End, Link(Nat, Chain)]
chain(n, rest) -> if n == 0 then rest else chain(n - 1, Link(n, rest))
total(End, acc) -> acc
total(Link(x, rest), acc) -> total(rest, acc + x)
wait(x) -> wait(x)
main!(h) -> (z = 0 h.exit!(U8.wrap(total(chain(2, End), (_ = wait(z) z)))))";
        let package = modules::load("main.fn", text).unwrap();
        let files = package.index().unwrap();
        front::check(&files, &mut |id, fun| {
            if id == 0 {
                let calls = fun.code.iter().filter(|(_, i)| matches!(i, Inst::Call(..)));
                assert_eq!(calls.count(), 3);
            }
        })
        .unwrap();
    }

    fn loads(path: &str, text: &str) -> (usize, usize) {
        let package = modules::load(path, text).unwrap();
        let files = package.index().unwrap();
        let mut loads = (0, 0);
        front::check(&files, &mut |_, fun| {
            for block in &fun.blocks {
                for (_, inst) in &fun.code[block.range()] {
                    match inst {
                        Inst::Length(_) => loads.0 += 1,
                        Inst::Read(..) => loads.1 += 1,
                        _ => {}
                    }
                }
            }
        })
        .unwrap();
        loads
    }
}
