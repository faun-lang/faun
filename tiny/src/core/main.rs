mod check;
#[path = "../header.rs"]
mod elf;
mod front;
mod lower;
mod native;
mod parallel;
mod parse;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bin {
    Add,
    Sub,
    Mul,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug)]
pub(crate) enum Expr<'a> {
    Num(i64),
    Bool(bool),
    Name(&'a str),
    Call(&'a str, Vec<usize>),
    Binary(Bin, usize, usize),
    If(usize, usize, usize),
    Argc(&'a str),
    Exit(&'a str, usize, bool), // host, value, U8.wrap present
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
pub(crate) struct Fun<'a> {
    name: &'a str,
    owned: u64,
    params: Vec<&'a str>,
    body: usize,
}
#[derive(Debug, Default)]
pub(crate) struct Module<'a> {
    funs: Vec<Fun<'a>>,
    exprs: Vec<Expr<'a>>,
}

// Entry block 0. Parameters occupy first arity values. Other blocks
// take one parameter from Jump, or two consecutive parameters from Pair.
// Each instruction defines one value.
#[derive(Debug)]
pub(crate) struct Ssa {
    arity: usize,
    values: usize,
    blocks: Vec<Block>,
}
#[derive(Debug)]
pub(crate) struct Block {
    param: Option<usize>,
    code: Vec<(usize, Inst)>,
    end: End,
}
#[derive(Debug)]
pub(crate) enum Inst {
    Alloc(Vec<usize>, u8),
    Field(usize, usize),
    Retain(usize),
    Release(usize),
    Recycle(usize),
    Literal(Vec<i64>),
    Length(usize),
    Read(usize, usize),
    Num(i64),
    Argc,
    Binary(Bin, usize, usize),
    Call(usize, Vec<usize>),
}
#[derive(Debug)]
pub(crate) enum End {
    Return(usize),
    Branch(usize, usize, usize),
    Jump(usize, usize),        // target, value
    Pair(usize, usize, usize), // header, index, accumulator
}

use std::{env, fs, io::Write, os::unix::fs::OpenOptionsExt, time::Instant};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let mode = args
        .next()
        .ok_or("expected [front-](barb|ssa), front-stream[-barb] or parse")?;
    let jobs = env::var("TINY_JOBS").map_or(Ok(1), |v| v.parse::<usize>())?;
    if !(1..=64).contains(&jobs) {
        return Err("TINY_JOBS must be 1..64".into());
    }
    let paths: Vec<_> = args.collect();
    if mode == "parse" {
        let files = read(&paths)?;
        for i in 0..=20 {
            let start = Instant::now();
            let modules = parse_all(&files, jobs)?;
            let elapsed = start.elapsed();
            if i > 0 {
                println!(
                    "{jobs},{i},{},{}",
                    elapsed.as_nanos(),
                    modules.iter().map(|m| m.funs.len()).sum::<usize>()
                );
            }
        }
        return Ok(());
    }
    let [inputs @ .., flag, path] = paths.as_slice() else {
        return Err("expected SOURCES -o OUTPUT".into());
    };
    if inputs.is_empty() || flag != "-o" {
        return Err("expected a mode and SOURCES -o OUTPUT".into());
    }
    build(inputs, path, jobs, &mode)
}

fn build(
    inputs: &[String],
    path: &str,
    jobs: usize,
    mode: &str,
) -> Result<(), Box<dyn std::error::Error>> {
    let barb = match mode {
        "barb" | "front-barb" | "front-stream-barb" => true,
        "ssa" | "front-ssa" | "front-stream" => false,
        _ => return Err("expected [front-](barb|ssa) or front-stream[-barb]".into()),
    };
    let start = Instant::now();
    let files;
    let package;
    let (modules, reachable, read, parsed) = if mode.starts_with("front-") {
        let [root] = inputs else {
            return Err("expected one root source".into());
        };
        let text = fs::read_to_string(root)?;
        let read = start.elapsed();
        package = front::load(root, text)?;
        let parsed = start.elapsed();
        if mode.starts_with("front-stream") {
            return stream(&package, barb, path, start, [read, parsed]);
        }
        let module = front::check(&package, None)?;
        let reachable = (0..module.funs.len()).map(|i| (0, i)).collect();
        (vec![module], reachable, read, parsed)
    } else {
        files = read(inputs)?;
        let read = start.elapsed();
        let mut modules = parse_all(&files, jobs)?;
        let parsed = start.elapsed();
        let reachable = check::check(&mut modules)?;
        (modules, reachable, read, parsed)
    };
    let checked = start.elapsed();
    let functions = parallel::map(
        &reachable,
        if reachable.len() < 256 { 1 } else { jobs },
        |&(m, i)| lower::lower(&modules[m], &modules[m].funs[i], barb),
    );
    emit(&functions, path, start, [read, parsed, checked])
}

fn stream(
    files: &[front::File],
    barb: bool,
    path: &str,
    start: Instant,
    [read, parsed]: [std::time::Duration; 2],
) -> Result<(), Box<dyn std::error::Error>> {
    let mut code = native::Code::new(0);
    front::check(
        files,
        Some(&mut |id, module, fun| {
            code.push(id, &lower::lower(module, fun, barb));
        }),
    )?;
    let done = start.elapsed();
    let count = code.count();
    write_image(
        &code.finish(),
        count,
        path,
        start,
        [read, parsed, done, done],
    )
}

fn emit(
    functions: &[Ssa],
    path: &str,
    start: Instant,
    [read, parsed, checked]: [std::time::Duration; 3],
) -> Result<(), Box<dyn std::error::Error>> {
    let lowered = start.elapsed();
    let image = native::emit(functions, 0);
    write_image(
        &image,
        functions.len(),
        path,
        start,
        [read, parsed, checked, lowered],
    )
}

fn write_image(
    image: &[u8],
    count: usize,
    path: &str,
    start: Instant,
    [read, parsed, checked, lowered]: [std::time::Duration; 4],
) -> Result<(), Box<dyn std::error::Error>> {
    let compiled = start.elapsed();
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o755)
        .open(path)?
        .write_all(image)?;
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

fn read(paths: &[String]) -> std::io::Result<Vec<String>> {
    paths.iter().map(fs::read_to_string).collect()
}

fn parse_all(files: &[String], jobs: usize) -> Result<Vec<Module<'_>>, String> {
    if let [source] = files
        && jobs > 1
        && source.len() >= 128 * 1024
    {
        // A line can split a definition. Only keep the split if every part
        // parses as whole definitions. This grammar has no multiline strings.
        let size = source.len().div_ceil(jobs).max(32 * 1024);
        let mut rest = source.as_str();
        let mut parts = Vec::new();
        while rest.len() > size {
            let at = rest.ceil_char_boundary(size);
            let Some(end) = rest[at..].find('\n') else {
                break;
            };
            let (head, tail) = rest.split_at(at + end + 1);
            parts.push(head);
            rest = tail;
        }
        parts.push(rest);
        let parsed: Result<Vec<_>, _> = parallel::map(&parts, jobs, |&s| parse::parse(s))
            .into_iter()
            .collect();
        if parsed.is_ok() {
            return parsed;
        }
    }
    parallel::map(files, jobs, |s| parse::parse(s))
        .into_iter()
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{Inst, front, lower, parse_all};

    #[test]
    fn keep_length_facts_after_releasing_the_callee() {
        for (name, expected) in [("fixed", (0, 1)), ("varying", (1, 1)), ("empty", (0, 0))] {
            let path = format!("{}/stream/{name}.fn", env!("CARGO_MANIFEST_DIR"));
            let files = front::load(&path, std::fs::read_to_string(&path).unwrap()).unwrap();
            let mut loads = (0, 0);
            let module = front::check(
                &files,
                Some(&mut |_, module, fun| {
                    for block in lower::lower(module, fun, false).blocks {
                        for (_, inst) in block.code {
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
            assert_eq!(loads, expected, "{name}");
        }
    }

    #[test]
    fn retry_when_a_chunk_ends_inside_a_definition() {
        let files = [format!(
            "#{}\nf(x) -> (\n x + 1)\n#{}",
            "λ".repeat(32768),
            "a".repeat(65527)
        )];
        let result = parse_all(&files, 2).unwrap();
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].funs[0].name, "f");
    }
}
