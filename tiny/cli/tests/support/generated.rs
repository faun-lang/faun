//! Programs that are too long or too repetitive to keep in a file.
use crate::{Check, Folder, execute};
use libtest_mimic::Trial;
use std::fmt::Write as _;

pub(crate) fn trials() -> Vec<Trial> {
    vec![
        Trial::test("generated/deep_expressions", deep_expressions),
        Trial::test("generated/deep_calls", deep_calls),
        Trial::test("generated/method_results", method_results),
        Trial::test("generated/inferred_effects", inferred_effects),
        Trial::test("generated/repeated_requirements", repeated_requirements),
        Trial::test("generated/alias_limits", alias_limits),
        Trial::test("generated/long_input", long_input),
    ]
}

/// The exit status of a program with one argument.
fn status(text: &str) -> Check<Option<i32>> {
    let folder = Folder::new();
    let image = folder.build(text)?;
    Ok(execute(&image, &["x".to_owned()], b"")?.status.code())
}

fn rejects(text: &str) -> Check {
    let folder = Folder::new();
    std::fs::write(folder.0.join("main.fn"), text)?;
    match folder.compile("main.fn")? {
        Ok(_) => Err("this should be rejected".into()),
        Err(_) => Ok(()),
    }
}

fn deep_expressions() -> Check {
    let sum = |n| format!("main!(h) -> h.exit!(U8.wrap({}0))", "1+".repeat(n));
    assert_eq!(status(&sum(200))?, Some(200));
    rejects(&sum(1100))?;
    let (open, close) = ("(".repeat(200), ")".repeat(200));
    let nested = format!("f(x) -> {open}x{close}\nmain!(h) -> h.exit!(U8.wrap(f(1)))");
    assert_eq!(status(&nested)?, Some(1));
    Ok(())
}

/// The error in the last function must still prevent an executable.
fn deep_calls() -> Check {
    const DEPTH: usize = 1024;
    let mut text = String::new();
    for i in 0..DEPTH {
        writeln!(text, "f{i} : Nat -> Nat\nf{i}(x) -> f{}(x + 1)", i + 1)?;
    }
    writeln!(text, "main!(h) -> h.exit!(U8.wrap(f0(h.args!().size())))")?;
    writeln!(text, "f{DEPTH} : Nat -> Nat")?;
    assert_eq!(status(&format!("{text}f{DEPTH}(x) -> x + 7"))?, Some(9));
    rejects(&format!("{text}f{DEPTH}(x) -> True"))
}

/// Dropping the signature preserves both the error payload and the empty result.
fn inferred_effects() -> Check {
    let own = include_str!("../../../tests/programs/data/sets_with_parameters.fn");
    let end = include_str!("../../../tests/programs/functions/functions_that_never_return.fn");
    for (source, signature) in [(own, "own! :"), (end, "end! :")] {
        let run = |text: &str| -> Check<Vec<u8>> {
            let folder = Folder::new();
            let image = folder.build(text)?;
            let output = execute(&image, &[], b"")?;
            assert!(output.status.success());
            Ok(output.stdout)
        };
        let omitted = source
            .lines()
            .filter(|line| !line.starts_with(signature))
            .collect::<Vec<_>>()
            .join("\n");
        assert_eq!(run(source)?, run(&omitted)?);
    }
    Ok(())
}

fn method_results() -> Check {
    let source = include_str!("../../../tests/programs/inference/method_results.fn");
    // The receiver alone suffices to instantiate each method twice.
    let inferred = source.replace("-> (List(Nat), List(Bool))", "-> _");
    for signature in ["lists : Source -> _", "mapped : List(Nat) -> _"] {
        rejects(&inferred.replace(signature, ""))?;
    }
    let folder = Folder::new();
    let image = folder.build(&inferred)?;
    let output = execute(&image, &[], b"")?;
    assert!(output.status.success());
    assert_eq!(output.stdout, b"[2] [True] ([1], [True])\n");
    rejects(&inferred.replace("List(a)", "List(Nat)"))?;
    rejects(&inferred.replace("List(a)", "List(Bool)"))
}

fn repeated_requirements() -> Check {
    let mut text = String::from("f0(x) -> (_ = x.size() x)\n");
    for i in 0..30 {
        writeln!(text, "f{}(x) -> f{i}(f{i}(x))", i + 1)?;
    }
    writeln!(text, "main!(h) -> h.exit!(0)")?;
    assert_eq!(status(&text)?, Some(0));
    Ok(())
}

fn alias_limits() -> Check {
    let main = "main!(h) -> h.exit!(0)";
    let mut types = String::from("A0 = Nat\n");
    let mut bounds = String::from("C0(a) = where a.zero : a\n");
    for i in 0..13 {
        writeln!(types, "A{} = (A{i}, A{i})", i + 1)?;
        writeln!(
            bounds,
            "C{}(a) = where C{i}(a) & C{i}(b) & a.m{i} : b",
            i + 1
        )?;
        if i == 11 {
            assert_eq!(status(&format!("{types}{bounds}{main}"))?, Some(0));
        }
    }
    rejects(&format!("{types}{main}"))?;
    rejects(&format!("{bounds}{main}"))?;
    let shared = bounds.replace("(b)", "(a)");
    assert_eq!(status(&format!("{shared}{main}"))?, Some(0));
    Ok(())
}

/// Lines and input longer than the 8 KiB buffer.
fn long_input() -> Check {
    let echo = Folder::new();
    let echo = (
        echo.build(
            "main!(host) -> (
  done = host.stdin.map_lines!(host.stdout, |line| line)
  host.exit!(if done.is_ok() then 0 else 1)
)",
        )?,
        echo,
    );
    let size = Folder::new();
    let size = (
        size.build("main!(h) -> h.run_stdin!(|{stdin, *}| \"${stdin.size()}\")")?,
        size,
    );
    let long = [&[b'a'; 8191][..], b"\r\n", &vec![b'x'; 17000]].concat();
    for input in [long, b"a\n".repeat(20000)] {
        let mut lines = String::from_utf8(input.clone())?.replace("\r\n", "\n");
        if !lines.ends_with('\n') {
            lines.push('\n');
        }
        if execute(&echo.0, &[], &input)?.stdout != lines.as_bytes() {
            return Err("the lines changed".into());
        }
        let count = format!("{}\n", input.len());
        assert_eq!(execute(&size.0, &[], &input)?.stdout, count.as_bytes());
    }
    Ok(())
}
