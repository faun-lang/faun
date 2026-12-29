//! Compile Faun programs, one function at a time.
//!
//! The compiler reads a program and its imports, checks what `main!` can
//! reach and gives each finished function to a [`Target`]. The target writes
//! an executable for one kind of machine.
//!
//! A target can live in a crate of its own. To get a compiler for it, list it
//! in a call to [`cli::main`] with any others that the command should have.
//!
//! ```no_run
//! use faun_tiny::{Emitter, FunId, Ssa, Target, cli};
//!
//! struct Mine;
//!
//! impl Target for Mine {
//!     fn name(&self) -> &'static str {
//!         "riscv64-linux"
//!     }
//!     fn begin(&self, source: usize) -> Box<dyn Emitter> {
//!         Box::new(Code(Vec::with_capacity(source)))
//!     }
//! }
//!
//! struct Code(Vec<u8>);
//!
//! impl Emitter for Code {
//!     fn function(&mut self, id: FunId, function: &Ssa) {
//!         todo!("write the instructions of {id:?}: {function:?}")
//!     }
//!     fn finish(&mut self) -> &[u8] {
//!         &self.0
//!     }
//! }
//!
//! fn main() -> std::process::ExitCode {
//!     cli::main(&[&Mine])
//! }
//! ```
mod builder;
#[cfg(test)]
#[path = "../build/catalogue.rs"]
#[expect(dead_code, reason = "the tests read the library themselves")]
mod catalogue;
mod check;
mod clauses;
pub mod cli;
mod front;
mod hash;
mod index;
mod modules;
#[cfg(test)]
mod oracle;
mod share;
pub mod ssa;
mod standard;
mod target;
#[cfg(test)]
mod verify;

pub use faun_diagnostics::Diagnostic;
use ssa::wide;
pub use ssa::{FunId, Ssa};
pub use target::{Emitter, Target};

/// Compiles the program in `text`. Imports are read from the directory of `path`.
///
/// # Errors
/// If a file can't be read, or the program is invalid or unsupported.
pub fn compile(
    target: &dyn Target,
    path: &str,
    text: &str,
) -> Result<Box<dyn Emitter>, Diagnostic> {
    modules::load(path, text)?.compile(target)
}

#[cfg(test)]
mod tests {
    use super::{ssa::Inst, verify::build};

    #[test]
    fn keep_length_facts_after_releasing_the_callee() {
        for (name, expected) in [("fixed", (0, 1)), ("varying", (1, 1)), ("empty", (0, 1))] {
            let path = format!(
                "{}/tests/programs/literals/{name}.fn",
                env!("CARGO_MANIFEST_DIR")
            );
            let text = std::fs::read_to_string(&path).unwrap();
            let loads = loads(&path, &text);
            assert_eq!(loads, expected, "{name}");
        }
    }

    #[test]
    fn compile_only_the_functions_that_main_reaches() {
        for (name, count) in [
            ("basics/fib", 2),
            ("basics/imports/main", 7),
            ("functions/callbacks_across_modules/main", 8),
        ] {
            let path = format!("{}/tests/programs/{name}.fn", env!("CARGO_MANIFEST_DIR"));
            let text = std::fs::read_to_string(&path).unwrap();
            let program = build(&path, &text).unwrap();
            assert_eq!(program.functions.len(), count, "{name}");
            let more = format!("unused(x) -> unknown(x) + False\n{text}");
            if !text.contains("import") {
                assert_eq!(build(&path, &more).unwrap().functions.len(), count);
            }
        }
    }

    #[test]
    fn check_an_unused_signature_without_emitting_its_callees() {
        let text = "twice(n) -> n + n
                    count : List(Nat) -> Nat
                    count(xs) -> twice(xs.size())
                    main!(h) -> h.exit!(0)";
        assert_eq!(build("test.fn", text).unwrap().functions.len(), 1);
        for bad in ["xs.size(1)", "if xs then 0 else 1", "twice(True)"] {
            assert!(build("test.fn", &text.replace("twice(xs.size())", bad)).is_err());
        }
    }

    #[test]
    fn reuse_map_lengths_until_a_filter_can_shorten_the_list() {
        assert_eq!(
            loads("main.fn", include_str!("../tests/programs/fusion/chain.fn")),
            (0, 0)
        );
        for (tail, expected) in [("", 0), (".keep_if(|x| x < 5)", 1)] {
            let text =
                format!("main!(h) -> h.exit!(U8.wrap(List.range(10).map(|x| x + 1){tail}.size()))");
            assert_eq!(loads("main.fn", &text).0, expected);
        }
    }

    #[test]
    fn keep_the_call_between_the_builder_and_reader() {
        let text = r"Chain : [End, Link(Nat, Chain)]
chain(n, rest) -> if n == 0 then rest else chain(n - 1, Link(n, rest))
total(End, acc) -> acc
total(Link(x, rest), acc) -> total(rest, acc + x)
wait(x) -> wait(x)
main!(h) -> (z = 0 h.exit!(U8.wrap(total(chain(2, End), (_ = wait(z) z)))))";
        let program = build("main.fn", text).unwrap();
        let main = &program.functions[&0];
        let calls = main
            .blocks
            .iter()
            .flat_map(|b| &main.code[b.range()])
            .filter(|(_, i)| matches!(i, Inst::Call(..)));
        assert_eq!(calls.count(), 3);
    }

    fn loads(path: &str, text: &str) -> (usize, usize) {
        let program = build(path, text).unwrap();
        let mut loads = (0, 0);
        for f in program.functions.values() {
            for block in &f.blocks {
                for (_, inst) in &f.code[block.range()] {
                    match inst {
                        Inst::Length(_) => loads.0 += 1,
                        Inst::Read(..) => loads.1 += 1,
                        _ => {}
                    }
                }
            }
        }
        loads
    }
}
