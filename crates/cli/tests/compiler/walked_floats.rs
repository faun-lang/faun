//! Every program the ratchet measures, and each example that computes with
//! floats, writes the same with its float routines walked as recognized.
//!
//! Recognizing a routine only lets a target replace it with an instruction:
//! a stale table of fingerprints must leave every program as it was, only
//! slower. A walked routine is natural-number code the recognized build never
//! runs, so this is also where the targets meet the guard-heavy code the
//! routines are.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use faun_machine::targets::{SymbolTable, Target};
use faun_wasm32_wasi::Wasm32Wasi;
use faun_x86_64_linux::X86_64_LINUX;

fn repository() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[derive(Clone, Copy)]
enum Input {
    Argument(&'static str),
    Fasta,
    Bytes(usize),
    Nothing,
}

struct Program {
    source: PathBuf,
    input: Input,
}

/// Each size keeps a program to a fraction of a second with its float
/// routines walked.
#[expect(clippy::too_many_lines, reason = "one list of every program")]
fn collect_programs() -> Vec<Program> {
    let examples = repository().join("examples");
    let mut programs: Vec<Program> = [
        ("binary-trees", Input::Argument("10")),
        ("fannkuch-redux", Input::Argument("7")),
        ("fasta", Input::Argument("1000")),
        ("k-nucleotide", Input::Fasta),
        ("mandelbrot", Input::Argument("16")),
        ("md5", Input::Bytes(1000)),
        ("n-body", Input::Argument("50")),
        ("pidigits", Input::Argument("27")),
        ("spectral-norm", Input::Argument("6")),
        ("checksum", Input::Bytes(1024)),
        ("collatz", Input::Argument("100")),
        ("crc32", Input::Bytes(16)),
        ("gzip", Input::Bytes(256)),
        ("inflate", Input::Argument("200")),
        ("png", Input::Argument("8")),
        ("perft", Input::Argument("2")),
        ("queens", Input::Argument("6")),
        ("sha256", Input::Bytes(1000)),
        ("sieve", Input::Argument("1000")),
        ("sort", Input::Argument("24")),
    ]
    .into_iter()
    .map(|(name, input)| Program {
        source: crate::support::ratchet_program(name).join("main.fn"),
        input,
    })
    .collect();
    let mut probes: Vec<_> = std::fs::read_dir(repository().join("eval/probes"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("sizes").exists())
        .collect();
    probes.sort();
    for probe in probes {
        for file in ["main.fn", "twin.fn"] {
            programs.push(Program {
                source: probe.join(file),
                input: Input::Argument("8"),
            });
        }
    }
    programs.push(Program {
        source: examples.join("newton.fn"),
        input: Input::Nothing,
    });
    programs.push(Program {
        source: examples.join("nbody-untyped/main.fn"),
        input: Input::Argument("50"),
    });
    programs
}

#[derive(Clone, Copy, Debug)]
enum Backend {
    /// x86-64 at the default level, x86-64-v3.
    X86,
    /// x86-64 at its baseline level, as a processor without FMA3 runs it:
    /// every fused product and count of ones is software.
    X86Baseline,
    Wasm,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Floats {
    /// What `faun build` builds.
    Recognized,
    Walked,
}

fn build_image(source: &Path, backend: Backend, floats: Floats) -> Vec<u8> {
    match backend {
        Backend::X86 => build_for(source, &X86_64_LINUX, floats),
        Backend::X86Baseline => without_fma(&build_for(source, baseline(), floats)),
        Backend::Wasm => build_for(source, &Wasm32Wasi, floats),
    }
}

/// x86-64 Linux at x86-64-v1.
fn baseline() -> &'static dyn Target {
    let v1 = X86_64_LINUX.levels()[0];
    assert_eq!(v1.level(), Some("x86-64-v1"));
    v1
}

fn build_for(source: &Path, target: &dyn Target, floats: Floats) -> Vec<u8> {
    let backend = target.name();
    let mut program = crate::support::lower_to_barb(source, target)
        .unwrap_or_else(|error| panic!("{}: {}", source.display(), error.message));
    if floats == Floats::Walked {
        barb::test_support::walk_floats(&mut program);
    }
    let program = faun_driver::optimize(program, target);
    let built = faun_machine::lower_to_machine_ir(&program, &target.routines())
        .and_then(|ir| target.compile_machine_ir_with(&ir, SymbolTable::Omitted));
    built.unwrap_or_else(|error| panic!("{} on {backend}: {error}", source.display()))
}

#[derive(PartialEq, Eq)]
struct Finished {
    status: i32,
    output: Vec<u8>,
}

fn run(image: &[u8], backend: Backend, input: Input, path: &Path) -> Finished {
    // An image is written and started one at a time: a child another
    // thread starts while this one's image is open to write would hold it
    // open, and the image would be busy when it is run.
    static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let starting = ONE_AT_A_TIME.lock().unwrap();
    std::fs::write(path, image).unwrap();
    let mut command = match backend {
        Backend::X86 | Backend::X86Baseline => {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
            Command::new(path)
        }
        Backend::Wasm => {
            let mut wasmtime = Command::new("wasmtime");
            wasmtime.arg(path);
            wasmtime
        }
    };
    if let Input::Argument(argument) = input {
        command.arg(argument);
    }
    let stdin = input_bytes(input);
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    drop(starting);
    let mut pipe = child.stdin.take().unwrap();
    let feeding = std::thread::spawn(move || {
        use std::io::Write as _;
        // A program may stop reading before the end.
        let _ = pipe.write_all(&stdin);
    });
    let output = child.wait_with_output().unwrap();
    feeding.join().unwrap();
    Finished {
        status: output.status.code().unwrap_or(-1),
        output: output.stdout,
    }
}

fn input_bytes(input: Input) -> Vec<u8> {
    match input {
        Input::Argument(_) | Input::Nothing => Vec::new(),
        Input::Fasta => {
            std::fs::read(crate::support::ratchet_program("fasta").join("expected.out")).unwrap()
        }
        // The walk is fixed and reaches every byte value.
        Input::Bytes(count) => (0..count)
            .map(|at| u8::try_from((at * 167 + 13) % 256).unwrap())
            .collect(),
    }
}

fn check(backend: Backend) {
    let scratch = std::env::temp_dir().join(format!(
        "faun-walked-floats-{backend:?}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&scratch).unwrap();
    let programs = collect_programs();
    let failures: Vec<String> = std::thread::scope(|scope| {
        #[expect(
            clippy::needless_collect,
            reason = "every program is started before any is waited for"
        )]
        let running: Vec<_> = programs
            .iter()
            .enumerate()
            .map(|(at, Program { source, input })| {
                let scratch = &scratch;
                scope.spawn(move || {
                    check_program(source, *input, backend, &scratch.join(at.to_string()))
                })
            })
            .collect();
        running
            .into_iter()
            .filter_map(|handle| handle.join().unwrap())
            .collect()
    });
    std::fs::remove_dir_all(&scratch).unwrap();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn check_program(source: &Path, input: Input, backend: Backend, scratch: &Path) -> Option<String> {
    let recognized = build_image(source, backend, Floats::Recognized);
    let walked = build_image(source, backend, Floats::Walked);
    if recognized == walked {
        // A program computing with floats must differ, or nothing was
        // recognized to walk.
        return source
            .to_string_lossy()
            .contains("mandelbrot")
            .then(|| format!("{}: no float operation recognized", source.display()));
    }
    let expected = run(
        &recognized,
        backend,
        input,
        &scratch.with_extension("recognized"),
    );
    let said = run(&walked, backend, input, &scratch.with_extension("walked"));
    (expected.status != 0 || said != expected).then(|| {
        format!(
            "{}: recognized left {} writing {} bytes, walked left {} writing {} bytes{}",
            source.display(),
            expected.status,
            expected.output.len(),
            said.status,
            said.output.len(),
            if said.output == expected.output {
                ""
            } else {
                ", and they differ"
            },
        )
    })
}

#[test]
fn match_recognized_on_x86_64() {
    check(Backend::X86);
}

/// Below the default level the recognized build keeps each definition for
/// a processor without the instruction, and those must answer alike too.
#[test]
fn match_recognized_on_x86_64_v1_without_fma3() {
    check(Backend::X86Baseline);
}

/// On wasm32 every float operation runs its body anyway; recognizing one
/// only lets the compiler fold it with the host's arithmetic.
#[test]
fn match_recognized_on_wasm32() {
    check(Backend::Wasm);
}

/// Sums the patterns `fma` answers for random triples and triples whose
/// addend cancels most of the product, so a wrong rounding anywhere shows.
const FUSED: &str = "
    step : U64 -> U64
    step(s) -> (
      a = s ^ (s << 13)
      b = a ^ (a >> 7)
      b ^ (b << 17)
    )

    # A pattern near one in magnitude, or across the whole range.
    operand : U64 -> F64
    operand(r) -> if r % 3 == 0 then F64.of_bits(r) else F64.of_bits((r & 0x800fffffffffffff) | (((r >> 59) + 1015) << 52))

    sum : (U64, Nat, U64) -> U64
    sum(_, 0, total) -> total
    sum(s, n, total) -> (
      x = operand(step(s))
      y = operand(step(step(s)))
      t = step(step(step(s)))
      z = if t % 2 == 0 then (x * y).neg() + operand(t) * F64.epsilon else operand(t)
      r = x.fma(y, z).to_bits()
      narrow = F32.of_bits(U32.wrap(r)).fma(F32.of_bits(U32.wrap(t)), F32.of_bits(U32.wrap(s)))
      e = x.product_error(if t % 3 == 0 then operand(t) else y).to_bits()
      sum(step(t), n - 1, (total * 31) ^ r ^ U64.wrap(narrow.to_bits()) ^ (e * 7))
    )

    main!(host) -> (
      host.println!(sum(88172645463325252, 20000, 0).to_str())
      host.exit!(0)
    )
";

/// The ways an image computes `fma` and `product_error` all answer alike:
/// at x86-64-v1 the instruction, the definition, and the definition walked;
/// at x86-64-v3, the default, the instruction with no question, where this
/// processor has it; and on wasm32 the definition inlined. An x86-64-v1
/// image takes the definition where its start writes zero for whether the
/// processor has FMA3, so a copy is patched to write zero.
#[test]
fn fused_paths_agree() {
    let package = crate::support::Package::new("fused-paths", FUSED);
    let (recognized, others) = fused_images(&package.entry());
    let scratch = std::env::temp_dir().join(format!("faun-fused-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let instruction = run(
        &recognized,
        Backend::X86,
        Input::Nothing,
        &scratch.join("fused"),
    );
    let answers: Vec<_> = others
        .iter()
        .enumerate()
        .map(|(at, (name, backend, image))| {
            let path = scratch.join(format!("{at}.wasm"));
            (name, run(image, *backend, Input::Nothing, &path))
        })
        .collect();
    std::fs::remove_dir_all(&scratch).unwrap();
    assert_eq!(instruction.status, 0);
    assert!(!instruction.output.is_empty());
    for (name, answer) in answers {
        assert!(answer == instruction, "{name} answers otherwise");
    }
}

/// An image to run, by what it shows.
type Named = (&'static str, Backend, Vec<u8>);

/// The x86-64-v1 image of `source`, which asks the processor for FMA3,
/// and each other way to compute it.
fn fused_images(source: &Path) -> (Vec<u8>, Vec<Named>) {
    let recognized = build_for(source, baseline(), Floats::Recognized);
    let fused = [0xC4, 0xE2, 0xF9, 0xB9];
    assert!(
        recognized.windows(4).any(|bytes| bytes == fused),
        "no vfmadd231sd"
    );
    let software = without_fma(&recognized);
    assert!(software != recognized, "the start records no FMA3");
    let walked = build_for(source, baseline(), Floats::Walked);
    let wasm = build_image(source, Backend::Wasm, Floats::Recognized);
    let mut others = vec![
        ("the definition", Backend::X86, software),
        ("the walked definition", Backend::X86, walked),
        ("wasm32", Backend::Wasm, wasm),
    ];
    assert_eq!(X86_64_LINUX.level(), Some("x86-64-v3"));
    if std::arch::is_x86_feature_detected!("fma") {
        let leveled = build_image(source, Backend::X86, Floats::Recognized);
        others.push(("x86-64-v3", Backend::X86, leveled));
    }
    (recognized, others)
}

/// `image` with its start patched to write zero for whether the processor
/// has FMA3, so that it takes each definition. An image that never asks is
/// returned as it is.
fn without_fma(image: &[u8]) -> Vec<u8> {
    // `mov eax, 1` and the byte store of `al` that records FMA3.
    let found = [0xB8, 1, 0, 0, 0, 0x48, 0x88, 0x01];
    let at: Vec<_> = image
        .windows(found.len())
        .enumerate()
        .filter(|(_, bytes)| *bytes == found)
        .map(|(at, _)| at)
        .collect();
    let mut software = image.to_vec();
    match at[..] {
        [] => {}
        [at] => software[at + 1] = 0,
        _ => panic!("the start records FMA3 once, at {at:?}"),
    }
    software
}
