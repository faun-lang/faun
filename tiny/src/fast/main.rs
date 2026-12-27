//! A compiler for speed: it reuses Faun's checker, translates the program into
//! SSA in one walk, and writes machine code and an executable directly.
mod alloc;
mod arith;
mod emit;
mod image;
mod info;
mod lower;
mod own;
mod ssa;
mod types;
mod x86;

mod runtime {
    include!(concat!(env!("OUT_DIR"), "/runtime.rs"));
}

use std::error::Error;
use std::path::Path;
use std::time::Instant;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args_os().skip(1);
    let (Some(source), Some(output)) = (args.next(), args.next()) else {
        return Err("usage: tiny-fast SOURCE OUTPUT".into());
    };
    let start = Instant::now();
    faun_driver::load_standard();
    let platform =
        faun_frontend::Platform::new("x86_64-linux").with_longest_list(Some((1 << 47) - 1));
    let program =
        faun_frontend::lower_to_barb(Path::new(&source), &platform).map_err(|e| e.to_string())?;
    let front = start.elapsed();
    let image = compile(&program)?;
    let code = start.elapsed();
    write(Path::new(&output), &image)?;
    if std::env::var_os("TINY_TIME").is_some() {
        eprintln!(
            "front {:?} code {:?} write {:?}",
            front,
            code.saturating_sub(front),
            start.elapsed().saturating_sub(code)
        );
    }
    Ok(())
}

fn compile(program: &barb::Program) -> Result<Vec<u8>, String> {
    let mut lower = lower::Lower::new(program);
    let mut owner = own::Owner::default();
    let mut emitter = emit::Emitter::default();
    emitter.code().extend([0xe9, 0, 0, 0, 0]); // the entry is function 0
    emitter.calls.push((1, 0));
    let dump = std::env::var_os("TINY_DUMP").is_some();
    if dump {
        eprintln!("{}", program.render());
    }
    let mut next = 0;
    while let Some(&f) = lower.queue.get(next) {
        lower.function(f);
        if let Some(error) = lower.error.take() {
            return Err(error);
        }
        owner.run(&mut lower.ssa);
        if dump {
            let name = program.name(program.function(f).name);
            let at = emitter.code().len();
            eprintln!("{next} {name} at {at:x}:\n{}", lower.ssa.render());
        }
        emitter.function(ssa::id(next), &lower.ssa);
        next += 1;
    }
    emitter.resolve(next);
    Ok(executable(emitter.code(), &lower.image.words))
}

/// The runtime, the program's code and its constants, each in a segment.
fn executable(code: &[u8], data: &[u64]) -> Vec<u8> {
    const PAGE: usize = 4096;
    let text = include_bytes!(concat!(env!("OUT_DIR"), "/runtime.bin"));
    let mut out = vec![0; PAGE];
    let mut segments = vec![(0x40_1000, PAGE, text.len(), text.len(), 5)];
    out.extend(text);
    // Pages of a segment have the same offsets in the file and in memory.
    out.resize(out.len().next_multiple_of(PAGE), 0);
    segments.push((ssa::ix(emit::CODE), out.len(), code.len(), code.len(), 5));
    out.extend(code);
    out.resize(out.len().next_multiple_of(PAGE), 0);
    segments.push((0x2000_0000, out.len(), 8 * data.len(), 8 * data.len(), 6));
    out.extend(data.iter().flat_map(|w| w.to_le_bytes()));
    segments.push((0x60_0000, 0, 0, 0x1000, 6));
    let mut head = Vec::with_capacity(PAGE);
    head.extend(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    head.extend([2, 0, 62, 0, 1, 0, 0, 0]);
    head.extend(0x40_1000u64.to_le_bytes());
    head.extend(64u64.to_le_bytes());
    head.extend([0; 12]);
    head.extend([
        64,
        0,
        56,
        0,
        u8::try_from(segments.len()).unwrap(),
        0,
        0,
        0,
        0,
        0,
        0,
        0,
    ]);
    for (address, offset, size, memory, flags) in segments {
        head.extend(1u32.to_le_bytes());
        head.extend(u32::to_le_bytes(flags));
        for n in [offset, address, address, size, memory, PAGE] {
            head.extend((n as u64).to_le_bytes());
        }
    }
    out[..head.len()].copy_from_slice(&head);
    out
}

// A new file each time, since the old one may be running.
fn write(path: &Path, image: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    use std::os::unix::fs::OpenOptionsExt;
    let _ = std::fs::remove_file(path);
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true).mode(0o755);
    options.open(path)?.write_all(image)
}
