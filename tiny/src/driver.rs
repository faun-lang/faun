use std::error::Error;
use std::fs::OpenOptions;
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

pub(crate) enum Op {
    /// True for print, which must finish the write or exit on error.
    Write(Vec<u8>, bool),
    Exit(u8),
}

pub(crate) fn run(lower: fn(&Path) -> Result<Vec<Op>, String>) -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (source, output) = match args.as_slice() {
        [build, source, flag, output] if build == "build" && flag == "-o" => (source, output),
        _ => return Err("expected build SOURCE -o OUTPUT".into()),
    };
    let start = std::time::Instant::now();
    let ops = lower(Path::new(source))?;
    let image = crate::elf::emit(&ops);
    let compiled = start.elapsed();
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o755)
        .open(output)?;
    file.write_all(&image)?;
    drop(file);
    let written = start.elapsed();
    if std::env::var_os("TINY_TIME").is_some() {
        eprintln!("{} {}", compiled.as_nanos(), written.as_nanos());
    }
    Ok(())
}
