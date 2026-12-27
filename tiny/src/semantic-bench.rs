//! Measure a fresh application through the production frontend and unoptimized Barb.
use faun_frontend::packages::Packages;
use faun_frontend::{Package, Platform, check_resolved, lower_checked, resolve_package};
use std::{env, path::Path, time::Instant};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let input = env::args_os().nth(1).ok_or("expected a Faun application")?;
    let platform = Platform::new("x86_64-linux").with_longest_list(Some((1 << 47) - 1));
    let start = Instant::now();
    faun_driver::load_standard();
    let loaded = resolve_package(Path::new(&input), &platform, Packages::default())?;
    let resolved = start.elapsed();
    let checked = check_resolved(loaded)?;
    let typed = start.elapsed();
    let Package::Application(program) = lower_checked(checked, &platform)?.output else {
        return Err("expected an application".into());
    };
    let lowered = start.elapsed();
    println!(
        "{},{},{},{}",
        resolved.as_nanos(),
        typed.saturating_sub(resolved).as_nanos(),
        lowered.saturating_sub(typed).as_nanos(),
        program.functions().len()
    );
    Ok(())
}
