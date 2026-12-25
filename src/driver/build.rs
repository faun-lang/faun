//! Builds the checked standard library and hosts, one snapshot for each target.
//! Their sources are embedded in faun-frontend.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::{env, fs};

const STACK: usize = 512 << 20;

fn main() {
    // Cargo already rebuilds this when faun-frontend or its sources change.
    println!("cargo::rerun-if-changed=build.rs");
    let snapshots = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(faun_frontend::snapshots)
        .expect("the checking thread starts")
        .join()
        .expect("checking the standard library does not panic")
        .unwrap_or_else(|error| panic!("the standard library failed to compile: {error}"));
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    let mut table = String::from("&[\n");
    for (target, library) in snapshots {
        let name = format!("{target}.snapshot");
        fs::write(out.join(&name), library).expect("OUT_DIR is writable");
        writeln!(
            table,
            "    Snapshot {{ target: {target:?}, library: include_bytes!({name:?}) }},"
        )
        .expect("writing to a string");
    }
    table.push(']');
    fs::write(out.join("snapshots.rs"), table).expect("OUT_DIR is writable");
}
