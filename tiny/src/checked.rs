mod driver;
mod elf;
#[path = "barb.rs"]
mod lower;

use driver::Op;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::var_os("FAUN_LIBRARY").is_some() {
        return Err("tiny-barb requires the built-in standard library".into());
    }
    faun_driver::load_standard();
    driver::run(lower::lower)
}
