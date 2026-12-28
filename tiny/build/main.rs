//! Read the library once, while building the compiler.
mod catalogue;
#[path = "../src/hash.rs"]
mod hash;

fn main() {
    catalogue::generate();
}
