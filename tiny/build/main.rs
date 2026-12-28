//! Read the library once, while building the compiler.
mod catalogue;
#[path = "../src/clauses.rs"]
mod clauses;
#[path = "../src/hash.rs"]
mod hash;

fn main() {
    catalogue::generate();
}
