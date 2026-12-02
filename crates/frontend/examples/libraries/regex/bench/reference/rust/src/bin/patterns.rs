//! How many matches a pattern has in standard input, with Rust's `regex`.

use regex::bytes::Regex;
use std::io::Read;

fn main() {
    let pattern = std::env::args().nth(1).expect("a pattern");
    let mut text = Vec::new();
    std::io::stdin().read_to_end(&mut text).unwrap();
    println!("{}", Regex::new(&pattern).unwrap().find_iter(&text).count());
}
