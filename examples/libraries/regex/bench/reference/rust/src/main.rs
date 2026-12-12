//! Regex-redux with Rust's `regex` crate, single-threaded, as the reference
//! the Faun program is timed against.

use regex::bytes::Regex;
use std::io::Read;

const VARIANTS: [&str; 9] = [
    "agggtaaa|tttaccct",
    "[cgt]gggtaaa|tttaccc[acg]",
    "a[act]ggtaaa|tttacc[agt]t",
    "ag[act]gtaaa|tttac[agt]ct",
    "agg[act]taaa|ttta[agt]cct",
    "aggg[acg]aaa|ttt[cgt]ccct",
    "agggt[cgt]aa|tt[acg]accct",
    "agggta[cgt]a|t[acg]taccct",
    "agggtaa[cgt]|[acg]ttaccct",
];

const SUBSTITUTIONS: [(&str, &str); 5] = [
    ("tHa[Nt]", "<4>"),
    ("aND|caN|Ha[DS]|WaS", "<3>"),
    ("a[NSt]|BY", "<2>"),
    ("<[^>]*>", "|"),
    ("\\|[^|][^|]*\\|", "-"),
];

fn main() {
    let mut data = Vec::new();
    std::io::stdin().read_to_end(&mut data).unwrap();
    let sequence = Regex::new(">.*\n|\n").unwrap().replace_all(&data, &b""[..]).into_owned();
    for pattern in VARIANTS {
        let count = Regex::new(pattern).unwrap().find_iter(&sequence).count();
        println!("{pattern} {count}");
    }
    let mut rewritten = sequence.clone();
    for (pattern, replacement) in SUBSTITUTIONS {
        rewritten = Regex::new(pattern).unwrap().replace_all(&rewritten, replacement.as_bytes()).into_owned();
    }
    println!("\n{}\n{}\n{}", data.len(), sequence.len(), rewritten.len());
}
