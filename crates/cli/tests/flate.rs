//! The flate library's gzip example, built for this machine and run on the
//! fixtures Python's zlib wrote: every stream gives back its input byte for
//! byte, and a stream cut short or corrupted is refused, never a crash.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

mod support;

use std::path::PathBuf;
use std::process::Stdio;

use support::{BuiltExamples, exit_code, file_name as name, library, pipe};

/// The status a program exited with, and what it wrote to standard output.
struct Finished {
    status: i32,
    written: Vec<u8>,
}

/// `gzip -d` run on `input`, read as `format`.
fn decompress(gzip: &BuiltExamples, format: Option<&str>, input: &[u8]) -> Finished {
    let output = pipe(
        gzip.command("gzip")
            .arg("-d")
            .args(format)
            .stderr(Stdio::null()),
        input,
    );
    Finished {
        status: exit_code(&output),
        written: output.stdout,
    }
}

/// A compressed stream, the format flag it is read with and the input it
/// was made from.
struct Fixture {
    path: PathBuf,
    format: Option<&'static str>,
    expected: Vec<u8>,
}

/// The fixtures.
fn collect_fixtures() -> Vec<Fixture> {
    let dir = library("flate").join("fixtures");
    let mut found: Vec<_> = std::fs::read_dir(dir.join("deflate"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    found.sort();
    found
        .into_iter()
        .map(|path| {
            let name = path.file_name().unwrap().to_str().unwrap();
            let format = match path.extension().unwrap().to_str().unwrap() {
                "gz" => None,
                "zlib" => Some("--zlib"),
                _ => Some("--raw"),
            };
            let input = name.split('.').next().unwrap();
            let expected = std::fs::read(dir.join("input").join(input)).unwrap();
            Fixture {
                path,
                format,
                expected,
            }
        })
        .collect()
}

#[test]
fn every_fixture_inflates_to_its_input() {
    let gzip = BuiltExamples::new("flate", &["gzip"]);
    let all = collect_fixtures();
    assert!(all.len() >= 70, "{} fixtures", all.len());
    for Fixture {
        path,
        format,
        expected,
    } in all
    {
        let Finished { status, written } =
            decompress(&gzip, format, &std::fs::read(&path).unwrap());
        assert_eq!(status, 0, "{}", name(&path));
        assert!(written == expected, "{} inflates to its input", name(&path));
    }
}

/// Every stream cut short, at points through it and at each of its last
/// bytes, is refused with status one.
#[test]
fn a_stream_cut_short_is_refused() {
    let gzip = BuiltExamples::new("flate", &["gzip"]);
    for Fixture { path, format, .. } in collect_fixtures() {
        let stream = std::fs::read(&path).unwrap();
        let len = stream.len();
        let step = (len / 12).max(1);
        let cuts = (0..len).step_by(step).chain(len.saturating_sub(4)..len);
        for cut in cuts {
            let Finished { status, .. } = decompress(&gzip, format, &stream[..cut]);
            assert_eq!(status, 1, "{} cut to {cut} of {len}", name(&path));
        }
    }
}

/// A bit flipped anywhere a container's checksum covers is refused, or
/// read as the same input, as a match a byte further back can be in a run
/// of one byte; one flipped in raw DEFLATE, or bytes that were never a
/// stream, end with an answer or a refusal, never a crash.
#[test]
fn a_corrupted_stream_is_refused_or_read_never_a_crash() {
    let gzip = BuiltExamples::new("flate", &["gzip"]);
    let mut seed: u64 = 1952;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for Fixture {
        path,
        format,
        expected,
    } in collect_fixtures()
    {
        let stream = std::fs::read(&path).unwrap();
        if stream.len() < 24 {
            continue;
        }
        for _ in 0..6 {
            let mut flipped = stream.clone();
            // gzip's time, flags for the compressor and system are read by
            // nobody; zlib's header is checked, and its data by Adler-32.
            let from = if format.is_none() { 10 } else { 0 };
            let at = from + usize::try_from(next()).unwrap() % (stream.len() - from);
            flipped[at] ^= 1 << (next() % 8);
            let Finished { status, written } = decompress(&gzip, format, &flipped);
            let read_alike = status == 0 && written == expected;
            if format == Some("--raw") {
                assert!(status <= 1, "{} flipped at {at}: {status}", name(&path));
            } else {
                assert!(status == 1 || read_alike, "{} flipped at {at}", name(&path));
            }
        }
    }
    for size in [1, 2, 3, 7, 64, 1000, 20000] {
        let noise: Vec<u8> = (0..size).map(|_| next().to_le_bytes()[0]).collect();
        for format in [None, Some("--zlib"), Some("--raw")] {
            let Finished { status, .. } = decompress(&gzip, format, &noise);
            assert!(status <= 1, "{size} random bytes as {format:?}: {status}");
        }
    }
}
