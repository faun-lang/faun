//! An executable for macOS. The kernel only runs signed programs that dyld
//! loads, and dyld requires libSystem, though the program doesn't use it. The
//! signature is a list of hashes, which anyone can make.
use sha2::{Digest, Sha256};

const BASE: u64 = 0x1_0000_0000;
/// Memory has pages of 16 KiB, but a signature has a hash for every 4 KiB.
const PAGE: usize = 0x4000;
const HASHED: usize = 0x1000;

const COMMANDS: u32 = 11;
pub(crate) const HEADERS: usize = 32 // the file
    + 3 * 72 + 80 // segments, with one section
    + 48 // dyld information
    + 24 + 80 // symbols
    + 32 // dyld
    + 24 // version
    + 24 // entry
    + 56 // libSystem
    + 16; // signature
const _: () = assert!(HEADERS.is_multiple_of(8));

const NAME: &[u8; 8] = b"program\0";
/// The parts of a signature before its hashes.
const BLOB: usize = 20;
const DIRECTORY: usize = 48 + NAME.len();

fn narrow(n: usize) -> u32 {
    u32::try_from(n).expect("the program is too large")
}

struct Header<'a> {
    out: &'a mut [u8],
    at: usize,
}

impl Header<'_> {
    fn bytes(&mut self, bytes: &[u8]) {
        self.out[self.at..self.at + bytes.len()].copy_from_slice(bytes);
        self.at += bytes.len();
    }

    fn halves(&mut self, halves: &[u32]) {
        for half in halves {
            self.bytes(&half.to_le_bytes());
        }
    }

    /// A name with zeros after it.
    fn name(&mut self, name: &str) {
        self.bytes(name.as_bytes());
        self.at += 16 - name.len();
    }

    /// An address and a size in memory, then the same in the file.
    fn segment(&mut self, name: &str, words: [u64; 4], access: u32, sections: u32) {
        self.halves(&[0x19, 72 + 80 * sections]); // LC_SEGMENT_64
        self.name(name);
        for word in words {
            self.bytes(&word.to_le_bytes());
        }
        self.halves(&[access, access, sections, 0]);
    }
}

/// Fill in the headers and sign the image.
pub(crate) fn finish(image: &mut Vec<u8>) {
    let code = image.len() - HEADERS;
    image.resize(image.len().next_multiple_of(PAGE), 0);
    let text = image.len();
    let signature = BLOB + DIRECTORY + text / HASHED * 32;
    let [size, signed] = [text, signature].map(|n| u64::from(narrow(n)));
    let start = narrow(HEADERS);

    let mut header = Header { out: image, at: 0 };
    // MH_MAGIC_64, CPU_TYPE_ARM64, any subtype, MH_EXECUTE
    header.halves(&[0xfeed_facf, 0x0100_000c, 0, 2]);
    // MH_NOUNDEFS, MH_DYLDLINK, MH_TWOLEVEL and MH_PIE
    header.halves(&[COMMANDS, start - 32, 0x20_0085, 0]);
    header.segment("__PAGEZERO", [0, BASE, 0, 0], 0, 0);
    header.segment("__TEXT", [BASE, size, 0, size], 5, 1);
    header.name("__text");
    header.name("__TEXT");
    header.bytes(&(BASE + u64::from(start)).to_le_bytes());
    header.bytes(&u64::from(narrow(code)).to_le_bytes());
    // Its place in the file, an alignment of 8 and the flags for instructions
    header.halves(&[start, 3, 0, 0, 0x8000_0400, 0, 0, 0]);
    let mapped = signed.next_multiple_of(u64::from(narrow(PAGE)));
    header.segment("__LINKEDIT", [BASE + size, mapped, size, signed], 1, 0);
    header.halves(&[0x8000_0022, 48]); // LC_DYLD_INFO_ONLY, with nothing to bind
    header.at += 40;
    header.halves(&[2, 24, 0, 0, 0, 0]); // LC_SYMTAB
    header.halves(&[0xb, 80]); // LC_DYSYMTAB
    header.at += 72;
    header.halves(&[0xe, 32, 12]); // LC_LOAD_DYLINKER
    header.bytes(b"/usr/lib/dyld\0\0\0\0\0\0\0");
    // LC_BUILD_VERSION: macOS, and 11.0 as the oldest version and as the SDK
    header.halves(&[0x32, 24, 1, 0xb_0000, 0xb_0000, 0]);
    header.halves(&[0x8000_0028, 24, start, 0, 0, 0]); // LC_MAIN
    header.halves(&[0xc, 56, 24, 0, 1 << 16, 1 << 16]); // LC_LOAD_DYLIB
    header.bytes(b"/usr/lib/libSystem.B.dylib\0\0\0\0\0\0");
    header.halves(&[0x1d, 16, narrow(text), narrow(signature)]); // LC_CODE_SIGNATURE
    debug_assert_eq!(header.at, HEADERS);
    sign(image);
}

/// Add an ad hoc signature, whose numbers have their highest byte first.
fn sign(image: &mut Vec<u8>) {
    let text = image.len();
    let pages = text / HASHED;
    let directory = DIRECTORY + 32 * pages;
    for half in [
        0xfade_0cc0, // a signature with one part, the code directory
        narrow(BLOB + directory),
        1,
        0,
        narrow(BLOB),
        0xfade_0c02, // the code directory
        narrow(directory),
        0x2_0100, // version
        2,        // CS_ADHOC
        narrow(DIRECTORY),
        48, // the name
        0,
        narrow(pages),
        narrow(text),
        0x2002_000c, // SHA-256 of 32 bytes, for pages of 2^12
        0,
        0,
    ] {
        image.extend(half.to_be_bytes());
    }
    image.extend(NAME);
    for page in 0..pages {
        let hash = Sha256::digest(&image[page * HASHED..][..HASHED]);
        image.extend(hash);
    }
}
