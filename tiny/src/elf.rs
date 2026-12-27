//! Static Linux x86-64 ELF. The headers, literal bytes and code share one RX segment.

use crate::Op;

#[path = "header.rs"]
mod header;
use header::{BASE, HEADERS, headers, word};

pub(crate) fn emit(ops: &[Op]) -> Vec<u8> {
    let mut out = vec![0; HEADERS];
    for op in ops {
        if let Op::Write(bytes, _) = op {
            out.extend_from_slice(bytes);
        }
    }
    let entry = BASE + out.len();
    let mut address = BASE + HEADERS;
    out.reserve(45 * ops.len());
    for op in ops {
        match op {
            Op::Write(bytes, all) => {
                if *all && bytes.is_empty() {
                    continue;
                }
                out.extend([0x48, 0xbe]); // mov rsi, address
                out.extend(word(address));
                out.extend([0x48, 0xba]); // mov rdx, length
                out.extend(word(bytes.len()));
                address += bytes.len();
                out.extend([0x6a, 1, 0x5f]); // rdi = stdout
                out.extend([0x89, 0xf8, 0x0f, 0x05]); // eax = edi (write), syscall
                if *all {
                    out.extend([0x48, 0x85, 0xc0, 0x7f, 5]); // test rax, rax; jg progress
                    out.extend([0x6a, 60, 0x58, 0x0f, 0x05]); // exit(1)
                    out.extend([0x48, 0x01, 0xc6]); // add rsi, rax
                    out.extend([0x48, 0x29, 0xc2, 0x75, 0xea]); // sub rdx, rax; jnz write
                }
            }
            Op::Exit(code) => {
                out.extend([0xbf, *code, 0, 0, 0, 0x6a, 60, 0x58, 0x0f, 0x05]);
                break;
            }
        }
    }
    headers(&mut out, entry);
    out
}
