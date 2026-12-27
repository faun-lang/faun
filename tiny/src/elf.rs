//! Static Linux x86-64 ELF. The headers, literal bytes and code share one RX segment.

use crate::Op;

const BASE: usize = 0x40_0000;
const HEADERS: usize = 64 + 2 * 56;

fn word(n: usize) -> [u8; 8] {
    u64::try_from(n).unwrap().to_le_bytes()
}

fn headers(out: &mut [u8], entry: usize) {
    let size = word(out.len());
    out[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    out[16..21].copy_from_slice(&[2, 0, 62, 0, 1]); // ET_EXEC, EM_X86_64, version
    out[24..32].copy_from_slice(&word(entry));
    out[32] = 64; // Program header offset
    out[52..58].copy_from_slice(&[64, 0, 56, 0, 2, 0]); // Header sizes and count

    out[64] = 1; // PT_LOAD
    out[68] = 5; // RX
    out[80..88].copy_from_slice(&word(BASE));
    out[88..96].copy_from_slice(&word(BASE));
    out[96..104].copy_from_slice(&size);
    out[104..112].copy_from_slice(&size);
    out[112..120].copy_from_slice(&word(4096));
    out[120..124].copy_from_slice(&0x6474_e551_u32.to_le_bytes()); // PT_GNU_STACK
    out[124] = 6; // RW
}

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
