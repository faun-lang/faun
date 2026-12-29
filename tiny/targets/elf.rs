//! A static executable for Linux, with one segment.
const BASE: usize = 0x40_0000;
pub(crate) const HEADERS: usize = 64 + 2 * 56;

fn word(n: usize) -> [u8; 8] {
    u64::try_from(n).unwrap().to_le_bytes()
}

pub(crate) fn headers(out: &mut [u8], entry: usize, machine: u8, page: usize) {
    let size = word(out.len());
    out[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    out[16..21].copy_from_slice(&[2, 0, machine, 0, 1]); // ET_EXEC, machine, version
    out[24..32].copy_from_slice(&word(BASE + entry));
    out[32] = 64; // Program header offset
    out[52..58].copy_from_slice(&[64, 0, 56, 0, 2, 0]); // Header sizes and count

    out[64] = 1; // PT_LOAD
    out[68] = 5; // RX
    out[80..88].copy_from_slice(&word(BASE));
    out[88..96].copy_from_slice(&word(BASE));
    out[96..104].copy_from_slice(&size);
    out[104..112].copy_from_slice(&size);
    out[112..120].copy_from_slice(&word(page));
    out[120..124].copy_from_slice(&0x6474_e551_u32.to_le_bytes()); // PT_GNU_STACK
    out[124] = 6; // RW
}
