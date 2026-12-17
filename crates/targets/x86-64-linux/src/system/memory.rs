//! A program's memory is mappings of its own, each grown by `mremap`.

use faun_x86_64::{Builder, VReg};

const SYS_MMAP: u16 = 9;
const SYS_MREMAP: u16 = 25;
const MREMAP_MAYMOVE: u64 = 1;
const SYS_MADVISE: u16 = 28;
const MADV_HUGEPAGE: u64 = 14;
const HUGE_PAGE_BYTES: u64 = 2 * 1024 * 1024;
const PROT_READ_WRITE: u64 = 0x3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x22;

/// Returns the address of as many new bytes as it is passed.
pub(super) fn grow(builder: &mut Builder, args: &[VReg]) -> VReg {
    let size = args[0];
    let anywhere = builder.word(0);
    let protection = builder.word(PROT_READ_WRITE);
    let flags = builder.word(MAP_PRIVATE_ANONYMOUS);
    let no_file = builder.word(u64::MAX);
    let offset = builder.word(0);
    let address = builder.system_call(
        SYS_MMAP,
        &[anywhere, size, protection, flags, no_file, offset],
    );
    huge_pages(builder, address, size)
}

/// Moves a mapping to as many bytes as it is newly passed. The kernel may
/// move the pages wherever the mapping cannot grow where it lies.
pub(super) fn remap(builder: &mut Builder, args: &[VReg]) -> VReg {
    let may_move = builder.word(MREMAP_MAYMOVE);
    let address = builder.system_call(SYS_MREMAP, &[args[0], args[1], args[2], may_move]);
    huge_pages(builder, address, args[2])
}

/// Advises huge pages for a mapping of `size` bytes at `address` before its
/// first write, including when a small mapping grows, and returns `address`
/// even if the kernel declines. Where the mapping failed, `address` is an
/// error, which no page starts at, so the kernel declines that too.
fn huge_pages(builder: &mut Builder, address: VReg, size: VReg) -> VReg {
    let huge = builder.word(HUGE_PAGE_BYTES);
    let small = builder.below(size, huge);
    let (small, large) = builder.branch(small);
    builder.enter(large);
    let advice = builder.word(MADV_HUGEPAGE);
    builder.system_call(SYS_MADVISE, &[address, size, advice]);
    let advised = builder.block();
    builder.rejoin(&[small, advised]);
    address
}
