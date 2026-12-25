//! Tests that need no Windows. `src/cli/tests/windows.rs` runs programs.

use faun_machine::programs::image;

use crate::X86_64_WINDOWS;

#[test]
fn image_has_pe_headers_and_only_used_imports() {
    let image = image(&X86_64_WINDOWS, &faun_machine::programs::hello_world());
    assert_eq!(&image[..2], b"MZ");
    assert_eq!(&image[64..70], b"PE\0\0\x64\x86");
    assert_eq!(image.len() % 0x200, 0);
    let holds = |name: &[u8]| image.windows(name.len()).any(|part| part == name);
    assert!(holds(b"WriteFile\0") && holds(b"ExitProcess\0"));
    assert!(!holds(b"NtCreateFile\0") && !holds(b"ProcessPrng\0"));
}

#[test]
fn build_repeats() {
    let build = || image(&X86_64_WINDOWS, &faun_machine::programs::hello_world());
    assert_eq!(build(), build());
}

#[test]
fn empty_buffer_takes_no_room_in_image() {
    let mut program = faun_machine::programs::hello_world();
    let small = image(&X86_64_WINDOWS, &program).len();
    program.global(&vec![0; 1 << 20]);
    assert_eq!(image(&X86_64_WINDOWS, &program).len(), small);
}
