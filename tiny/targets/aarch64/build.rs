// Compile the runtime for each system once, while building the compiler.
#[path = "../assemble.rs"]
mod assemble;

fn main() {
    println!("cargo:rerun-if-changed=runtime");
    println!("cargo:rerun-if-changed=../assemble.rs");
    // Collect at every small allocation to find a pointer that the roots miss.
    println!("cargo:rerun-if-env-changed=TINY_STRESS");
    let stress = std::env::var_os("TINY_STRESS").map(|_| "-DSTRESS");
    for (name, system) in [("linux", None), ("macos", Some("-DMACOS"))] {
        let mut arguments = vec![
            "--target=aarch64-none-elf",
            "-O2",
            "-Wall",
            "-Werror",
            "-ffreestanding",
            "-fno-builtin",
            "-fno-asynchronous-unwind-tables",
            "-fomit-frame-pointer",
            // macOS keeps this register for itself.
            "-ffixed-x18",
            // Keep constants and tables out of other sections.
            "-mcmodel=tiny",
            "-fno-jump-tables",
            "-fno-vectorize",
            "-fno-slp-vectorize",
            "runtime/runtime.c",
        ];
        arguments.extend(system.into_iter().chain(stress));
        assemble::assemble(name, &arguments);
    }
}
