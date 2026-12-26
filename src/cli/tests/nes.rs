//! Tests of the Nintendo Entertainment System target, through the `faun`
//! command.
//!
//! The tests that play a cartridge run it in Mesen, an emulator that few people
//! have installed. They are ignored unless you ask for them with
//! `cargo test -p faun --test nes -- --include-ignored`.
mod support;

use std::path::{Path, PathBuf};
use std::process::Command;
use support::{Checked, Package, Ran, faun};

fn example(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/nes")
        .join(name)
}

fn build_cartridge(package: &Package, source: &Path) -> PathBuf {
    let output = package.entry().with_file_name("cartridge");
    let built = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["build", "--target", "mos6502-nes", "-o"])
        .arg(&output)
        .arg(source)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    output.with_extension("nes")
}

struct Played {
    status: Option<i32>,
    said: String,
}

/// Mesen opens a setup window if it finds no settings, so the test gives it a
/// home directory with a settings file.
fn play_cartridge(package: &Package, cartridge: &Path, name: &str) -> Played {
    let script = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/nes")
        .join(name);
    let home = package.entry().with_file_name("home");
    let settings = home.join(".config/Mesen2");
    std::fs::create_dir_all(&settings).unwrap();
    std::fs::write(settings.join("settings.json"), "{}").unwrap();
    let ran = Command::new("Mesen")
        .arg("--testRunner")
        .arg(script)
        .arg(cartridge)
        .args([
            "--enableStdout",
            "--doNotSaveSettings",
            "--timeout=60",
            "--nes.port1.type=NesController",
        ])
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env_remove("DISPLAY")
        .env_remove("WAYLAND_DISPLAY")
        .output()
        .expect("Mesen on the path");
    Played {
        status: ran.status.code(),
        said: String::from_utf8_lossy(&ran.stdout).into_owned(),
    }
}

/// A cartridge is a sixteen-byte header and the 32 KiB that the console reads.
/// Its last six bytes are the three interrupt vectors, which point to routines
/// at the start of the cartridge.
#[test]
fn cartridge_layout() {
    let package = Package::new("nes-cartridge", "main!(host) -> host.exit!(0)");
    let image = std::fs::read(build_cartridge(&package, &example("ball.fn"))).unwrap();
    assert_eq!(image.len(), 16 + 0x8000);
    assert_eq!(&image[..8], b"NES\x1A\x02\x00\x00\x00");
    let vector = |at: usize| u16::from_le_bytes([image[16 + at - 0x8000], image[17 + at - 0x8000]]);
    for at in [0xFFFA, 0xFFFC, 0xFFFE] {
        let to = vector(at);
        assert!((0x8006..0x8200).contains(&to), "{at:#X} names {to:#X}");
    }
    // A wait for a frame calls the first of those routines.
    assert!(
        image.windows(3).any(|bytes| bytes == [0x20, 0x00, 0x80]),
        "the program waits for a frame"
    );
}

#[test]
fn console_has_no_streams() {
    let package = Package::new(
        "nes-streams",
        "main!(host) -> (
          host.println!(\"hello\")
          host.exit!(0)
        )",
    );
    let Ran {
        status,
        stderr: said,
        ..
    } = faun(
        &["check", "--target", "mos6502-nes"],
        &package.entry(),
        &[],
        b"",
    );
    assert_ne!(status, Some(0));
    assert!(said.contains("println!"), "{said}");
}

/// The rules of Brick breaker use nothing from the console, so the reference
/// interpreter can test them.
#[test]
fn brick_breaker_fits_cartridge() {
    let Checked { failed, count } = support::test_file(&example("bricks/game.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 16);
    let package = Package::new("nes-bricks", "main!(host) -> host.exit!(0)");
    build_cartridge(&package, &example("bricks/main.fn"));
}

#[test]
#[ignore = "plays a cartridge in Mesen"]
fn ball_follows_controller() {
    let package = Package::new("nes-ball", "main!(host) -> host.exit!(0)");
    let cartridge = build_cartridge(&package, &example("ball.fn"));
    let Played { status, said } = play_cartridge(&package, &cartridge, "ball.lua");
    assert_eq!(status, Some(0), "{said}");
}

/// The status depends on the controller, so the compiler can't compute it
/// before the program runs.
#[test]
#[ignore = "plays a cartridge in Mesen"]
fn exits_with_computed_status() {
    let package = Package::new(
        "nes-status",
        "held(True) -> 1
        held(False) -> 0
        main!(host) -> (
          host.ppu.wait_frame!()
          pad = host.pad.read!()
          squares = List.range(10 + held(pad.a())).map(|n| n * n)
          host.exit!(U8.wrap(squares.reverse().sum()))
        )",
    );
    let cartridge = build_cartridge(&package, &package.entry());
    let Played { status, said } = play_cartridge(&package, &cartridge, "status.lua");
    // The squares below ten sum to 285, which is 29 in a byte.
    assert_eq!(status, Some(29), "{said}");
}

/// The program writes to every address of its own memory through `host.bus`.
/// Those writes must be ignored, so that its list and its stack stay as they
/// were.
#[test]
#[ignore = "plays a cartridge in Mesen"]
fn bus_leaves_memory_alone() {
    let package = Package::new(
        "nes-memory",
        "held(True) -> 1
        held(False) -> 0

        wipe!(_, 0x2000) -> {}
        wipe!(bus, at) -> (
          bus.write!(at, 0xFF)
          wipe!(bus, at + 1)
        )

        main!(host) -> (
          host.ppu.wait_frame!()
          pad = host.pad.read!()
          squares = List.range(10 + held(pad.a())).map(|n| n * n)
          wipe!(host.bus, 0)
          host.exit!(U8.wrap(squares.reverse().sum()))
        )",
    );
    let cartridge = build_cartridge(&package, &package.entry());
    let Played { status, said } = play_cartridge(&package, &cartridge, "status.lua");
    assert_eq!(status, Some(29), "{said}");
}

#[test]
#[ignore = "plays a cartridge in Mesen"]
fn brick_breaker_full_speed() {
    let package = Package::new("nes-bricks-played", "main!(host) -> host.exit!(0)");
    let cartridge = build_cartridge(&package, &example("bricks/main.fn"));
    let Played { status, said } = play_cartridge(&package, &cartridge, "bricks.lua");
    assert_eq!(status, Some(0), "{said}");
}

/// The cycles of each kernel, without the cycles of a cartridge that only
/// starts. The README of the kernels compares them with `NESFab`.
///
/// Each answer is exact. The cycle count is an upper bound.
const KERNELS: [Kernel; 8] = [
    kernel("array", 128, 851_777),
    kernel("band", 160, 793_485),
    kernel("count", 32, 1_013_492),
    kernel("find", 172, 736_887),
    kernel("glide", 4, 183_881),
    kernel("move", 83, 310_152),
    kernel("rand", 90, 420_969),
    kernel("touch", 16, 128_422),
];

#[derive(Debug, PartialEq, Eq)]
struct Kernel {
    name: &'static str,
    answer: u8,
    cycles: u64,
}

const fn kernel(name: &'static str, answer: u8, cycles: u64) -> Kernel {
    Kernel {
        name,
        answer,
        cycles,
    }
}

#[test]
#[ignore = "plays a cartridge in Mesen"]
fn kernel_cycles_fit_budgets() {
    let package = Package::new("nes-kernels", "main!(host) -> host.exit!(0)");
    let run = |name: &str| -> (u8, u64) {
        let cartridge = build_cartridge(&package, &example(&format!("kernels/{name}.fn")));
        let Played { status, said } = play_cartridge(&package, &cartridge, "cycles.lua");
        assert_eq!(status, Some(0), "{name}: {said}");
        let mut fields = said
            .lines()
            .find_map(|line| line.strip_prefix("cycles "))
            .unwrap_or_else(|| panic!("{name} said {said}"))
            .split(" answer ");
        let mut number = || {
            fields
                .next()
                .and_then(|text| text.trim().parse::<u64>().ok())
        };
        let (cycles, result) = (number().unwrap(), number().unwrap());
        (u8::try_from(result).unwrap(), cycles)
    };
    let (_, start) = run("base");
    for &Kernel {
        name,
        answer,
        cycles,
    } in &KERNELS
    {
        let (result, total) = run(name);
        assert_eq!(result, answer, "{name}");
        let used = total.saturating_sub(start);
        println!("FAUN\tnes\t{name}\tcycles\t{used}");
        if std::env::var_os("FAUN_COMPARE").is_none() {
            assert!(used <= cycles, "{name}: {used} cycles, limit {cycles}");
        }
    }
}
