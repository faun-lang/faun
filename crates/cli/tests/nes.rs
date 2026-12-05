//! The Nintendo Entertainment System target, through the real CLI: what a
//! cartridge is, and what one does when a console runs it.
//!
//! The console is Mesen, run without a window by a script that holds the
//! controller and reads the console's memory. It is not one of the tools
//! every test may ask for, being a gigabyte to fetch, so the tests that
//! play a cartridge are ignored unless asked for, in the flake's `nes`
//! shell, which has it:
//!
//! ```sh
//! nix develop .#nes --command cargo nextest run -p faun --test nes --run-ignored all
//! ```
mod support;

use std::path::{Path, PathBuf};
use std::process::Command;
use support::{Checked, Package, Ran, faun};

fn example(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../frontend/examples/nes")
        .join(name)
}

/// The cartridge `faun build` makes of `source`, written beside `package`.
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

/// What a script playing a cartridge in Mesen did.
struct Played {
    /// The status the script ended with.
    status: Option<i32>,
    /// What it printed.
    said: String,
}

/// Run `cartridge` in Mesen under the script `name`, with a controller in
/// the first port.
///
/// Mesen opens a window to be set up in the first time it runs, wherever
/// it finds no settings, so it is given a home of its own that has some.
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
        .expect("Mesen on the path, as in the flake's `nes` shell");
    Played {
        status: ran.status.code(),
        said: String::from_utf8_lossy(&ran.stdout).into_owned(),
    }
}

/// A cartridge is a sixteen-byte header and the 32 KiB the console reads,
/// whose last six bytes say where the console starts and where it goes at
/// each picture's end: both inside the cartridge's own routines, which
/// open it.
#[test]
fn a_cartridge_is_a_header_and_what_the_console_reads() {
    let package = Package::new("nes-cartridge", "main!(host) -> host.exit!(0)");
    let image = std::fs::read(build_cartridge(&package, &example("ball.fn"))).unwrap();
    assert_eq!(image.len(), 16 + 0x8000);
    assert_eq!(&image[..8], b"NES\x1A\x02\x00\x00\x00");
    let vector = |at: usize| u16::from_le_bytes([image[16 + at - 0x8000], image[17 + at - 0x8000]]);
    for at in [0xFFFA, 0xFFFC, 0xFFFE] {
        let to = vector(at);
        assert!((0x8006..0x8200).contains(&to), "{at:#X} names {to:#X}");
    }
    // A wait for a frame is a call of the first of them.
    assert!(
        image.windows(3).any(|bytes| bytes == [0x20, 0x00, 0x80]),
        "the program waits for a frame"
    );
}

/// A console has no streams, files or arguments, and a program asking for
/// one is refused where it is written.
#[test]
fn a_console_has_no_streams() {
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

/// Brick breaker's rules name nothing of the console, so they are checked
/// on the reference interpreter like any other program's, and the game
/// built on them fits a cartridge.
#[test]
fn brick_breaker_holds_its_rules_and_fits_a_cartridge() {
    let Checked { failed, count } = support::test_file(&example("bricks/game.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 16);
    let package = Package::new("nes-bricks", "main!(host) -> host.exit!(0)");
    build_cartridge(&package, &example("bricks/main.fn"));
}

#[test]
#[ignore = "plays a cartridge in Mesen, which the flake's `nes` shell has"]
fn the_ball_follows_the_controller() {
    let package = Package::new("nes-ball", "main!(host) -> host.exit!(0)");
    let cartridge = build_cartridge(&package, &example("ball.fn"));
    let Played { status, said } = play_cartridge(&package, &cartridge, "ball.lua");
    assert_eq!(status, Some(0), "{said}");
}

/// What a program works out on the console's two kilobytes, a heap and
/// lists among it, is what it works out anywhere: a status only the
/// controller decides, so nothing is known of it before the program runs.
#[test]
#[ignore = "plays a cartridge in Mesen, which the flake's `nes` shell has"]
fn a_program_ends_with_the_status_it_worked_out() {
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

#[test]
#[ignore = "plays a cartridge in Mesen, which the flake's `nes` shell has"]
fn brick_breaker_breaks_bricks_at_full_speed() {
    let package = Package::new("nes-bricks-played", "main!(host) -> host.exit!(0)");
    let cartridge = build_cartridge(&package, &example("bricks/main.fn"));
    let Played { status, said } = play_cartridge(&package, &cartridge, "bricks.lua");
    assert_eq!(status, Some(0), "{said}");
}

/// What each kernel beside `NESFab` answers, and the cycles it takes to,
/// less those of a cartridge that only starts: see the kernels' README.
///
/// The cycles are what the code generator writes for a loop, counted, so
/// a change to it shows here as the kernels it sped and the ones it
/// slowed, and is recorded by writing the new counts down.
const KERNELS: [Kernel; 8] = [
    kernel("array", 128, 876_266),
    kernel("band", 160, 793_541),
    kernel("count", 32, 1_013_510),
    kernel("find", 172, 751_978),
    kernel("glide", 4, 355_345),
    kernel("move", 83, 389_449),
    kernel("rand", 90, 421_002),
    kernel("touch", 16, 411_067),
];

/// A kernel, what it answers, and the cycles it takes to.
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
#[ignore = "plays a cartridge in Mesen, which the flake's `nes` shell has"]
fn the_kernels_take_the_cycles_recorded() {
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
    let measured: Vec<Kernel> = KERNELS
        .iter()
        .map(|&Kernel { name, .. }| {
            let (answer, cycles) = run(name);
            kernel(name, answer, cycles - start)
        })
        .collect();
    assert_eq!(measured, KERNELS, "(kernel, answer, cycles)");
}
