{
  inputs.nixpkgs.url = "github:nixos/nixpkgs/nixos-26.05";

  outputs =
    { self, nixpkgs }:
    let
      supportedSystems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs supportedSystems;
      # The command is one crate of several, and its manifest is the one
      # place it is named. The version is the workspace's, being every
      # crate's.
      cargoToml = builtins.fromTOML (builtins.readFile ./crates/cli/Cargo.toml);
      workspace = builtins.fromTOML (builtins.readFile ./Cargo.toml);
      # What the tests run beside the compiler: the backends' programs on
      # wasmtime and cc65's sim65, and gzip, which the flate tests read
      # their output back with. The dev shell has them for `just test`, and
      # the package's check for `cargo test`; each shell brings its own
      # Python, which the tests read back with too.
      testTools =
        pkgs: with pkgs; [
          wasmtime
          cc65
          gzip
        ];
      # Unicorn is the processor the armv6m-mkr1010 tests run images on.
      testPython = pkgs: pkgs.python3.withPackages (python: [ python.unicorn ]);
    in
    {
      packages = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.rustPlatform.buildRustPackage {
            pname = cargoToml.package.name;
            version = workspace.workspace.package.version;
            src = ./.;
            cargoLock.lockFile = ./Cargo.lock;
            # The tests as `just test` and CI run them: every crate's, each
            # in a process of its own under nextest, then the doc tests
            # nextest skips. Under `cargo test` a test could start a program while
            # another thread still held a fresh image open to write it, and
            # the program be refused as busy.
            useNextest = true;
            cargoTestFlags = [
              "--workspace"
              "--no-fail-fast"
            ];
            nativeCheckInputs = testTools pkgs ++ [ (testPython pkgs) ];
            # wasmtime keeps a cache under the home, which the sandbox has
            # none of.
            preCheck = ''
              export HOME=$(mktemp -d)
            '';
            postCheck =
              let
                flags = "--offline --profile release --target ${pkgs.stdenv.hostPlatform.rust.rustcTargetSpec}";
              in
              ''
                cargo test ${flags} --workspace --doc -j $NIX_BUILD_CORES
              '';
            meta = {
              mainProgram = "faun";
            };
          };
          # The parser as an editor loads it, at `parser`, with its queries.
          tree-sitter-faun = pkgs.tree-sitter.buildGrammar {
            language = "faun";
            version = workspace.workspace.package.version;
            src = ./editors/tree-sitter-faun;
          };
        }
      );

      devShells = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          # Every tool but Python, which the evaluator's shell takes with a
          # library the default one has no use for.
          tools =
            with pkgs;
            [
              just
              dprint
              fd
              ripgrep
              nixfmt
              cargo
              rustc
              clippy
              rustfmt
              rust-analyzer
              # `just test` runs the tests with nextest.
              cargo-nextest
              # `just tree-sitter` generates the grammar from grammar.js,
              # which tree-sitter evaluates with node.
              tree-sitter
              nodejs
              # The benchmarks game's C pidigits does its arithmetic with GMP,
              # and the C twins of the compression workloads compress with zlib.
              gmp
              zlib
            ]
            ++ testTools pkgs;
          # cc65's sim65 saying, where `SIM65_METRICS` is set, how many cycles
          # a program took and how many bytes of memory it wrote. Only the
          # simulator is built, the rest of cc65 being the default shell's.
          sim65 = pkgs.gccStdenv.mkDerivation {
            pname = "sim65-metrics";
            inherit (pkgs.cc65) version src;
            patches = [ ./eval/sim65-metrics.patch ];
            buildPhase = "make -C src sim65";
            installPhase = "install -Dm755 bin/sim65 $out/bin/sim65";
          };
          # Clang for wasm32 WASI with its C library, and the linker clang
          # looks for by name.
          wasi = pkgs.pkgsCross.wasi32;
          wasiCc = pkgs.writeShellScript "wasi-cc" ''
            PATH=${wasi.buildPackages.llvmPackages.lld}/bin:$PATH
            exec ${wasi.stdenv.cc}/bin/wasm32-unknown-wasi-cc "$@"
          '';
        in
        {
          default = pkgs.mkShell {
            packages = tools ++ [ (testPython pkgs) ];
          };
          # What `just eval` measures with, as RATCHET.md says: kept out of
          # the default shell so that everyday work and CI need not fetch a
          # second C compiler or build an emulator.
          eval = pkgs.mkShell {
            packages = tools ++ [
              pkgs.wasm-tools
              (pkgs.python3.withPackages (python: [ python.wasmtime ]))
            ];
            # Named rather than put on the path: a cross compiler there
            # would become the shell's `CC`, and this sim65 is not the tests'.
            WASI_CC = wasiCc;
            SIM65 = "${sim65}/bin/sim65";
          };
          # What a cartridge is run in, by the tests that play one and by
          # `faun run --target mos6502-nes`: Mesen, a
          # Nintendo Entertainment System. Kept out of the default shell as
          # the evaluator's tools are, being a gigabyte to fetch.
          nes = pkgs.mkShell {
            packages = tools ++ [
              pkgs.python3
              pkgs.mesen
            ];
          };
          # Runs Windows programs, for the tests that start one and for `faun
          # run --target x86_64-windows`. The prefix is the tests' own, so
          # that they neither read nor change one a person uses.
          windows = pkgs.mkShell {
            packages = tools ++ [
              pkgs.python3
              pkgs.wine64Packages.minimal
            ];
            WINEDEBUG = "-all";
            WINEDLLOVERRIDES = "mscoree,mshtml=";
            shellHook = ''
              export WINEPREFIX=$PWD/target/wine
              unset DISPLAY WAYLAND_DISPLAY
              mkdir -p $WINEPREFIX
              wineboot --init >/dev/null 2>&1
            '';
          };
          # What writes a program to an Arduino MKR WiFi 1010.
          mkr1010 = pkgs.mkShell {
            packages = tools ++ [
              (testPython pkgs)
              pkgs.bossa
            ];
          };
        }
      );
    };
}
