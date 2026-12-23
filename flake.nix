{
  inputs.nixpkgs.url = "github:nixos/nixpkgs/nixos-26.11";

  outputs =
    { nixpkgs, ... }:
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
      cargoToml = builtins.fromTOML (builtins.readFile ./src/cli/Cargo.toml);
      workspace = builtins.fromTOML (builtins.readFile ./Cargo.toml);
      # Shared by the package checks and the full test shell.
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
            # zstd-sys links the system's zstd, which it finds by pkg-config.
            nativeBuildInputs = [ pkgs.pkg-config ];
            buildInputs = [ pkgs.zstd ];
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
          # The compiler that faun-lang.org/play downloads. It is compressed
          # here, because not every server compresses WebAssembly.
          playground = pkgs.rustPlatform.buildRustPackage {
            pname = "faun-playground";
            version = workspace.workspace.package.version;
            src = ./.;
            cargoLock.lockFile = ./Cargo.lock;
            nativeBuildInputs = [ pkgs.lld ];
            buildPhase = ''
              cargo build --offline --profile playground -p faun-playground \
                --target wasm32-unknown-unknown -j $NIX_BUILD_CORES
            '';
            installPhase = ''
              gzip -9 --no-name -c target/wasm32-unknown-unknown/playground/faun_playground.wasm > $out
            '';
            doCheck = false;
          };
        }
      );

      devShells = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          tools = with pkgs; [
            just
            cargo
            rustc
            clippy
            rustfmt
            rust-analyzer
            nixfmt
          ];
          tests = tools ++ [ pkgs.cargo-nextest ];
          # cc65's sim65 saying, where `SIM65_METRICS` is set, how many cycles
          # a program took and how many bytes of memory it wrote. Only the
          # simulator is built, the regular cc65 supplies the other tools.
          sim65 = pkgs.gccStdenv.mkDerivation {
            pname = "sim65-metrics";
            inherit (pkgs.cc65) version src;
            patches = [ ./eval/sim65-metrics.patch ];
            buildPhase = "make -C src sim65";
            installPhase = "install -Dm755 bin/sim65 $out/bin/sim65";
          };
        in
        {
          default = pkgs.mkShell {
            packages = tools ++ [ pkgs.python3 ];
          };
          test = pkgs.mkShell {
            packages = tests ++ testTools pkgs ++ [ (testPython pkgs) ];
          };
          # What `just compare` measures with, kept out of the default shell so
          # that everyday work and CI need not build an emulator.
          eval = pkgs.mkShell {
            packages =
              tools
              ++ testTools pkgs
              ++ [
                (pkgs.python3.withPackages (python: [ python.wasmtime ]))
              ];
            # Named rather than put on the path: this sim65 is not the tests'.
            SIM65 = "${sim65}/bin/sim65";
          };
          # What a cartridge is run in, by the tests that play one and by
          # `faun run --target mos6502-nes`: Mesen, a
          # Nintendo Entertainment System. Kept out of the default shell as
          # the evaluator's tools are, being a gigabyte to fetch.
          nes = pkgs.mkShell {
            packages = tests ++ [
              pkgs.python3
              pkgs.mesen
            ];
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
