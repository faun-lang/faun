{
  inputs.nixpkgs.url = "github:nixos/nixpkgs/nixos-26.05";
  # The benchmarks game programs the ratchet measures and the tests build,
  # with their C twins, and the programs the site shows and the history
  # counts: `nix flake update benchmarks` moves to the newest.
  inputs.benchmarks = {
    url = "github:faun-lang/benchmarks";
    flake = false;
  };

  outputs =
    {
      self,
      nixpkgs,
      benchmarks,
    }:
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
      # Shared by the package checks and the full test shell.
      testTools =
        pkgs: with pkgs; [
          wasmtime
          cc65
          gzip
        ];
      # Unicorn is the processor the armv6m-mkr1010 tests run images on.
      testPython = pkgs: pkgs.python3.withPackages (python: [ python.unicorn ]);
      # The libraries the programs the tests build depend on by URL, in
      # examples/ and in faun-lang/benchmarks: the sandbox the package's tests
      # run in has no network, so each bundle is fetched here and unpacked
      # where the compiler's cache keeps it, named by the hash its URL ends
      # in. A program that moves to another release needs its bundle here.
      bundles = [
        {
          url = "https://github.com/faun-lang/json/releases/download/v0.1.0/GECTUpMRkmX7P1X8jYC6sZ8ani1RnUGYkx8KT1QjouAo.tar.zst";
          hash = "sha256-Tk+5dnKBdtsL4t0hHWNcAZZAEsq04UkN+bJ8TtAmfE8=";
        }
        {
          url = "https://github.com/faun-lang/json/releases/download/v0.2.4/EqR1q3Ld8vgSjuEt2YhBTwQpfsNp8AGfh4MmoHpXFwyV.tar.zst";
          hash = "sha256-RCKVtWBnMCMsNFTpc5BWDjNuoiT6ATvwyX5KSiXNyqU=";
        }
        {
          url = "https://github.com/faun-lang/md5/releases/download/v0.1.0/9xLpXe5MwH6eanqwbFmBw7V9FTQQo63h731WfxSmztvd.tar.zst";
          hash = "sha256-AwgJG3qrtiXvOePambthFogZM/6HqxqJvOQ25/rEsAU=";
        }
        {
          url = "https://github.com/faun-lang/sha256/releases/download/v0.1.0/41n8XomV6vZvoPxLWEq33W6cQm2iSNGNYVLHVUCUBwT4.tar.zst";
          hash = "sha256-aZR9WuAdaM6ZgWS0V4t83XPO5aHGpWUdDNAxUJdF5GE=";
        }
      ];
      unpackBundles =
        pkgs:
        nixpkgs.lib.concatMapStrings (
          bundle:
          let
            directory = "$FAUN_CACHE/packages/${nixpkgs.lib.removeSuffix ".tar.zst" (baseNameOf bundle.url)}";
          in
          ''
            mkdir -p "${directory}"
            tar --zstd -xf ${pkgs.fetchurl bundle} -C "${directory}"
          ''
        ) bundles;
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
            FAUN_BENCHMARKS = benchmarks;
            cargoTestFlags = [
              "--workspace"
              "--no-fail-fast"
            ];
            nativeCheckInputs = testTools pkgs ++ [
              (testPython pkgs)
              pkgs.zstd
            ];
            # wasmtime keeps a cache under the home, which the sandbox has
            # none of.
            preCheck = ''
              export HOME=$(mktemp -d)
              export FAUN_CACHE=$(mktemp -d)
            ''
            + unpackBundles pkgs;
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
          tools = with pkgs; [
            just
            cargo
            rustc
            clippy
            rustfmt
            rust-analyzer
            dprint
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
            packages = tools ++ [ pkgs.python3 ];
            FAUN_BENCHMARKS = benchmarks;
          };
          test = pkgs.mkShell {
            packages =
              tests
              ++ testTools pkgs
              ++ [
                (testPython pkgs)
                pkgs.tree-sitter
                pkgs.nodejs
                pkgs.fd
              ];
            FAUN_BENCHMARKS = benchmarks;
          };
          # What `just eval::compare` measures with, as RATCHET.md says: kept out of
          # the default shell so that everyday work and CI need not fetch a
          # second C compiler or build an emulator.
          eval = pkgs.mkShell {
            packages =
              tools
              ++ testTools pkgs
              ++ [
                pkgs.gmp
                pkgs.zlib
                pkgs.wasm-tools
                (pkgs.python3.withPackages (python: [ python.wasmtime ]))
              ];
            # Named rather than put on the path: a cross compiler there
            # would become the shell's `CC`, and this sim65 is not the tests'.
            WASI_CC = wasiCc;
            SIM65 = "${sim65}/bin/sim65";
            FAUN_BENCHMARKS = benchmarks;
          };
          # What builds the site, and counts a compiler for its history: Zola,
          # Python with tree-sitter and Faun's grammar to colour Faun, and
          # Valgrind to count instructions.
          site = pkgs.mkShell {
            packages = tools ++ [
              (pkgs.python3.withPackages (python: [ python.tree-sitter ]))
              pkgs.zola
              pkgs.valgrind
            ];
            GRAMMARS = pkgs.linkFarm "grammars" {
              faun = self.packages.${system}.tree-sitter-faun;
            };
            FAUN_BENCHMARKS = benchmarks;
            # The benchmarks' C tool that measures memory is built as they
            # build it.
            hardeningDisable = [ "all" ];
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
          # Runs Windows programs, for the tests that start one and for `faun
          # run --target x86_64-windows`. The prefix is the tests' own, so
          # that they neither read nor change one a person uses.
          windows = pkgs.mkShell {
            packages = tests ++ [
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
