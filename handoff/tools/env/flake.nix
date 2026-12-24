{
  inputs.nixpkgs.url = "github:nixos/nixpkgs/nixos-26.11";
  outputs = { nixpkgs, ... }:
    let pkgs = nixpkgs.legacyPackages.x86_64-linux; in {
      devShells.x86_64-linux.default = pkgs.mkShell {
        packages = with pkgs; [
          just cargo rustc clippy rustfmt cargo-nextest
          wasmtime cc65 gzip mesen
          (python3.withPackages (p: [ p.unicorn p.wasmtime ]))
        ];
      };
      devShells.x86_64-linux.rustup = pkgs.mkShellNoCC {
        packages = with pkgs; [ just rustup gcc ];
      };
    };
}
