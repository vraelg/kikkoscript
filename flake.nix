{
  description = "KikkoScript — a small, extensible functional scripting language embedded in Rust";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [
        "aarch64-linux"
        "x86_64-linux"
        "aarch64-darwin"
        "x86_64-darwin"
      ];

      forAllSystems = f:
        nixpkgs.lib.genAttrs systems (system:
          f {
            inherit system;
            pkgs = nixpkgs.legacyPackages.${system};
          });
    in
    {
      packages = forAllSystems ({ pkgs, ... }:
        let
          fs = pkgs.lib.fileset;
          src = fs.toSource {
            root = ./.;
            fileset = fs.unions [
              ./ARCHITECTURE.md
              ./Cargo.toml
              ./Cargo.lock
              ./README.md
              ./SECURITY.md
              ./TODO.md
              ./crates
              ./docs
              ./editors
              ./examples
            ];
          };

          kikkoscript = pkgs.rustPlatform.buildRustPackage {
            pname = "kikkoscript";
            version = "0.1.0";
            inherit src;

            cargoLock = {
              lockFile = ./Cargo.lock;
            };

            nativeCheckInputs = [ pkgs.git pkgs.clippy ];

            cargoBuildFlags = [ "-p" "kikkoscript-cli" ];
            # Run workspace tests in debug profile (enabling overflow/debug assertions
            # across consolidated integration binaries; `buildPhase` still builds the
            # `lto = "fat"` stripped release `kk` binary).
            checkType = "debug";
            cargoTestFlags = [ "--workspace" ];

            postCheck = ''
              RUSTFLAGS="-D warnings" cargo clippy --offline --workspace --all-targets -- -D warnings
              RUSTFLAGS="-D warnings" cargo test --offline -p kikkoscript-common --no-default-features --lib
              RUSTFLAGS="-D warnings" cargo test --offline -p kikkoscript --no-default-features --lib
              RUSTFLAGS="-D warnings" cargo check --offline --benches -p kikkoscript
            '';

            meta = {
              description = "A small, extensible functional scripting language embedded in Rust";
              homepage = "https://github.com/vraelg/kikkoscript";
              license = pkgs.lib.licenses.mit;
              mainProgram = "kk";
            };
          };

          kikkoscript-static = pkgs.pkgsStatic.rustPlatform.buildRustPackage {
            pname = "kikkoscript-static";
            version = "0.1.0";
            inherit src;

            cargoLock = {
              lockFile = ./Cargo.lock;
            };

            cargoBuildFlags = [ "-p" "kikkoscript-cli" ];
            doCheck = false;

            meta = {
              description = "Static-PIE musl build of the KikkoScript kk CLI";
              homepage = "https://github.com/vraelg/kikkoscript";
              license = pkgs.lib.licenses.mit;
              mainProgram = "kk";
            };
          };
        in
        {
          default = kikkoscript;
          inherit kikkoscript;
        }
        // pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
          inherit kikkoscript-static;
        });

      devShells = forAllSystems ({ pkgs, ... }: {
        default = pkgs.mkShell {
          packages = with pkgs; [
            rustc
            cargo
            clippy
            rustfmt
            rust-analyzer
          ];

          RUST_SRC_PATH = "${pkgs.rustPlatform.rustLibSrc}";
        };
      });

      checks = forAllSystems ({ pkgs, system }: {
        build = self.packages.${system}.default;
      });
    };
}
