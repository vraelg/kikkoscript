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
              ./fuzz
            ];
          };

          kikkoscript = pkgs.rustPlatform.buildRustPackage {
            pname = "kikkoscript";
            version = "0.1.0";
            inherit src;

            cargoLock = {
              lockFile = ./Cargo.lock;
            };

            nativeCheckInputs = [ pkgs.git pkgs.clippy pkgs.python3 ];

            cargoBuildFlags = [ "-p" "kikkoscript-cli" ];
            # Run workspace tests in debug profile (enabling overflow/debug assertions
            # across consolidated integration binaries; `buildPhase` still builds the
            # `lto = "fat"` stripped release `kk` binary).
            checkType = "debug";
            cargoTestFlags = [ "--workspace" ];

            preCheck = ''
              export HOME="$TMPDIR/home"
              mkdir -p "$HOME"
            '';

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

          kikkoscript-static =
            let
              staticTarget = pkgs.pkgsStatic.stdenv.hostPlatform.rust.rustcTargetSpec;
              staticPieLinker = pkgs.writeShellScript "musl-static-pie-cc" ''
                set -eu
                # Prevent pkgsStatic's default `-static` in `NIX_CFLAGS_LINK`
                # from overriding `-static-pie` (which causes gcc to link
                # non-PIE `crt1.o` into a PIE binary and segfault at startup).
                unset NIX_CFLAGS_LINK
                filtered=()
                for arg in "$@"; do
                  case "$arg" in
                    -static|-no-pie) ;;
                    *) filtered+=("$arg") ;;
                  esac
                done
                exec "${pkgs.pkgsStatic.stdenv.cc}/bin/${pkgs.pkgsStatic.stdenv.cc.targetPrefix}cc" "''${filtered[@]}"
              '';
            in
            pkgs.pkgsStatic.rustPlatform.buildRustPackage {
              pname = "kikkoscript-static";
              version = "0.1.0";
              inherit src;

              cargoLock = {
                lockFile = ./Cargo.lock;
              };

              nativeBuildInputs = [ pkgs.binutils ];
              nativeCheckInputs = [ pkgs.git pkgs.python3 ];

              # Enforce true static-PIE musl linkage (full RELRO, BIND_NOW,
              # non-executable stack) across both x86_64-unknown-linux-musl and
              # aarch64-unknown-linux-musl by letting musl-cc supply rcrt1.o
              # while preserving Rust's bundled static libunwind.a.
              preConfigure = ''
                export RUSTFLAGS="-C relocation-model=pic -C target-feature=+crt-static -C link-self-contained=no -C linker=${staticPieLinker} -L native=$(rustc --print sysroot)/lib/rustlib/${staticTarget}/lib/self-contained -C link-arg=-static-pie -C link-arg=-Wl,-z,relro,-z,now -C link-arg=-Wl,-z,noexecstack"
              '';

              cargoBuildFlags = [ "-p" "kikkoscript-cli" ];
              checkType = "debug";
              # Debug-mode unifier/parser tests run on libtest worker threads;
              # give musl worker threads a 16 MiB stack (matching main-thread
              # headroom on Linux).
              RUST_MIN_STACK = 16777216;
              # Run all zero-dependency crate test suites against the static-PIE
              # musl toolchain (kikkoscript's proptest dev-dependency pins an
              # older getrandom/libc calling open64 removed in musl 1.2.4+; the
              # full workspace including proptest runs under `packages.default`).
              cargoTestFlags = [ "-p" "kikkoscript-common" "-p" "kikkoscript-derive" "-p" "kikkoscript-cli" ];
              doCheck = true;
              allowedReferences = [ ];

              preCheck = ''
                export HOME="$TMPDIR/home"
                mkdir -p "$HOME"
              '';

              postInstall = ''
                bin="$out/bin/kk"
                ehdr="$(readelf -W -h "$bin")"
                phdrs="$(readelf -W -l "$bin")"
                dyn="$(readelf -W -d "$bin")"

                if echo "$ehdr" | grep -Eq '^[[:space:]]*Type:[[:space:]]+DYN([[:space:]]|$)'; then
                  :
                else
                  echo "ERROR: expected static-PIE ELF Type DYN in $bin" >&2
                  echo "$ehdr" >&2
                  exit 1
                fi

                if echo "$phdrs" | grep -Eq '^[[:space:]]*INTERP[[:space:]]'; then
                  echo "ERROR: unexpected PT_INTERP program header in static binary $bin" >&2
                  echo "$phdrs" >&2
                  exit 1
                fi

                if echo "$dyn" | grep -Eq '\(NEEDED\)'; then
                  echo "ERROR: unexpected DT_NEEDED shared library dependency in static binary $bin" >&2
                  echo "$dyn" >&2
                  exit 1
                fi

                if echo "$phdrs" | grep -Eq '^[[:space:]]*GNU_RELRO[[:space:]]'; then
                  :
                else
                  echo "ERROR: missing PT_GNU_RELRO program header in $bin" >&2
                  echo "$phdrs" >&2
                  exit 1
                fi

                if echo "$dyn" | grep -Eq 'BIND_NOW|\(FLAGS_1\).*[[:space:]]NOW([[:space:]]|$)'; then
                  :
                else
                  echo "ERROR: missing BIND_NOW or FLAGS_1 NOW dynamic entry in $bin" >&2
                  echo "$dyn" >&2
                  exit 1
                fi

                if echo "$phdrs" | grep -Eq '^[[:space:]]*GNU_STACK[[:space:]].*[[:space:]]RW[[:space:]]'; then
                  :
                else
                  echo "ERROR: missing non-executable RW PT_GNU_STACK program header in $bin" >&2
                  echo "$phdrs" >&2
                  exit 1
                fi

                if echo "$phdrs" | grep -Eq '^[[:space:]]*GNU_STACK[[:space:]].*RWE'; then
                  echo "ERROR: executable RWE PT_GNU_STACK program header in $bin" >&2
                  echo "$phdrs" >&2
                  exit 1
                fi
              '';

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
