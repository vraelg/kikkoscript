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

      perSystem = forAllSystems ({ pkgs, ... }:
        let
          fs = pkgs.lib.fileset;
          isLinux = pkgs.stdenv.hostPlatform.isLinux;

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

          kikkoscriptSrc = fs.toSource {
            root = ./.;
            fileset = fs.unions [
              ./Cargo.toml
              ./crates/kikkoscript
              ./crates/kikkoscript-common
              ./crates/kikkoscript-derive
            ];
          };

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

          verifyStaticPie = binExpr: ''
            bin=${binExpr}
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

          kikkoscript-static = pkgs.pkgsStatic.rustPlatform.buildRustPackage {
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

            # Cargo already strips symbols (`strip = true` in release profile);
            # skip fixup strip/patchelf and verify static-PIE invariants after
            # fixupPhase so no post-install hook can mutate `$out/bin/kk`.
            dontStrip = true;
            dontPatchELF = true;

            postFixup = verifyStaticPie ''"$out/bin/kk"'';

            meta = {
              description = "Static-PIE musl build of the KikkoScript kk CLI";
              homepage = "https://github.com/vraelg/kikkoscript";
              license = pkgs.lib.licenses.mit;
              mainProgram = "kk";
            };
          };

          mkKikkoScriptBin =
            { name
            , src
            , bin ? null
            , entry ? (if bin != null then "." else "src/main.kk")
            , binName ? name
            , emitRust ? false
            , static ? isLinux
            , trustManifestCaps ? false
            , buildFlags ? [ ]
            , version ? "0.1.0"
            , meta ? { }
            }:
            assert pkgs.lib.assertMsg
              (bin == null || (builtins.isString bin && bin != ""))
              "mkKikkoScriptBin: bin must be null or a non-empty string (got ${builtins.toJSON bin})";
            assert pkgs.lib.assertMsg
              (binName != "" && binName != "." && binName != ".." && !(pkgs.lib.hasInfix "/" binName))
              "mkKikkoScriptBin: binName must be a single non-empty filename without '/' (got ${builtins.toJSON binName})";
            assert pkgs.lib.assertMsg
              (builtins.isBool trustManifestCaps)
              "mkKikkoScriptBin: trustManifestCaps must be a boolean (got ${builtins.toJSON trustManifestCaps})";
            let
              useStatic = static && isLinux;
              kkPkg = if useStatic then kikkoscript-static else kikkoscript;
              allBuildFlags =
                (pkgs.lib.optionals (bin != null) [ "--bin" bin ])
                ++ (pkgs.lib.optionals trustManifestCaps [ "--trust-manifest-caps" ])
                ++ buildFlags;
              escapedFlags = pkgs.lib.escapeShellArgs allBuildFlags;
              escapedEntry = pkgs.lib.escapeShellArg entry;
              escapedBinName = pkgs.lib.escapeShellArg binName;
            in
            if emitRust then
              let
                mkDrv = if useStatic then pkgs.stdenvNoCC.mkDerivation else pkgs.stdenv.mkDerivation;
                cargoBin =
                  if useStatic then
                    "${pkgs.pkgsStatic.buildPackages.cargo}/bin/cargo"
                  else
                    "${pkgs.cargo}/bin/cargo";
                rustcBin =
                  if useStatic then
                    "${pkgs.pkgsStatic.buildPackages.rustc}/bin/rustc"
                  else
                    "${pkgs.rustc}/bin/rustc";
              in
              mkDrv ({
                pname = name;
                inherit version src;

                nativeBuildInputs =
                  if useStatic then
                    [
                      pkgs.pkgsStatic.buildPackages.rustc
                      pkgs.pkgsStatic.buildPackages.cargo
                      pkgs.binutils
                    ]
                  else
                    [
                      pkgs.rustc
                      pkgs.cargo
                    ];

                buildPhase = ''
                  runHook preBuild
                  export HOME="$TMPDIR/home"
                  mkdir -p "$HOME" "$TMPDIR/rust-app/src"

                  "${kkPkg}/bin/kk" build --no-cache --emit-rust ${escapedFlags} -o "$TMPDIR/rust-app/src/main.rs" -- ${escapedEntry}

                  cat > "$TMPDIR/rust-app/Cargo.toml" <<'EOF'
                  [workspace]

                  [package]
                  name = "kikkoscript-emitted-app"
                  version = "0.1.0"
                  edition = "2021"

                  [[bin]]
                  name = "kk-app"
                  path = "src/main.rs"

                  [dependencies]
                  kikkoscript = { path = ${builtins.toJSON "${kikkoscriptSrc}/crates/kikkoscript"}, default-features = false, features = ["std"] }

                  [profile.release]
                  lto = "fat"
                  codegen-units = 1
                  strip = "symbols"
                  panic = "abort"
                  EOF

                  export RUSTC="${rustcBin}"
                  ${if useStatic then ''
                    sysroot="$("${rustcBin}" --print sysroot)"
                    export CARGO_BUILD_TARGET="${staticTarget}"
                    export RUSTFLAGS="-C relocation-model=pic -C target-feature=+crt-static -C link-self-contained=no -C linker=${staticPieLinker} -L native=$sysroot/lib/rustlib/${staticTarget}/lib/self-contained -C link-arg=-static-pie -C link-arg=-Wl,-z,relro,-z,now -C link-arg=-Wl,-z,noexecstack --remap-path-prefix=${kikkoscriptSrc}=/kikkoscript --remap-path-prefix=$sysroot=/rustc --remap-path-prefix=$TMPDIR=/build"
                    "${cargoBin}" build --manifest-path "$TMPDIR/rust-app/Cargo.toml" --release --offline --target "${staticTarget}"
                  '' else ''
                    "${cargoBin}" build --manifest-path "$TMPDIR/rust-app/Cargo.toml" --release --offline
                  ''}
                  runHook postBuild
                '';

                installPhase = ''
                  runHook preInstall
                  mkdir -p "$out/bin"
                  ${if useStatic then ''
                    install -m 0755 "$TMPDIR/rust-app/target/${staticTarget}/release/kk-app" "$out/bin/"${escapedBinName}
                  '' else ''
                    install -m 0755 "$TMPDIR/rust-app/target/release/kk-app" "$out/bin/"${escapedBinName}
                  ''}
                  runHook postInstall
                '';

                postFixup = pkgs.lib.optionalString useStatic (
                  verifyStaticPie ''"$out/bin/"${escapedBinName}''
                );

                meta = {
                  mainProgram = binName;
                } // meta;
              } // pkgs.lib.optionalAttrs useStatic {
                # Cargo already strips symbols (`strip = "symbols"` in release
                # profile); skip fixup strip/patchelf so static-PIE ELF headers
                # stay untouched through `postFixup` verification.
                dontStrip = true;
                dontPatchELF = true;
                allowedReferences = [ ];
              })
            else
              pkgs.stdenvNoCC.mkDerivation ({
                pname = name;
                inherit version src;

                # Preserve the appended KKBEXEC2 trailer after the ELF image;
                # stripping or running patchelf would truncate or invalidate its
                # authenticated SHA-256 footer.
                dontStrip = true;
                dontPatchELF = true;

                buildPhase = ''
                  runHook preBuild
                  export HOME="$TMPDIR/home"
                  mkdir -p "$HOME" "$TMPDIR/out"
                  "${kkPkg}/bin/kk" build --no-cache ${escapedFlags} -o "$TMPDIR/out/"${escapedBinName} -- ${escapedEntry}
                  runHook postBuild
                '';

                installPhase = ''
                  runHook preInstall
                  mkdir -p "$out/bin"
                  cp "$TMPDIR/out/"${escapedBinName} "$out/bin/"${escapedBinName}
                  chmod 0755 "$out/bin/"${escapedBinName}
                  runHook postInstall
                '';

                meta = {
                  mainProgram = binName;
                } // meta;
              } // pkgs.lib.optionalAttrs useStatic {
                allowedReferences = [ ];
              });
        in
        {
          packages = {
            default = kikkoscript;
            inherit kikkoscript;
          }
          // pkgs.lib.optionalAttrs isLinux {
            inherit kikkoscript-static;
          };

          devShells = {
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
          };

          checks = {
            build = kikkoscript;
          }
          // pkgs.lib.optionalAttrs isLinux {
            static = kikkoscript-static;
          };

          lib = {
            inherit mkKikkoScriptBin;
          };
        });
    in
    {
      packages = forAllSystems ({ system, ... }: perSystem.${system}.packages);
      devShells = forAllSystems ({ system, ... }: perSystem.${system}.devShells);
      checks = forAllSystems ({ system, ... }: perSystem.${system}.checks);
      lib = forAllSystems ({ system, ... }: perSystem.${system}.lib);
    };
}
