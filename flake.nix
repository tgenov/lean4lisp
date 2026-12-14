{
  description = "Lean4Lisp: an independent Lean 4 kernel in Common Lisp";

  # Reproducible development environment.  The only build dependency is
  # SBCL (which bundles ASDF and UIOP).  ripgrep and fd are used by scripts.
  # Status: not verified on the main development machine (Nix not installed
  # there); the CI job "nix" verifies it.  See ARCHITECTURE.md ADR-014.

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-24.11";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in {
      devShells = forAll (pkgs: {
        default = pkgs.mkShell {
          packages = [ pkgs.sbcl pkgs.gnumake pkgs.gcc pkgs.python3 pkgs.ripgrep pkgs.fd ];
        };
      });

      checks = forAll (pkgs: {
        test = pkgs.runCommand "lean4lisp-test" {
          nativeBuildInputs = [ pkgs.sbcl pkgs.gnumake pkgs.python3 pkgs.ripgrep pkgs.fd ];
        } ''
          cp -r ${self} src && chmod -R u+w src && cd src
          export HOME=$TMPDIR XDG_CACHE_HOME=$TMPDIR/cache
          make test
          touch $out
        '';
      });
    };
}
