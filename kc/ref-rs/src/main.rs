#![forbid(unsafe_code)]
//! kc/ref-rs: Minimal, zero-unsafe, zero-dependency, Aeneas-friendly Rust
//! reference interpreter for the KC kernel calculus (IP-8 Stage 1 / OP-5).
//!
//! Factored into:
//!   - `cek_core`: pure flat `Vec`-indexed arena (`Val`, `ConNode`, `EnvCell`,
//!     `BigInt`), S-1 hash-consing, S-2 memoization, and explicit-stack `run_cek`
//!     (zero `Rc`, zero `Box`, zero `HashMap`, zero closures/traits — 1-to-1
//!     with `meta/proofs/O_INT_1_Rust.lean`).
//!   - `io_cli`: S-expression reader, desugaring, static checker / de Bruijn
//!     lowering, RFC 8259 JSON parser, and CLI driver.

pub mod cek_core;
pub mod io_cli;

fn main() {
    let code = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(io_cli::cli_main)
        .map(|h| h.join().unwrap_or(1))
        .unwrap_or_else(|_| io_cli::cli_main());
    std::process::exit(code);
}
