// kc/ref-rt/src/main.rs -- Rattle / Rust KC Reference Certifier.
//
// Zero `unsafe`, zero external crates, flat arena-indexed data structures.
// Written in the intersection of standard Rust 2024 and Rattle's verified Rust
// dialect (`#![dialect(Rust)]`), with optional plain-Rattle contract helpers
// (`verified_fuel.rt`) enabled under `--cfg feature="rattle_contracts"`.
//
// Implements:
//   - doc/design/calculus.md §§1-4, §10 (C-1..C-14), §11 canonical printing
//   - ADR-016 strategies S-1 (hash-consing) and S-2 (`define-memo`)
//   - Standalone certified Lean 4 NDJSON 3.1.0 export checker (`--check-export`,
//     `--certify-export`, `--no-axioms`, `--allow-axioms`, `--allow-standard-axioms`,
//     `--show NAME`, `--hashes` FIPS 180-4 SHA-256, `--strict-names`)

#[cfg(feature = "rattle_contracts")]
mod verified_fuel;

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::time::Instant;

const DEFAULT_FUEL: u64 = 10_000_000_000;
const INFO_LIMIT: usize = 2_000_000;
const MEMO_LIMIT: usize = 2_000_000;

#[inline]
fn charge_step_fuel(fuel: u64) -> Option<u64> {
    #[cfg(feature = "rattle_contracts")]
    {
        return verified_fuel::charge_fuel(fuel);
    }
    #[cfg(not(feature = "rattle_contracts"))]
    {
        if fuel == 0 { None } else { Some(fuel - 1) }
    }
}

// =====================================================================
// Arbitrary-precision signed integers (base 10^9 limbs, little-endian)
// =====================================================================

const BASE: u64 = 1_000_000_000;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct BigInt {
    neg: bool,
    limbs: Vec<u32>, // empty == 0 (with neg = false)
}

impl BigInt {
    fn zero() -> Self {
        BigInt { neg: false, limbs: Vec::new() }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag: u64 = if v == i64::MIN {
            (i64::MAX as u64) + 1
        } else if neg {
            (-v) as u64
        } else {
            v as u64
        };
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % BASE) as u32);
            mag /= BASE;
        }
        BigInt { neg, limbs }
    }

    fn to_i64(&self) -> Option<i64> {
        if self.limbs.is_empty() {
            return Some(0);
        }
        if self.limbs.len() > 3 {
            return None;
        }
        let mut acc: u128 = 0;
        for &d in self.limbs.iter().rev() {
            acc = acc * (BASE as u128) + (d as u128);
        }
        if self.neg {
            let lim = (i64::MAX as u128) + 1;
            if acc > lim {
                None
            } else if acc == lim {
                Some(i64::MIN)
            } else {
                Some(-(acc as i64))
            }
        } else if acc <= (i64::MAX as u128) {
            Some(acc as i64)
        } else {
            None
        }
    }

    fn parse_dec(s: &str) -> Result<Self, String> {
        let bytes = s.as_bytes();
        if bytes.is_empty() {
            return Err("empty integer".to_string());
        }
        let (neg, start) = if bytes[0] == b'-' { (true, 1) } else { (false, 0) };
        if start >= bytes.len() {
            return Err(format!("bad token {}", s));
        }
        for &b in &bytes[start..] {
            if !b.is_ascii_digit() {
                return Err(format!("bad token {}", s));
            }
        }
        let digits = &s[start..];
        let mut limbs = Vec::new();
        let mut end = digits.len();
        while end > 0 {
            let beg = if end > 9 { end - 9 } else { 0 };
            let chunk: u32 = digits[beg..end].parse::<u32>().unwrap_or(0);
            limbs.push(chunk);
            end = beg;
        }
        let mut r = BigInt { neg, limbs };
        r.trim();
        Ok(r)
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn to_dec_string(&self) -> String {
        if self.limbs.is_empty() {
            return "0".to_string();
        }
        let mut out = String::new();
        if self.neg {
            out.push('-');
        }
        let n = self.limbs.len();
        out.push_str(&self.limbs[n - 1].to_string());
        for i in (0..n - 1).rev() {
            let s = self.limbs[i].to_string();
            for _ in 0..(9 - s.len()) {
                out.push('0');
            }
            out.push_str(&s);
        }
        out
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> std::cmp::Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        std::cmp::Ordering::Equal
    }

    fn cmp_val(&self, other: &Self) -> std::cmp::Ordering {
        if self.neg != other.neg {
            return if self.neg {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            };
        }
        let ord = Self::cmp_mag(&self.limbs, &other.limbs);
        if self.neg { ord.reverse() } else { ord }
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let av = if i < a.len() { a[i] as u64 } else { 0 };
            let bv = if i < b.len() { b[i] as u64 } else { 0 };
            let s = av + bv + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    // Assumes |a| >= |b|
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = if i < b.len() { b[i] as i64 } else { 0 };
            let mut d = av - bv - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for i in 0..a.len() {
            let av = a[i] as u64;
            let mut carry: u64 = 0;
            for j in 0..b.len() {
                let cur = (out[i + j] as u64) + av * (b[j] as u64) + carry;
                out[i + j] = (cur % BASE) as u32;
                carry = cur / BASE;
            }
            let mut k = i + b.len();
            while carry > 0 {
                let cur = (out[k] as u64) + carry;
                out[k] = (cur % BASE) as u32;
                carry = cur / BASE;
                k += 1;
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_u32_mag(a: &[u32], m: u32) -> Vec<u32> {
        if a.is_empty() || m == 0 {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(a.len() + 1);
        let mut carry: u64 = 0;
        let mv = m as u64;
        for &d in a {
            let cur = (d as u64) * mv + carry;
            out.push((cur % BASE) as u32);
            carry = cur / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    // Unsigned division: returns (|a| / |b|, |a| % |b|), assumes b non-empty
    fn div_mod_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        match Self::cmp_mag(a, b) {
            std::cmp::Ordering::Less => return (Vec::new(), a.to_vec()),
            std::cmp::Ordering::Equal => return (vec![1], Vec::new()),
            std::cmp::Ordering::Greater => {}
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            for i in (0..a.len()).rev() {
                let cur = rem * BASE + (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem == 0 { Vec::new() } else { vec![rem as u32] };
            return (q, r);
        }
        // Multi-limb division using binary search per quotient limb in base 10^9
        let mut rem: Vec<u32> = Vec::new();
        let mut q = vec![0u32; a.len()];
        for i in (0..a.len()).rev() {
            if !rem.is_empty() || a[i] != 0 {
                rem.insert(0, a[i]);
            }
            if Self::cmp_mag(&rem, b) == std::cmp::Ordering::Less {
                q[i] = 0;
                continue;
            }
            // Estimate upper/lower bound for quotient digit in [1, BASE - 1]
            let bn = b.len();
            let r_hi: u128 = if rem.len() > bn {
                (rem[bn] as u128) * (BASE as u128) + (rem[bn - 1] as u128)
            } else {
                rem[bn - 1] as u128
            };
            let b_hi = b[bn - 1] as u128;
            let mut lo: u32 = (r_hi / (b_hi + 1)) as u32;
            let mut hi: u32 = ((r_hi + 1) / b_hi).min((BASE - 1) as u128) as u32;
            if lo < 1 {
                lo = 1;
            }
            if hi < lo {
                hi = lo;
            }
            let mut best = lo;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = Self::mul_u32_mag(b, mid);
                match Self::cmp_mag(&prod, &rem) {
                    std::cmp::Ordering::Less | std::cmp::Ordering::Equal => {
                        best = mid;
                        if mid == (BASE as u32) - 1 {
                            break;
                        }
                        lo = mid + 1;
                    }
                    std::cmp::Ordering::Greater => {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
            let prod = Self::mul_u32_mag(b, best);
            rem = Self::sub_mag(&rem, &prod);
            q[i] = best;
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        (q, rem)
    }

    fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.neg == other.neg {
            BigInt { neg: self.neg, limbs: Self::add_mag(&self.limbs, &other.limbs) }
        } else {
            match Self::cmp_mag(&self.limbs, &other.limbs) {
                std::cmp::Ordering::Equal => Self::zero(),
                std::cmp::Ordering::Greater => {
                    BigInt { neg: self.neg, limbs: Self::sub_mag(&self.limbs, &other.limbs) }
                }
                std::cmp::Ordering::Less => {
                    BigInt { neg: other.neg, limbs: Self::sub_mag(&other.limbs, &self.limbs) }
                }
            }
        }
    }

    fn sub(&self, other: &Self) -> Self {
        let mut neg_other = other.clone();
        if !neg_other.is_zero() {
            neg_other.neg = !neg_other.neg;
        }
        self.add(&neg_other)
    }

    fn mul(&self, other: &Self) -> Self {
        let limbs = Self::mul_mag(&self.limbs, &other.limbs);
        let neg = !limbs.is_empty() && (self.neg != other.neg);
        BigInt { neg, limbs }
    }

    // Floor division and remainder (calculus.md §3, C-7): q = floor(a / b), r = a - b * q
    fn div_mod_floor(&self, other: &Self) -> (Self, Self) {
        if self.is_zero() {
            return (Self::zero(), Self::zero());
        }
        let (q_mag, r_mag) = Self::div_mod_mag(&self.limbs, &other.limbs);
        if self.neg == other.neg {
            let mut q = BigInt { neg: false, limbs: q_mag };
            q.trim();
            let mut r = BigInt { neg: other.neg, limbs: r_mag };
            r.trim();
            (q, r)
        } else if r_mag.is_empty() {
            let mut q = BigInt { neg: true, limbs: q_mag };
            q.trim();
            (q, Self::zero())
        } else {
            let q_plus_1 = Self::add_mag(&q_mag, &[1]);
            let mut q = BigInt { neg: true, limbs: q_plus_1 };
            q.trim();
            let r_sub = Self::sub_mag(&other.limbs, &r_mag);
            let mut r = BigInt { neg: other.neg, limbs: r_sub };
            r.trim();
            (q, r)
        }
    }
}

// =====================================================================
// (a) Reader (C-1) and (b) Desugaring (§2)
// =====================================================================

#[derive(Clone, Debug)]
enum Sexp {
    Int(BigInt),
    Sym(String),
    Str(Vec<u32>),
    List(Vec<Sexp>),
}

fn is_atom_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(b, b'_' | b'!' | b'?' | b'*' | b'<' | b'>' | b'=' | b'+' | b'-')
}

fn parse_atom(tok: &str) -> Result<Sexp, String> {
    let bytes = tok.as_bytes();
    let is_int = if bytes[0] == b'-' {
        bytes.len() > 1 && bytes[1..].iter().all(|b| b.is_ascii_digit())
    } else {
        bytes.iter().all(|b| b.is_ascii_digit())
    };
    if is_int {
        return Ok(Sexp::Int(BigInt::parse_dec(tok)?));
    }
    if bytes[0].is_ascii_digit()
        || ((bytes[0] == b'+' || bytes[0] == b'-')
            && bytes.len() > 1
            && bytes[1].is_ascii_digit())
    {
        return Err(format!("KC static error: bad token {}", tok));
    }
    Ok(Sexp::Sym(tok.to_string()))
}

fn read_source(text: &str) -> Result<Vec<Sexp>, String> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut i = 0;
    let mut stack: Vec<Vec<Sexp>> = Vec::new();
    let mut top: Vec<Sexp> = Vec::new();

    while i < n {
        let b = bytes[i];
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0C) {
            i += 1;
        } else if b == b';' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
        } else if b == b'(' {
            stack.push(top);
            top = Vec::new();
            i += 1;
        } else if b == b')' {
            let Some(mut parent) = stack.pop() else {
                return Err("KC static error: unbalanced )".to_string());
            };
            parent.push(Sexp::List(top));
            top = parent;
            i += 1;
        } else if b == b'"' {
            i += 1;
            let start = i;
            let mut cps: Vec<u32> = Vec::new();
            let mut closed = false;
            while i < n {
                if bytes[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                } else if bytes[i] == b'\\' {
                    if i + 1 >= n || (bytes[i + 1] != b'"' && bytes[i + 1] != b'\\') {
                        return Err(format!("KC static error: bad escape at offset {}", start - 1));
                    }
                    cps.push(bytes[i + 1] as u32);
                    i += 2;
                } else {
                    let ch = text[i..].chars().next().unwrap();
                    cps.push(ch as u32);
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err("KC static error: unclosed string".to_string());
            }
            top.push(Sexp::Str(cps));
        } else if is_atom_byte(b) {
            let start = i;
            while i < n && is_atom_byte(bytes[i]) {
                i += 1;
            }
            top.push(parse_atom(&text[start..i])?);
        } else {
            return Err(format!("KC static error: bad character at offset {}", i));
        }
    }
    if !stack.is_empty() {
        return Err("KC static error: unbalanced (".to_string());
    }
    Ok(top)
}

fn head_sym(e: &Sexp) -> Option<&str> {
    if let Sexp::List(xs) = e {
        if let Some(Sexp::Sym(s)) = xs.first() {
            return Some(s.as_str());
        }
    }
    None
}

fn desugar(e: &Sexp) -> Result<Sexp, String> {
    match e {
        Sexp::Int(_) | Sexp::Sym(_) => Ok(e.clone()),
        Sexp::Str(cps) => {
            let mut acc = Sexp::List(vec![Sexp::Sym("Nil".to_string())]);
            for &cp in cps.iter().rev() {
                acc = Sexp::List(vec![
                    Sexp::Sym("Cons".to_string()),
                    Sexp::Int(BigInt::from_i64(cp as i64)),
                    acc,
                ]);
            }
            Ok(acc)
        }
        Sexp::List(xs) => {
            if xs.is_empty() {
                return Ok(Sexp::List(Vec::new()));
            }
            let n = xs.len() - 1;
            if let Some(h) = head_sym(e) {
                match h {
                    "if" => {
                        if n != 3 {
                            return Err("KC static error: if needs 3 arguments".to_string());
                        }
                        let m = Sexp::List(vec![
                            Sexp::Sym("match".to_string()),
                            xs[1].clone(),
                            Sexp::List(vec![Sexp::List(vec![Sexp::Sym("True".to_string())]), xs[2].clone()]),
                            Sexp::List(vec![Sexp::List(vec![Sexp::Sym("False".to_string())]), xs[3].clone()]),
                        ]);
                        return desugar(&m);
                    }
                    "and" => {
                        if n != 2 {
                            return Err("KC static error: and needs 2 arguments".to_string());
                        }
                        let m = Sexp::List(vec![
                            Sexp::Sym("if".to_string()),
                            xs[1].clone(),
                            xs[2].clone(),
                            Sexp::List(vec![Sexp::Sym("False".to_string())]),
                        ]);
                        return desugar(&m);
                    }
                    "or" => {
                        if n != 2 {
                            return Err("KC static error: or needs 2 arguments".to_string());
                        }
                        let m = Sexp::List(vec![
                            Sexp::Sym("if".to_string()),
                            xs[1].clone(),
                            Sexp::List(vec![Sexp::Sym("True".to_string())]),
                            xs[2].clone(),
                        ]);
                        return desugar(&m);
                    }
                    "let*" => {
                        if n != 2 {
                            return Err("KC static error: let* needs 2 arguments".to_string());
                        }
                        let Sexp::List(bs) = &xs[1] else {
                            return Err("KC static error: bad let* bindings".to_string());
                        };
                        if bs.is_empty() {
                            return desugar(&xs[2]);
                        }
                        let Sexp::List(b0) = &bs[0] else {
                            return Err("KC static error: bad let* bindings".to_string());
                        };
                        if b0.len() != 2 {
                            return Err("KC static error: bad let* bindings".to_string());
                        }
                        let rest = Sexp::List(vec![
                            Sexp::Sym("let*".to_string()),
                            Sexp::List(bs[1..].to_vec()),
                            xs[2].clone(),
                        ]);
                        let m = Sexp::List(vec![
                            Sexp::Sym("let".to_string()),
                            b0[0].clone(),
                            b0[1].clone(),
                            rest,
                        ]);
                        return desugar(&m);
                    }
                    "cond" => {
                        if n < 1 {
                            return Err("KC static error: bad cond clause".to_string());
                        }
                        let Sexp::List(c0) = &xs[1] else {
                            return Err("KC static error: bad cond clause".to_string());
                        };
                        if c0.len() != 2 {
                            return Err("KC static error: bad cond clause".to_string());
                        }
                        if head_sym(&xs[1]) == Some("else") {
                            if n == 1 {
                                return desugar(&c0[1]);
                            }
                            return Err("KC static error: else must be last".to_string());
                        }
                        if n == 1 {
                            return Err("KC static error: cond must end with else".to_string());
                        }
                        let mut tail = vec![Sexp::Sym("cond".to_string())];
                        tail.extend_from_slice(&xs[2..]);
                        let m = Sexp::List(vec![
                            Sexp::Sym("if".to_string()),
                            c0[0].clone(),
                            c0[1].clone(),
                            Sexp::List(tail),
                        ]);
                        return desugar(&m);
                    }
                    "list" => {
                        let mut acc = Sexp::List(vec![Sexp::Sym("Nil".to_string())]);
                        for a in xs[1..].iter().rev() {
                            acc = Sexp::List(vec![
                                Sexp::Sym("Cons".to_string()),
                                desugar(a)?,
                                acc,
                            ]);
                        }
                        return Ok(acc);
                    }
                    "lambda" if n == 2 => {
                        return Ok(Sexp::List(vec![
                            xs[0].clone(),
                            xs[1].clone(),
                            desugar(&xs[2])?,
                        ]));
                    }
                    "let" if n == 3 => {
                        return Ok(Sexp::List(vec![
                            xs[0].clone(),
                            xs[1].clone(),
                            desugar(&xs[2])?,
                            desugar(&xs[3])?,
                        ]));
                    }
                    "match" if n >= 1 => {
                        let mut out = Vec::with_capacity(xs.len());
                        out.push(xs[0].clone());
                        out.push(desugar(&xs[1])?);
                        for cl in &xs[2..] {
                            if let Sexp::List( pair ) = cl {
                                if pair.len() == 2 {
                                    out.push(Sexp::List(vec![pair[0].clone(), desugar(&pair[1])?]));
                                    continue;
                                }
                            }
                            out.push(cl.clone());
                        }
                        return Ok(Sexp::List(out));
                    }
                    _ => {}
                }
            }
            let mut out = Vec::with_capacity(xs.len());
            out.push(xs[0].clone());
            for a in &xs[1..] {
                out.push(desugar(a)?);
            }
            Ok(Sexp::List(out))
        }
    }
}

// =====================================================================
// (c) Symbol Interning & Static Check (§2, §10)
// =====================================================================

type SymId = u32;
type ExprId = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PrimOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Lt,
    EqNum,
    Equal,
    IsInt,
}

#[derive(Clone, Debug)]
enum ProgEntry {
    Keyword,
    Prim(PrimOp, usize),
    Type,
    Ctor(usize),
    GlobalRaw { params: Vec<Sexp>, raw_body: Sexp, memo: bool },
    Global { arity: usize, body: ExprId, memo: bool },
}

#[derive(Clone, Debug)]
struct MatchClause {
    ctor: Option<SymId>,
    body: ExprId,
}

#[derive(Clone, Debug)]
enum CoreExpr {
    IntSmall(i64),
    IntBig(BigInt),
    Var(u32), // de Bruijn index into lexical runtime Env! (0 = innermost)
    Con(SymId, Vec<ExprId>),
    Global(SymId, Vec<ExprId>),
    Prim(PrimOp, Vec<ExprId>),
    Lam(usize, ExprId),
    Call(Vec<ExprId>),
    Let(ExprId, ExprId),
    Abort(ExprId, ExprId),
    Match(ExprId, Vec<MatchClause>),
}

struct Program {
    sym_names: Vec<String>,
    sym_ids: HashMap<String, SymId>,
    entries: HashMap<SymId, ProgEntry>,
    exprs: Vec<CoreExpr>,
    // Cached builtin constructor IDs
    s_false: SymId,
    s_true: SymId,
    s_nil: SymId,
    s_cons: SymId,
    s_type_error: SymId,
    s_match_failure: SymId,
    s_out_of_fuel: SymId,
    s_jtrue: SymId,
    s_jfalse: SymId,
    s_jnull: SymId,
    s_jbad: SymId,
    s_jint: SymId,
    s_jstr: SymId,
    s_jarr: SymId,
    s_jobj: SymId,
    s_jfield: SymId,
}

impl Program {
    fn new() -> Self {
        let mut p = Program {
            sym_names: Vec::new(),
            sym_ids: HashMap::new(),
            entries: HashMap::new(),
            exprs: Vec::new(),
            s_false: 0,
            s_true: 0,
            s_nil: 0,
            s_cons: 0,
            s_type_error: 0,
            s_match_failure: 0,
            s_out_of_fuel: 0,
            s_jtrue: 0,
            s_jfalse: 0,
            s_jnull: 0,
            s_jbad: 0,
            s_jint: 0,
            s_jstr: 0,
            s_jarr: 0,
            s_jobj: 0,
            s_jfield: 0,
        };
        let keywords = [
            "data", "define", "define-memo", "lambda", "call", "let", "match", "abort",
            "if", "let*", "and", "or", "cond", "else", "list", "_",
        ];
        for kw in keywords {
            let id = p.intern(kw);
            p.entries.insert(id, ProgEntry::Keyword);
        }
        let prims = [
            ("+", PrimOp::Add, 2),
            ("-", PrimOp::Sub, 2),
            ("*", PrimOp::Mul, 2),
            ("div", PrimOp::Div, 2),
            ("mod", PrimOp::Mod, 2),
            ("<", PrimOp::Lt, 2),
            ("=", PrimOp::EqNum, 2),
            ("equal", PrimOp::Equal, 2),
            ("int?", PrimOp::IsInt, 1),
        ];
        for (name, op, ar) in prims {
            let id = p.intern(name);
            p.entries.insert(id, ProgEntry::Prim(op, ar));
        }
        p.s_false = p.intern("False");
        p.s_true = p.intern("True");
        p.s_nil = p.intern("Nil");
        p.s_cons = p.intern("Cons");
        p.s_type_error = p.intern("TypeError");
        p.s_match_failure = p.intern("MatchFailure");
        p.s_out_of_fuel = p.intern("OutOfFuel");
        p.s_jtrue = p.intern("JTrue");
        p.s_jfalse = p.intern("JFalse");
        p.s_jnull = p.intern("JNull");
        p.s_jbad = p.intern("JBad");
        p.s_jint = p.intern("JInt");
        p.s_jstr = p.intern("JStr");
        p.s_jarr = p.intern("JArr");
        p.s_jobj = p.intern("JObj");
        p.s_jfield = p.intern("JField");
        p
    }

    fn intern(&mut self, name: &str) -> SymId {
        if let Some(&id) = self.sym_ids.get(name) {
            return id;
        }
        let id = self.sym_names.len() as SymId;
        self.sym_names.push(name.to_string());
        self.sym_ids.insert(name.to_string(), id);
        id
    }

    fn push_expr(&mut self, node: CoreExpr) -> ExprId {
        let id = self.exprs.len() as ExprId;
        self.exprs.push(node);
        id
    }

    fn declare(&mut self, s: &Sexp, entry: ProgEntry) -> Result<SymId, String> {
        let Sexp::Sym(name) = s else {
            return Err("KC static error: expected symbol name".to_string());
        };
        let id = self.intern(name);
        if self.entries.contains_key(&id) {
            return Err(format!("KC static error: repeated name {}", name));
        }
        self.entries.insert(id, entry);
        Ok(id)
    }

    fn declare_decl(&mut self, d: &Sexp) -> Result<(), String> {
        let Sexp::List(xs) = d else {
            return Err("KC static error: bad declaration".to_string());
        };
        if head_sym(d) == Some("data") && xs.len() >= 3 {
            self.declare(&xs[1], ProgEntry::Type)?;
            for c in &xs[2..] {
                let Sexp::List(cxs) = c else {
                    return Err("KC static error: bad constructor".to_string());
                };
                if cxs.is_empty() || !cxs.iter().all(|x| matches!(x, Sexp::Sym(_))) {
                    return Err("KC static error: bad constructor".to_string());
                }
                let mut seen = HashSet::new();
                for f in &cxs[1..] {
                    if let Sexp::Sym(fs) = f {
                        if !seen.insert(fs.as_str()) {
                            return Err("KC static error: field twice".to_string());
                        }
                    }
                }
                self.declare(&cxs[0], ProgEntry::Ctor(cxs.len() - 1))?;
            }
            Ok(())
        } else if (head_sym(d) == Some("define") || head_sym(d) == Some("define-memo"))
            && xs.len() == 3
        {
            let memo = head_sym(d) == Some("define-memo");
            let Sexp::List(sig) = &xs[1] else {
                return Err("KC static error: bad signature".to_string());
            };
            if sig.is_empty() {
                return Err("KC static error: bad signature".to_string());
            }
            let entry = ProgEntry::GlobalRaw {
                params: sig[1..].to_vec(),
                raw_body: xs[2].clone(),
                memo,
            };
            self.declare(&sig[0], entry)?;
            Ok(())
        } else {
            Err("KC static error: bad declaration".to_string())
        }
    }

    fn check_params(&mut self, xs: &[Sexp]) -> Result<Vec<SymId>, String> {
        let mut out = Vec::with_capacity(xs.len());
        for (i, x) in xs.iter().enumerate() {
            let Sexp::Sym(name) = x else {
                return Err("KC static error: parameter must be a symbol".to_string());
            };
            let id = self.intern(name);
            if self.entries.contains_key(&id) {
                return Err(format!("KC static error: {} cannot be a variable", name));
            }
            for prev in &xs[..i] {
                if let Sexp::Sym(ps) = prev {
                    if ps == name {
                        return Err(format!("KC static error: {} occurs twice", name));
                    }
                }
            }
            out.push(id);
        }
        Ok(out)
    }

    // Scope stores SymIds with newest bindings FIRST (`xs ++ scope`).
    fn check_expr(&mut self, e: &Sexp, scope: &[SymId]) -> Result<ExprId, String> {
        match e {
            Sexp::Int(bi) => {
                if let Some(v) = bi.to_i64() {
                    Ok(self.push_expr(CoreExpr::IntSmall(v)))
                } else {
                    Ok(self.push_expr(CoreExpr::IntBig(bi.clone())))
                }
            }
            Sexp::Sym(name) => {
                let id = self.intern(name);
                if let Some(pos) = scope.iter().position(|&s| s == id) {
                    Ok(self.push_expr(CoreExpr::Var(pos as u32)))
                } else {
                    Err(format!("KC static error: unbound variable {}", name))
                }
            }
            Sexp::Str(_) => Err("KC static error: un-desugared string".to_string()),
            Sexp::List(xs) => {
                if xs.is_empty() {
                    return Err("KC static error: empty expression".to_string());
                }
                let Sexp::Sym(hname) = &xs[0] else {
                    return Err("KC static error: head is not a symbol".to_string());
                };
                let hid = self.intern(hname);
                let args = &xs[1..];
                let n = args.len();

                enum HeadKind {
                    None,
                    Keyword,
                    Ctor(usize),
                    Prim(PrimOp, usize),
                    Global(usize),
                }
                let hk = match self.entries.get(&hid) {
                    None => HeadKind::None,
                    Some(ProgEntry::Keyword) => HeadKind::Keyword,
                    Some(ProgEntry::Type) => HeadKind::None,
                    Some(ProgEntry::Ctor(ar)) => HeadKind::Ctor(*ar),
                    Some(ProgEntry::Prim(op, ar)) => HeadKind::Prim(*op, *ar),
                    Some(ProgEntry::GlobalRaw { params, .. }) => HeadKind::Global(params.len()),
                    Some(ProgEntry::Global { arity, .. }) => HeadKind::Global(*arity),
                };

                match hk {
                    HeadKind::Ctor(ar) => {
                        if n != ar {
                            return Err(format!("KC static error: {} needs {} arguments", hname, ar));
                        }
                        let mut cargs = Vec::with_capacity(n);
                        for a in args {
                            cargs.push(self.check_expr(a, scope)?);
                        }
                        Ok(self.push_expr(CoreExpr::Con(hid, cargs)))
                    }
                    HeadKind::Prim(op, ar) => {
                        if n != ar {
                            return Err(format!("KC static error: {} needs {} arguments", hname, ar));
                        }
                        let mut cargs = Vec::with_capacity(n);
                        for a in args {
                            cargs.push(self.check_expr(a, scope)?);
                        }
                        Ok(self.push_expr(CoreExpr::Prim(op, cargs)))
                    }
                    HeadKind::Global(ar) => {
                        if n != ar {
                            return Err(format!("KC static error: {} needs {} arguments", hname, ar));
                        }
                        let mut cargs = Vec::with_capacity(n);
                        for a in args {
                            cargs.push(self.check_expr(a, scope)?);
                        }
                        Ok(self.push_expr(CoreExpr::Global(hid, cargs)))
                    }
                    HeadKind::None => {
                        Err(format!("KC static error: {} is not a constructor or function", hname))
                    }
                    HeadKind::Keyword => match hname.as_str() {
                        "lambda" => {
                            if n != 2 {
                                return Err("KC static error: lambda needs 2 arguments".to_string());
                            }
                            let Sexp::List(ps) = &args[0] else {
                                return Err("KC static error: bad parameter list".to_string());
                            };
                            let params = self.check_params(ps)?;
                            // Notice in interp.py: bind(xs, vs, env) pushes xs[0], then xs[1], ..., so xs[last] is innermost!
                            // Therefore we push params in REVERSE onto front of scope so index 0 = last param!
                            let mut nscope = Vec::with_capacity(params.len() + scope.len());
                            for &p in params.iter().rev() {
                                nscope.push(p);
                            }
                            nscope.extend_from_slice(scope);
                            let body = self.check_expr(&args[1], &nscope)?;
                            Ok(self.push_expr(CoreExpr::Lam(params.len(), body)))
                        }
                        "call" => {
                            if n < 1 {
                                return Err("KC static error: call needs a function".to_string());
                            }
                            let mut cargs = Vec::with_capacity(n);
                            for a in args {
                                cargs.push(self.check_expr(a, scope)?);
                            }
                            Ok(self.push_expr(CoreExpr::Call(cargs)))
                        }
                        "let" => {
                            if n != 3 {
                                return Err("KC static error: let needs 3 arguments".to_string());
                            }
                            let ps = self.check_params(std::slice::from_ref(&args[0]))?;
                            let e1 = self.check_expr(&args[1], scope)?;
                            let mut nscope = Vec::with_capacity(1 + scope.len());
                            nscope.push(ps[0]);
                            nscope.extend_from_slice(scope);
                            let e2 = self.check_expr(&args[2], &nscope)?;
                            Ok(self.push_expr(CoreExpr::Let(e1, e2)))
                        }
                        "abort" => {
                            if n != 2 {
                                return Err("KC static error: abort needs 2 arguments".to_string());
                            }
                            let a0 = self.check_expr(&args[0], scope)?;
                            let a1 = self.check_expr(&args[1], scope)?;
                            Ok(self.push_expr(CoreExpr::Abort(a0, a1)))
                        }
                        "match" => {
                            if n < 1 {
                                return Err("KC static error: match needs an expression".to_string());
                            }
                            let scrut = self.check_expr(&args[0], scope)?;
                            let mut clauses = Vec::with_capacity(n - 1);
                            for cl in &args[1..] {
                                clauses.push(self.check_clause(cl, scope)?);
                            }
                            Ok(self.push_expr(CoreExpr::Match(scrut, clauses)))
                        }
                        _ => Err(format!("KC static error: {} is not allowed here", hname)),
                    },
                }
            }
        }
    }

    fn check_clause(&mut self, cl: &Sexp, scope: &[SymId]) -> Result<MatchClause, String> {
        let Sexp::List(pair) = cl else {
            return Err("KC static error: bad clause".to_string());
        };
        if pair.len() != 2 {
            return Err("KC static error: bad clause".to_string());
        }
        if let Sexp::Sym(s) = &pair[0] {
            if s == "_" {
                let body = self.check_expr(&pair[1], scope)?;
                return Ok(MatchClause { ctor: None, body });
            }
        }
        if let Sexp::List(pat) = &pair[0] {
            if let Some(Sexp::Sym(cname)) = pat.first() {
                let cid = self.intern(cname);
                if let Some(ProgEntry::Ctor(ar)) = self.entries.get(&cid).cloned() {
                    let ps = self.check_params(&pat[1..])?;
                    if ps.len() != ar {
                        return Err("KC static error: bad arity in pattern".to_string());
                    }
                    let mut nscope = Vec::with_capacity(ps.len() + scope.len());
                    for &p in ps.iter().rev() {
                        nscope.push(p);
                    }
                    nscope.extend_from_slice(scope);
                    let body = self.check_expr(&pair[1], &nscope)?;
                    return Ok(MatchClause { ctor: Some(cid), body });
                }
            }
        }
        Err("KC static error: bad pattern".to_string())
    }

    fn load_files(&mut self, paths: &[String]) -> Result<(), String> {
        let builtin = "(data Bool (False) (True)) (data List (Nil) (Cons head tail)) (data Fault (TypeError) (MatchFailure) (OutOfFuel))";
        let mut decls = read_source(builtin)?;
        for p in paths {
            let text = fs::read_to_string(p).map_err(|e| format!("cannot read {}: {}", p, e))?;
            decls.extend(read_source(&text)?);
        }
        for d in &decls {
            self.declare_decl(d)?;
        }
        let gids: Vec<SymId> = self
            .entries
            .iter()
            .filter_map(|(&k, v)| {
                if matches!(v, ProgEntry::GlobalRaw { .. }) { Some(k) } else { None }
            })
            .collect();
        for gid in gids {
            let Some(ProgEntry::GlobalRaw { params, raw_body, memo }) = self.entries.get(&gid).cloned() else {
                continue;
            };
            let ps = self.check_params(&params)?;
            let mut scope = ps.clone();
            scope.reverse();
            let des = desugar(&raw_body)?;
            let body = self.check_expr(&des, &scope)?;
            self.entries.insert(gid, ProgEntry::Global { arity: ps.len(), body, memo });
        }
        Ok(())
    }
}

// =====================================================================
// (d, e, g) Runtime Arena, S-1 Hash-Consing, S-2 Memo, & CEK Machine
// =====================================================================

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Val {
    Small(i64),
    Big(u32),
    Con(u32),
    Clos(u32),
}

#[derive(Clone, Debug)]
struct ConNode {
    tag: SymId,
    fields: Vec<Val>,
    hash: u64,
    has_closure: bool,
}

#[derive(Clone, Debug)]
struct ClosureNode {
    arity: usize,
    body: ExprId,
    env: u32, // EnvId
}

#[derive(Clone, Copy, Debug)]
struct EnvCell {
    val: Val,
    next: u32, // u32::MAX == empty
}

const ENV_NIL: u32 = u32::MAX;

enum RunResult {
    Value(Val),
    Abort(Val, Val),
}

enum Frame {
    Args {
        expr_id: ExprId,
        done: Vec<Val>,
        next_idx: usize,
        total: usize,
        env: u32,
    },
    Let {
        body: ExprId,
        env: u32,
    },
    Match {
        expr_id: ExprId,
        env: u32,
    },
    Memo {
        gid: SymId,
        args: Vec<Val>,
        hash: u64,
    },
}

struct Store {
    bigs: Vec<BigInt>,
    big_hc: HashMap<BigInt, u32>,
    cons: Vec<ConNode>,
    hc_buckets: HashMap<u64, Vec<u32>>,
    closures: Vec<ClosureNode>,
    envs: Vec<EnvCell>,
    memo: HashMap<u64, Vec<(SymId, Vec<Val>, Val)>>,
    memo_count: usize,
    // Pre-allocated 0-arg builtins
    v_false: Val,
    v_true: Val,
    v_nil: Val,
    v_type_error: Val,
    v_match_failure: Val,
    v_out_of_fuel: Val,
}

#[inline]
fn mix64(h: u64, x: u64) -> u64 {
    let mut z = h.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(x);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

impl Store {
    fn new(prog: &Program) -> Self {
        let mut s = Store {
            bigs: Vec::new(),
            big_hc: HashMap::new(),
            cons: Vec::new(),
            hc_buckets: HashMap::new(),
            closures: Vec::new(),
            envs: Vec::new(),
            memo: HashMap::new(),
            memo_count: 0,
            v_false: Val::Small(0),
            v_true: Val::Small(0),
            v_nil: Val::Small(0),
            v_type_error: Val::Small(0),
            v_match_failure: Val::Small(0),
            v_out_of_fuel: Val::Small(0),
        };
        s.v_false = s.mk_con(prog.s_false, Vec::new());
        s.v_true = s.mk_con(prog.s_true, Vec::new());
        s.v_nil = s.mk_con(prog.s_nil, Vec::new());
        s.v_type_error = s.mk_con(prog.s_type_error, Vec::new());
        s.v_match_failure = s.mk_con(prog.s_match_failure, Vec::new());
        s.v_out_of_fuel = s.mk_con(prog.s_out_of_fuel, Vec::new());
        s
    }

    fn mk_bigint(&mut self, bi: BigInt) -> Val {
        if let Some(sm) = bi.to_i64() {
            return Val::Small(sm);
        }
        if let Some(&id) = self.big_hc.get(&bi) {
            return Val::Big(id);
        }
        let id = self.bigs.len() as u32;
        self.bigs.push(bi.clone());
        self.big_hc.insert(bi, id);
        Val::Big(id)
    }

    fn val_to_bigint(&self, v: Val) -> Option<BigInt> {
        match v {
            Val::Small(n) => Some(BigInt::from_i64(n)),
            Val::Big(id) => Some(self.bigs[id as usize].clone()),
            _ => None,
        }
    }

    fn is_int(&self, v: Val) -> bool {
        matches!(v, Val::Small(_) | Val::Big(_))
    }

    fn has_closure(&self, v: Val) -> bool {
        match v {
            Val::Small(_) | Val::Big(_) => false,
            Val::Clos(_) => true,
            Val::Con(id) => self.cons[id as usize].has_closure,
        }
    }

    fn val_hash(&self, v: Val) -> u64 {
        match v {
            Val::Small(n) => mix64(1, n as u64),
            Val::Big(id) => {
                let bi = &self.bigs[id as usize];
                let mut h = mix64(2, if bi.neg { 1 } else { 0 });
                for &d in &bi.limbs {
                    h = mix64(h, d as u64);
                }
                h
            }
            Val::Con(id) => self.cons[id as usize].hash,
            Val::Clos(_) => 7,
        }
    }

    fn mk_con(&mut self, tag: SymId, fields: Vec<Val>) -> Val {
        let mut h = mix64(3, tag as u64);
        let mut has_clos = false;
        for &f in &fields {
            h = mix64(h, self.val_hash(f));
            if self.has_closure(f) {
                has_clos = true;
            }
        }
        if !has_clos {
            if let Some(bucket) = self.hc_buckets.get(&h) {
                for &cid in bucket {
                    let node = &self.cons[cid as usize];
                    if node.tag == tag && node.fields == fields {
                        return Val::Con(cid);
                    }
                }
            }
        }
        if self.hc_buckets.len() >= INFO_LIMIT {
            self.hc_buckets.clear();
        }
        let cid = self.cons.len() as u32;
        self.cons.push(ConNode { tag, fields, hash: h, has_closure: has_clos });
        if !has_clos {
            self.hc_buckets.entry(h).or_default().push(cid);
        }
        Val::Con(cid)
    }

    fn mk_clos(&mut self, arity: usize, body: ExprId, env: u32) -> Val {
        let id = self.closures.len() as u32;
        self.closures.push(ClosureNode { arity, body, env });
        Val::Clos(id)
    }

    fn mk_bool(&self, b: bool) -> Val {
        if b { self.v_true } else { self.v_false }
    }

    fn mk_list(&mut self, s_cons: SymId, items: &[Val]) -> Val {
        let mut acc = self.v_nil;
        for &v in items.iter().rev() {
            acc = self.mk_con(s_cons, vec![v, acc]);
        }
        acc
    }

    fn env_push(&mut self, val: Val, next: u32) -> u32 {
        let id = self.envs.len() as u32;
        self.envs.push(EnvCell { val, next });
        id
    }

    fn env_bind(&mut self, vals: &[Val], mut env: u32) -> u32 {
        for &v in vals {
            env = self.env_push(v, env);
        }
        env
    }

    fn env_lookup(&self, mut env: u32, mut idx: u32) -> Val {
        while idx > 0 {
            env = self.envs[env as usize].next;
            idx -= 1;
        }
        self.envs[env as usize].val
    }

    fn kc_equal(&self, a: Val, b: Val) -> bool {
        if a == b {
            return true;
        }
        let mut todo = vec![(a, b)];
        let mut seen: HashSet<(u32, u32)> = HashSet::new();
        while let Some((x, y)) = todo.pop() {
            if x == y {
                continue;
            }
            match (x, y) {
                (Val::Con(ix), Val::Con(iy)) => {
                    let nx = &self.cons[ix as usize];
                    let ny = &self.cons[iy as usize];
                    if nx.tag != ny.tag
                        || nx.fields.len() != ny.fields.len()
                        || nx.hash != ny.hash
                    {
                        return false;
                    }
                    if seen.insert((ix, iy)) {
                        for (&fx, &fy) in nx.fields.iter().zip(ny.fields.iter()) {
                            todo.push((fx, fy));
                        }
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn memo_clear(&mut self) {
        self.memo.clear();
        self.memo_count = 0;
    }

    fn memo_find(&self, gid: SymId, args: &[Val]) -> (Option<Val>, Option<u64>) {
        if args.iter().any(|&v| self.has_closure(v)) {
            return (None, None);
        }
        let mut h = mix64(5, gid as u64);
        for &v in args {
            h = mix64(h, self.val_hash(v));
        }
        if let Some(bucket) = self.memo.get(&h) {
            for (eg, eargs, eval) in bucket {
                if *eg == gid
                    && eargs.len() == args.len()
                    && eargs.iter().zip(args.iter()).all(|(&a, &b)| self.kc_equal(a, b))
                {
                    return (Some(*eval), Some(h));
                }
            }
        }
        (None, Some(h))
    }

    fn memo_store(&mut self, gid: SymId, args: Vec<Val>, hash: u64, val: Val) {
        if self.memo_count >= MEMO_LIMIT {
            self.memo_clear();
        }
        self.memo_count += 1;
        self.memo.entry(hash).or_default().push((gid, args, val));
    }

    fn apply_prim(&mut self, prog: &Program, op: PrimOp, vals: &[Val]) -> RunResult {
        if op == PrimOp::IsInt {
            return RunResult::Value(self.mk_bool(self.is_int(vals[0])));
        }
        let a = vals[0];
        let b = vals[1];
        if op == PrimOp::Equal {
            if !self.has_closure(a) && !self.has_closure(b) {
                return RunResult::Value(self.mk_bool(self.kc_equal(a, b)));
            }
            let payload = self.mk_list(prog.s_cons, vals);
            return RunResult::Abort(self.v_type_error, payload);
        }
        // Fast path for small integers
        if let (Val::Small(ia), Val::Small(ib)) = (a, b) {
            match op {
                PrimOp::Add => {
                    if let Some(r) = ia.checked_add(ib) {
                        return RunResult::Value(Val::Small(r));
                    }
                }
                PrimOp::Sub => {
                    if let Some(r) = ia.checked_sub(ib) {
                        return RunResult::Value(Val::Small(r));
                    }
                }
                PrimOp::Mul => {
                    if let Some(r) = ia.checked_mul(ib) {
                        return RunResult::Value(Val::Small(r));
                    }
                }
                PrimOp::Lt => return RunResult::Value(self.mk_bool(ia < ib)),
                PrimOp::EqNum => return RunResult::Value(self.mk_bool(ia == ib)),
                PrimOp::Div if ib != 0 && !(ia == i64::MIN && ib == -1) => {
                    let mut q = ia / ib;
                    let r = ia % ib;
                    if r != 0 && ((r < 0) != (ib < 0)) {
                        q -= 1;
                    }
                    return RunResult::Value(Val::Small(q));
                }
                PrimOp::Mod if ib != 0 && !(ia == i64::MIN && ib == -1) => {
                    let mut r = ia % ib;
                    if r != 0 && ((r < 0) != (ib < 0)) {
                        r += ib;
                    }
                    return RunResult::Value(Val::Small(r));
                }
                _ => {}
            }
        }
        if let (Some(ba), Some(bb)) = (self.val_to_bigint(a), self.val_to_bigint(b)) {
            match op {
                PrimOp::Add => return RunResult::Value(self.mk_bigint(ba.add(&bb))),
                PrimOp::Sub => return RunResult::Value(self.mk_bigint(ba.sub(&bb))),
                PrimOp::Mul => return RunResult::Value(self.mk_bigint(ba.mul(&bb))),
                PrimOp::Lt => {
                    return RunResult::Value(self.mk_bool(ba.cmp_val(&bb) == std::cmp::Ordering::Less))
                }
                PrimOp::EqNum => return RunResult::Value(self.mk_bool(ba == bb)),
                PrimOp::Div if !bb.is_zero() => {
                    let (q, _) = ba.div_mod_floor(&bb);
                    return RunResult::Value(self.mk_bigint(q));
                }
                PrimOp::Mod if !bb.is_zero() => {
                    let (_, r) = ba.div_mod_floor(&bb);
                    return RunResult::Value(self.mk_bigint(r));
                }
                _ => {}
            }
        }
        let payload = self.mk_list(prog.s_cons, vals);
        RunResult::Abort(self.v_type_error, payload)
    }

    fn parse_arg_values(&mut self, prog: &mut Program, text: &str) -> Result<Vec<Val>, String> {
        let forms = read_source(text)?;
        let mut out = Vec::with_capacity(forms.len());
        for f in &forms {
            let des = desugar(f)?;
            let eid = prog.check_expr(&des, &[])?;
            out.push(self.eval_const_expr(prog, eid)?);
        }
        Ok(out)
    }

    fn eval_const_expr(&mut self, prog: &Program, root: ExprId) -> Result<Val, String> {
        // Iterative post-order evaluation of closed constant expressions (C-11)
        enum Step {
            Visit(ExprId),
            Build(SymId, usize),
        }
        let mut stk = vec![Step::Visit(root)];
        let mut vals = Vec::new();
        while let Some(st) = stk.pop() {
            match st {
                Step::Visit(eid) => match &prog.exprs[eid as usize] {
                    CoreExpr::IntSmall(v) => vals.push(Val::Small(*v)),
                    CoreExpr::IntBig(bi) => vals.push(self.mk_bigint(bi.clone())),
                    CoreExpr::Con(tag, args) => {
                        stk.push(Step::Build(*tag, args.len()));
                        for &a in args.iter().rev() {
                            stk.push(Step::Visit(a));
                        }
                    }
                    _ => return Err("KC static error: an argument must be a constant value".to_string()),
                },
                Step::Build(tag, n) => {
                    let split_at = vals.len() - n;
                    let fields = vals.split_off(split_at);
                    let c = self.mk_con(tag, fields);
                    vals.push(c);
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    fn run(&mut self, prog: &Program, fn_name: &str, args: &[Val], fuel: u64) -> Result<RunResult, String> {
        let Some(&gid) = prog.sym_ids.get(fn_name) else {
            return Err(format!("KC static error: unknown function {}", fn_name));
        };
        let Some(ProgEntry::Global { arity, body, .. }) = prog.entries.get(&gid) else {
            return Err(format!("KC static error: {} is not a global function", fn_name));
        };
        if *arity != args.len() {
            return Err(format!("KC static error: bad entry call {}/{}", fn_name, args.len()));
        }
        self.memo_clear();
        self.envs.clear();
        let Some(rem_fuel) = charge_step_fuel(fuel) else {
            return Ok(RunResult::Abort(self.v_out_of_fuel, Val::Small(0)));
        };
        let env = self.env_bind(args, ENV_NIL);
        Ok(self.machine(prog, *body, env, rem_fuel))
    }

    fn machine(&mut self, prog: &Program, mut ctl: ExprId, mut env: u32, mut fuel: u64) -> RunResult {
        enum Mode {
            Eval,
            Next,
            Ret(Val),
        }
        let mut mode = Mode::Eval;
        let mut stack: Vec<Frame> = Vec::new();

        loop {
            match mode {
                Mode::Eval => match &prog.exprs[ctl as usize] {
                    CoreExpr::IntSmall(n) => mode = Mode::Ret(Val::Small(*n)),
                    CoreExpr::IntBig(bi) => mode = Mode::Ret(self.mk_bigint(bi.clone())),
                    CoreExpr::Var(idx) => mode = Mode::Ret(self.env_lookup(env, *idx)),
                    CoreExpr::Lam(arity, body) => mode = Mode::Ret(self.mk_clos(*arity, *body, env)),
                    CoreExpr::Let(e1, e2) => {
                        stack.push(Frame::Let { body: *e2, env });
                        ctl = *e1;
                    }
                    CoreExpr::Match(scrut, _) => {
                        stack.push(Frame::Match { expr_id: ctl, env });
                        ctl = *scrut;
                    }
                    CoreExpr::Con(_, args)
                    | CoreExpr::Global(_, args)
                    | CoreExpr::Prim(_, args)
                    | CoreExpr::Call(args) => {
                        let total = args.len();
                        stack.push(Frame::Args {
                            expr_id: ctl,
                            done: Vec::with_capacity(total),
                            next_idx: 0,
                            total,
                            env,
                        });
                        mode = Mode::Next;
                    }
                    CoreExpr::Abort(_, _) => {
                        stack.push(Frame::Args {
                            expr_id: ctl,
                            done: Vec::with_capacity(2),
                            next_idx: 0,
                            total: 2,
                            env,
                        });
                        mode = Mode::Next;
                    }
                },
                Mode::Next => {
                    let Some(Frame::Args { expr_id, next_idx, total, env: fenv, .. }) = stack.last_mut() else {
                        unreachable!();
                    };
                    if *next_idx < *total {
                        let idx = *next_idx;
                        *next_idx += 1;
                        let eid = *expr_id;
                        env = *fenv;
                        ctl = match &prog.exprs[eid as usize] {
                            CoreExpr::Con(_, args)
                            | CoreExpr::Global(_, args)
                            | CoreExpr::Prim(_, args)
                            | CoreExpr::Call(args) => args[idx],
                            CoreExpr::Abort(a0, a1) => if idx == 0 { *a0 } else { *a1 },
                            _ => unreachable!(),
                        };
                        mode = Mode::Eval;
                        continue;
                    }
                    let Some(Frame::Args { expr_id, done, .. }) = stack.pop() else {
                        unreachable!();
                    };
                    match &prog.exprs[expr_id as usize] {
                        CoreExpr::Con(tag, _) => mode = Mode::Ret(self.mk_con(*tag, done)),
                        CoreExpr::Prim(op, _) => match self.apply_prim(prog, *op, &done) {
                            RunResult::Value(v) => mode = Mode::Ret(v),
                            ab @ RunResult::Abort(_, _) => return ab,
                        },
                        CoreExpr::Abort(_, _) => return RunResult::Abort(done[0], done[1]),
                        CoreExpr::Global(gid, _) => {
                            let Some(rem) = charge_step_fuel(fuel) else {
                                return RunResult::Abort(self.v_out_of_fuel, Val::Small(0));
                            };
                            fuel = rem;
                            let Some(ProgEntry::Global { body, memo, .. }) = prog.entries.get(gid) else {
                                unreachable!();
                            };
                            if *memo {
                                let (hit, key) = self.memo_find(*gid, &done);
                                if let Some(v) = hit {
                                    mode = Mode::Ret(v);
                                    continue;
                                }
                                if let Some(h) = key {
                                    stack.push(Frame::Memo { gid: *gid, args: done.clone(), hash: h });
                                }
                            }
                            ctl = *body;
                            env = self.env_bind(&done, ENV_NIL);
                            mode = Mode::Eval;
                        }
                        CoreExpr::Call(_) => {
                            let f = done[0];
                            let xs = &done[1..];
                            let Val::Clos(cid) = f else {
                                return RunResult::Abort(self.v_type_error, f);
                            };
                            let cnode = self.closures[cid as usize].clone();
                            if cnode.arity != xs.len() {
                                return RunResult::Abort(self.v_type_error, f);
                            }
                            let Some(rem) = charge_step_fuel(fuel) else {
                                return RunResult::Abort(self.v_out_of_fuel, Val::Small(0));
                            };
                            fuel = rem;
                            ctl = cnode.body;
                            env = self.env_bind(xs, cnode.env);
                            mode = Mode::Eval;
                        }
                        _ => unreachable!(),
                    }
                }
                Mode::Ret(val) => {
                    let Some(top) = stack.last_mut() else {
                        return RunResult::Value(val);
                    };
                    if let Frame::Args { done, .. } = top {
                        done.push(val);
                        mode = Mode::Next;
                        continue;
                    }
                    match stack.pop().unwrap() {
                        Frame::Memo { gid, args, hash } => {
                            self.memo_store(gid, args, hash, val);
                            mode = Mode::Ret(val);
                        }
                        Frame::Let { body, env: lenv } => {
                            ctl = body;
                            env = self.env_push(val, lenv);
                            mode = Mode::Eval;
                        }
                        Frame::Match { expr_id, env: menv } => {
                            let CoreExpr::Match(_, clauses) = &prog.exprs[expr_id as usize] else {
                                unreachable!();
                            };
                            let mut matched: Option<(Option<SymId>, ExprId)> = None;
                            for cl in clauses {
                                match cl.ctor {
                                    None => {
                                        matched = Some((None, cl.body));
                                        break;
                                    }
                                    Some(ctag) => {
                                        if let Val::Con(cid) = val {
                                            if self.cons[cid as usize].tag == ctag {
                                                matched = Some((Some(ctag), cl.body));
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                            let Some((mctor, mbody)) = matched else {
                                return RunResult::Abort(self.v_match_failure, val);
                            };
                            ctl = mbody;
                            if mctor.is_some() {
                                let Val::Con(cid) = val else { unreachable!() };
                                let fields = self.cons[cid as usize].fields.clone();
                                env = self.env_bind(&fields, menv);
                            } else {
                                env = menv;
                            }
                            mode = Mode::Eval;
                        }
                        Frame::Args { .. } => unreachable!(),
                    }
                }
            }
        }
    }

    // =================================================================
    // (f) Canonical Printer (§11, iterative worklist)
    // =================================================================

    fn format_val(&self, prog: &Program, root: Val, out: &mut String) {
        enum Item<'a> {
            Val(Val),
            Str(&'a str),
        }
        let mut todo = vec![Item::Val(root)];
        while let Some(it) = todo.pop() {
            match it {
                Item::Str(s) => out.push_str(s),
                Item::Val(Val::Small(n)) => out.push_str(&n.to_string()),
                Item::Val(Val::Big(id)) => out.push_str(&self.bigs[id as usize].to_dec_string()),
                Item::Val(Val::Clos(id)) => {
                    out.push_str(&format!("#<closure {}>", self.closures[id as usize].arity));
                }
                Item::Val(Val::Con(id)) => {
                    let node = &self.cons[id as usize];
                    out.push('(');
                    out.push_str(&prog.sym_names[node.tag as usize]);
                    todo.push(Item::Str(")"));
                    for &f in node.fields.iter().rev() {
                        todo.push(Item::Val(f));
                        todo.push(Item::Str(" "));
                    }
                }
            }
        }
    }

    fn format_result(&self, prog: &Program, res: &RunResult) -> String {
        let mut out = String::new();
        match res {
            RunResult::Value(v) => {
                out.push_str("(value ");
                self.format_val(prog, *v, &mut out);
                out.push(')');
            }
            RunResult::Abort(t, p) => {
                out.push_str("(abort ");
                self.format_val(prog, *t, &mut out);
                out.push(' ');
                self.format_val(prog, *p, &mut out);
                out.push(')');
            }
        }
        out
    }

    // =================================================================
    // (i) JSON Step (C-14, assumption A-JSON)
    // =================================================================

    fn json_lines(&mut self, prog: &Program, raw: &[u8]) -> Val {
        let mut lines = Vec::new();
        let mut start = 0;
        while start < raw.len() {
            let mut end = start;
            while end < raw.len() && raw[end] != b'\n' {
                end += 1;
            }
            lines.push(self.json_line(prog, &raw[start..end]));
            start = end + 1;
        }
        self.mk_list(prog.s_cons, &lines)
    }

    fn json_line(&mut self, prog: &Program, line_bytes: &[u8]) -> Val {
        let Ok(text) = std::str::from_utf8(line_bytes) else {
            return self.mk_con(prog.s_jbad, Vec::new());
        };
        let cps: Vec<u32> = text.chars().map(|c| c as u32).collect();
        let mut pos = 0;
        match self.parse_json_val(prog, &cps, &mut pos, 0) {
            Some(v) => {
                Self::skip_jws(&cps, &mut pos);
                if pos == cps.len() {
                    v
                } else {
                    self.mk_con(prog.s_jbad, Vec::new())
                }
            }
            None => self.mk_con(prog.s_jbad, Vec::new()),
        }
    }

    fn skip_jws(cps: &[u32], pos: &mut usize) {
        while *pos < cps.len() && matches!(cps[*pos], 0x20 | 0x09 | 0x0A | 0x0D) {
            *pos += 1;
        }
    }

    fn parse_hex4(cps: &[u32], pos: &mut usize) -> Option<u32> {
        if *pos + 4 > cps.len() {
            return None;
        }
        let mut v: u32 = 0;
        for _ in 0..4 {
            let c = cps[*pos];
            *pos += 1;
            let d = if (0x30..=0x39).contains(&c) {
                c - 0x30
            } else if (0x41..=0x46).contains(&c) {
                c - 0x41 + 10
            } else if (0x61..=0x66).contains(&c) {
                c - 0x61 + 10
            } else {
                return None;
            };
            v = (v << 4) | d;
        }
        Some(v)
    }

    fn parse_json_str(&mut self, prog: &Program, cps: &[u32], pos: &mut usize) -> Option<Val> {
        if *pos >= cps.len() || cps[*pos] != 0x22 {
            return None;
        }
        *pos += 1;
        let mut out: Vec<Val> = Vec::new();
        while *pos < cps.len() {
            let c = cps[*pos];
            *pos += 1;
            if c == 0x22 {
                return Some(self.mk_list(prog.s_cons, &out));
            }
            if c < 0x20 {
                return None;
            }
            if c != 0x5C {
                out.push(Val::Small(c as i64));
                continue;
            }
            if *pos >= cps.len() {
                return None;
            }
            let e = cps[*pos];
            *pos += 1;
            let decoded: u32 = match e {
                0x22 => 0x22,
                0x5C => 0x5C,
                0x2F => 0x2F,
                0x62 => 0x08,
                0x66 => 0x0C,
                0x6E => 0x0A,
                0x72 => 0x0D,
                0x74 => 0x09,
                0x75 => {
                    let u = Self::parse_hex4(cps, pos)?;
                    if (0xDC00..=0xDFFF).contains(&u) {
                        return None;
                    }
                    if (0xD800..=0xDBFF).contains(&u) {
                        if *pos + 2 > cps.len() || cps[*pos] != 0x5C || cps[*pos + 1] != 0x75 {
                            return None;
                        }
                        *pos += 2;
                        let lo = Self::parse_hex4(cps, pos)?;
                        if !(0xDC00..=0xDFFF).contains(&lo) {
                            return None;
                        }
                        0x10000 + ((u - 0xD800) << 10) + (lo - 0xDC00)
                    } else {
                        u
                    }
                }
                _ => return None,
            };
            out.push(Val::Small(decoded as i64));
        }
        None
    }

    fn parse_json_val(&mut self, prog: &Program, cps: &[u32], pos: &mut usize, depth: usize) -> Option<Val> {
        if depth > 512 {
            return None;
        }
        Self::skip_jws(cps, pos);
        if *pos >= cps.len() {
            return None;
        }
        match cps[*pos] {
            0x7B => {
                // '{'
                *pos += 1;
                Self::skip_jws(cps, pos);
                let mut fields = Vec::new();
                if *pos < cps.len() && cps[*pos] == 0x7D {
                    *pos += 1;
                    let lst = self.mk_list(prog.s_cons, &fields);
                    return Some(self.mk_con(prog.s_jobj, vec![lst]));
                }
                loop {
                    Self::skip_jws(cps, pos);
                    let k = self.parse_json_str(prog, cps, pos)?;
                    Self::skip_jws(cps, pos);
                    if *pos >= cps.len() || cps[*pos] != 0x3A {
                        return None;
                    }
                    *pos += 1;
                    let v = self.parse_json_val(prog, cps, pos, depth + 1)?;
                    let fld = self.mk_con(prog.s_jfield, vec![k, v]);
                    fields.push(fld);
                    Self::skip_jws(cps, pos);
                    if *pos < cps.len() && cps[*pos] == 0x2C {
                        *pos += 1;
                    } else {
                        break;
                    }
                }
                if *pos >= cps.len() || cps[*pos] != 0x7D {
                    return None;
                }
                *pos += 1;
                let lst = self.mk_list(prog.s_cons, &fields);
                Some(self.mk_con(prog.s_jobj, vec![lst]))
            }
            0x5B => {
                // '['
                *pos += 1;
                Self::skip_jws(cps, pos);
                let mut items = Vec::new();
                if *pos < cps.len() && cps[*pos] == 0x5D {
                    *pos += 1;
                    let lst = self.mk_list(prog.s_cons, &items);
                    return Some(self.mk_con(prog.s_jarr, vec![lst]));
                }
                loop {
                    let v = self.parse_json_val(prog, cps, pos, depth + 1)?;
                    items.push(v);
                    Self::skip_jws(cps, pos);
                    if *pos < cps.len() && cps[*pos] == 0x2C {
                        *pos += 1;
                    } else {
                        break;
                    }
                }
                if *pos >= cps.len() || cps[*pos] != 0x5D {
                    return None;
                }
                *pos += 1;
                let lst = self.mk_list(prog.s_cons, &items);
                Some(self.mk_con(prog.s_jarr, vec![lst]))
            }
            0x22 => {
                let s = self.parse_json_str(prog, cps, pos)?;
                Some(self.mk_con(prog.s_jstr, vec![s]))
            }
            0x74 => {
                // true
                let kw = [0x74, 0x72, 0x75, 0x65];
                if *pos + 4 <= cps.len() && cps[*pos..*pos + 4] == kw {
                    *pos += 4;
                    Some(self.mk_con(prog.s_jtrue, Vec::new()))
                } else {
                    None
                }
            }
            0x66 => {
                // false
                let kw = [0x66, 0x61, 0x6C, 0x73, 0x65];
                if *pos + 5 <= cps.len() && cps[*pos..*pos + 5] == kw {
                    *pos += 5;
                    Some(self.mk_con(prog.s_jfalse, Vec::new()))
                } else {
                    None
                }
            }
            0x6E => {
                // null
                let kw = [0x6E, 0x75, 0x6C, 0x6C];
                if *pos + 4 <= cps.len() && cps[*pos..*pos + 4] == kw {
                    *pos += 4;
                    Some(self.mk_con(prog.s_jnull, Vec::new()))
                } else {
                    None
                }
            }
            c if c == 0x2D || (0x30..=0x39).contains(&c) => {
                let start = *pos;
                if cps[*pos] == 0x2D {
                    *pos += 1;
                }
                if *pos >= cps.len() || !(0x30..=0x39).contains(&cps[*pos]) {
                    return None;
                }
                if cps[*pos] == 0x30 {
                    *pos += 1;
                    if *pos < cps.len() && (0x30..=0x39).contains(&cps[*pos]) {
                        return None;
                    }
                } else {
                    while *pos < cps.len() && (0x30..=0x39).contains(&cps[*pos]) {
                        *pos += 1;
                    }
                }
                if *pos < cps.len() && matches!(cps[*pos], 0x2E | 0x65 | 0x45) {
                    return None;
                }
                let s: String = cps[start..*pos]
                    .iter()
                    .map(|&cp| char::from_u32(cp).unwrap())
                    .collect();
                let bi = BigInt::parse_dec(&s).ok()?;
                let iv = self.mk_bigint(bi);
                Some(self.mk_con(prog.s_jint, vec![iv]))
            }
            _ => None,
        }
    }
}

// =====================================================================
// Certified Export Checker & Statement Inspector (`--check-export`, `--show`)
// =====================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(data: &[u8]) -> String {
    let bit_len = (data.len() as u64) * 8;
    let rem = (data.len() + 9) % 64;
    let pad_len = data.len() + 9 + if rem == 0 { 0 } else { 64 - rem };
    let mut buf = vec![0u8; pad_len];
    buf[..data.len()].copy_from_slice(data);
    buf[data.len()] = 0x80;
    for i in 0..8 {
        buf[pad_len - 1 - i] = ((bit_len >> (8 * i)) & 0xFF) as u8;
    }
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut w = [0u32; 64];
    let mut off = 0;
    while off < pad_len {
        for i in 0..16 {
            let p = off + i * 4;
            w[i] = ((buf[p] as u32) << 24)
                | ((buf[p + 1] as u32) << 16)
                | ((buf[p + 2] as u32) << 8)
                | (buf[p + 3] as u32);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a); h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c); h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e); h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g); h[7] = h[7].wrapping_add(hh);
        off += 64;
    }
    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{:08x}", word));
    }
    out
}

fn kc_name_to_str(prog: &Program, store: &Store, v: Val, escape_ctrl: bool) -> String {
    let s_anon = prog.sym_ids.get("Anon").copied();
    let s_str = prog.sym_ids.get("Str").copied();
    let s_num = prog.sym_ids.get("Num").copied();
    let Val::Con(cid) = v else { return "?".to_string() };
    let node = &store.cons[cid as usize];
    if Some(node.tag) == s_anon {
        return "[anonymous]".to_string();
    }
    if Some(node.tag) == s_str && node.fields.len() == 2 {
        let mut out = String::new();
        let p = node.fields[0];
        if let Val::Con(pcid) = p {
            if Some(store.cons[pcid as usize].tag) != s_anon {
                out.push_str(&kc_name_to_str(prog, store, p, escape_ctrl));
                out.push('.');
            }
        }
        let mut cps = Vec::new();
        let mut cur = node.fields[1];
        while let Val::Con(lcid) = cur {
            let lnode = &store.cons[lcid as usize];
            if lnode.tag != prog.s_cons || lnode.fields.len() != 2 {
                break;
            }
            if let Val::Small(cp) = lnode.fields[0] {
                cps.push(cp as u32);
            }
            cur = lnode.fields[1];
        }
        let quote = cps.iter().any(|&cp| {
            cp == 0x2E || cp == 0x2C || cp == 0xAB || cp == 0xBB || cp <= 0x20 || (escape_ctrl && cp == 0x7F)
        });
        if quote {
            out.push('\u{00AB}');
        }
        for cp in cps {
            if escape_ctrl && (cp <= 0x1F || cp == 0x7F) {
                out.push_str(&format!("\\x{:02X}", cp));
            } else if let Some(ch) = char::from_u32(cp) {
                out.push(ch);
            }
        }
        if quote {
            out.push('\u{00BB}');
        }
        return out;
    }
    if Some(node.tag) == s_num && node.fields.len() == 2 {
        let mut out = String::new();
        let p = node.fields[0];
        if let Val::Con(pcid) = p {
            if Some(store.cons[pcid as usize].tag) != s_anon {
                out.push_str(&kc_name_to_str(prog, store, p, escape_ctrl));
                out.push('.');
            }
        }
        match node.fields[1] {
            Val::Small(k) => out.push_str(&k.to_string()),
            Val::Big(id) => out.push_str(&store.bigs[id as usize].to_dec_string()),
            _ => out.push('?'),
        }
        return out;
    }
    "?".to_string()
}

fn kc_name_key(prog: &Program, store: &Store, v: Val) -> String {
    let s_anon = prog.sym_ids.get("Anon").copied();
    let s_str = prog.sym_ids.get("Str").copied();
    let s_num = prog.sym_ids.get("Num").copied();
    let s_ext = prog.sym_ids.get("Ext").copied();
    let Val::Con(cid) = v else { return "?".to_string() };
    let node = &store.cons[cid as usize];
    if Some(node.tag) == s_anon {
        return "A".to_string();
    }
    if Some(node.tag) == s_str && node.fields.len() == 2 {
        let mut out = String::from("S");
        out.push_str(&kc_name_key(prog, store, node.fields[0]));
        out.push('(');
        let mut cur = node.fields[1];
        let mut first = true;
        while let Val::Con(lcid) = cur {
            let lnode = &store.cons[lcid as usize];
            if lnode.tag != prog.s_cons || lnode.fields.len() != 2 {
                break;
            }
            if !first {
                out.push('_');
            }
            first = false;
            if let Val::Small(cp) = lnode.fields[0] {
                out.push_str(&cp.to_string());
            }
            cur = lnode.fields[1];
        }
        out.push(')');
        return out;
    }
    if Some(node.tag) == s_num && node.fields.len() == 2 {
        let mut out = String::from("N");
        out.push_str(&kc_name_key(prog, store, node.fields[0]));
        out.push('[');
        match node.fields[1] {
            Val::Small(k) => out.push_str(&k.to_string()),
            Val::Big(id) => out.push_str(&store.bigs[id as usize].to_dec_string()),
            _ => out.push('?'),
        }
        out.push(']');
        return out;
    }
    if Some(node.tag) == s_ext && node.fields.len() == 1 {
        let mut out = String::from("E");
        out.push_str(&kc_name_key(prog, store, node.fields[0]));
        return out;
    }
    "?".to_string()
}

fn cp_is_suspicious(cp: u32) -> bool {
    cp <= 0x1F
        || (0x7F..=0x9F).contains(&cp)
        || matches!(cp, 0x00AD | 0x034F | 0x061C | 0x180E | 0x2800 | 0x3164 | 0xFEFF | 0xFFA0 | 0xFFFC)
        || (0x115F..=0x1160).contains(&cp)
        || (0x17B4..=0x17B5).contains(&cp)
        || (0x200B..=0x200F).contains(&cp)
        || (0x202A..=0x202E).contains(&cp)
        || (0x2060..=0x2064).contains(&cp)
        || (0x2066..=0x2069).contains(&cp)
        || (0xE000..=0xF8FF).contains(&cp)
        || (0xF0000..=0xFFFFD).contains(&cp)
        || (0x100000..=0x10FFFD).contains(&cp)
}

fn kc_name_hygiene(prog: &Program, store: &Store, v: Val, issues: &mut Vec<u32>) {
    let s_str = prog.sym_ids.get("Str").copied();
    let s_num = prog.sym_ids.get("Num").copied();
    let Val::Con(cid) = v else { return };
    let node = &store.cons[cid as usize];
    if (Some(node.tag) == s_str || Some(node.tag) == s_num) && node.fields.len() == 2 {
        kc_name_hygiene(prog, store, node.fields[0], issues);
        if Some(node.tag) == s_str {
            let mut cur = node.fields[1];
            while let Val::Con(lcid) = cur {
                let lnode = &store.cons[lcid as usize];
                if lnode.tag != prog.s_cons {
                    break;
                }
                if let Val::Small(cp) = lnode.fields[0] {
                    let u = cp as u32;
                    if cp_is_suspicious(u) && !issues.contains(&u) {
                        issues.push(u);
                    }
                }
                cur = lnode.fields[1];
            }
        }
    }
}

fn kc_canon_level(prog: &Program, store: &Store, v: Val, out: &mut String) {
    let Val::Con(cid) = v else { out.push('?'); return };
    let node = &store.cons[cid as usize];
    match prog.sym_names[node.tag as usize].as_str() {
        "Zero" => out.push('0'),
        "Succ" => {
            out.push_str("(S ");
            kc_canon_level(prog, store, node.fields[0], out);
            out.push(')');
        }
        "Max" => {
            out.push_str("(max ");
            kc_canon_level(prog, store, node.fields[0], out);
            out.push(' ');
            kc_canon_level(prog, store, node.fields[1], out);
            out.push(')');
        }
        "IMax" => {
            out.push_str("(imax ");
            kc_canon_level(prog, store, node.fields[0], out);
            out.push(' ');
            kc_canon_level(prog, store, node.fields[1], out);
            out.push(')');
        }
        "Param" => {
            out.push_str("(param ");
            out.push_str(&kc_name_to_str(prog, store, node.fields[0], true));
            out.push(')');
        }
        _ => out.push('?'),
    }
}

fn put_int_val(store: &Store, v: Val, out: &mut String) {
    match v {
        Val::Small(n) => out.push_str(&n.to_string()),
        Val::Big(id) => out.push_str(&store.bigs[id as usize].to_dec_string()),
        _ => out.push('?'),
    }
}

fn kc_canon_expr(prog: &Program, store: &Store, v: Val, out: &mut String) {
    let Val::Con(cid) = v else { out.push('?'); return };
    let node = &store.cons[cid as usize];
    match prog.sym_names[node.tag as usize].as_str() {
        "BVar" => {
            out.push('#');
            put_int_val(store, node.fields[0], out);
        }
        "FVar" => {
            out.push('$');
            put_int_val(store, node.fields[0], out);
        }
        "Sort" => {
            out.push_str("(Sort ");
            kc_canon_level(prog, store, node.fields[0], out);
            out.push(')');
        }
        "Const" => {
            out.push_str("(const ");
            out.push_str(&kc_name_to_str(prog, store, node.fields[0], true));
            let mut ls = node.fields[1];
            while let Val::Con(lcid) = ls {
                let lnode = &store.cons[lcid as usize];
                if lnode.tag != prog.s_cons {
                    break;
                }
                out.push(' ');
                kc_canon_level(prog, store, lnode.fields[0], out);
                ls = lnode.fields[1];
            }
            out.push(')');
        }
        "App" => {
            out.push('(');
            kc_canon_expr(prog, store, node.fields[0], out);
            out.push(' ');
            kc_canon_expr(prog, store, node.fields[1], out);
            out.push(')');
        }
        "Lam" => {
            out.push_str("(lam ");
            kc_canon_expr(prog, store, node.fields[0], out);
            out.push(' ');
            kc_canon_expr(prog, store, node.fields[1], out);
            out.push(')');
        }
        "Pi" => {
            out.push_str("(pi ");
            kc_canon_expr(prog, store, node.fields[0], out);
            out.push(' ');
            kc_canon_expr(prog, store, node.fields[1], out);
            out.push(')');
        }
        "Let" => {
            out.push_str("(let ");
            kc_canon_expr(prog, store, node.fields[0], out);
            out.push(' ');
            kc_canon_expr(prog, store, node.fields[1], out);
            out.push(' ');
            kc_canon_expr(prog, store, node.fields[2], out);
            out.push(')');
        }
        "NatLit" => {
            out.push_str("(nat ");
            put_int_val(store, node.fields[0], out);
            out.push(')');
        }
        "StrLit" => {
            out.push_str("(str \"");
            let mut cs = node.fields[0];
            while let Val::Con(lcid) = cs {
                let lnode = &store.cons[lcid as usize];
                if lnode.tag != prog.s_cons {
                    break;
                }
                let cp = if let Val::Small(k) = lnode.fields[0] { k as u32 } else { 0 };
                if (0x20..=0x7E).contains(&cp) && cp != 0x22 && cp != 0x5C {
                    out.push(char::from_u32(cp).unwrap());
                } else {
                    out.push_str(&format!("\\u{{{:x}}}", cp));
                }
                cs = lnode.fields[1];
            }
            out.push_str("\")");
        }
        "Proj" => {
            out.push_str("(proj ");
            out.push_str(&kc_name_to_str(prog, store, node.fields[0], true));
            out.push(' ');
            put_int_val(store, node.fields[1], out);
            out.push(' ');
            kc_canon_expr(prog, store, node.fields[2], out);
            out.push(')');
        }
        _ => out.push('?'),
    }
}

fn kc_canon_constant(prog: &Program, store: &Store, cval: Val) -> String {
    let Val::Con(cid) = cval else { return "?".to_string() };
    let co = &store.cons[cid as usize];
    let (name, kind, ups, ty, val) = (co.fields[0], co.fields[1], co.fields[2], co.fields[3], co.fields[4]);
    let Val::Con(kid) = kind else { return "?".to_string() };
    let ko = &store.cons[kid as usize];
    let kstr = prog.sym_names[ko.tag as usize].as_str();
    let mut out = String::new();
    out.push_str(match kstr {
        "AxiomK" => "axiom",
        "ThmK" => "theorem",
        "OpaqueK" => "opaque",
        "DefK" => "def",
        "InductiveK" => "inductive",
        "CtorK" => "ctor",
        "RecK" => "recursor",
        "QuotK" => "quot",
        _ => "?",
    });
    out.push(' ');
    out.push_str(&kc_name_to_str(prog, store, name, true));
    if let Val::Con(ucid) = ups {
        if store.cons[ucid as usize].tag == prog.s_cons {
            out.push_str(" [");
            let mut cur = ups;
            let mut first = true;
            while let Val::Con(lcid) = cur {
                let lnode = &store.cons[lcid as usize];
                if lnode.tag != prog.s_cons {
                    break;
                }
                if !first {
                    out.push(' ');
                }
                first = false;
                out.push_str(&kc_name_to_str(prog, store, lnode.fields[0], true));
                cur = lnode.fields[1];
            }
            out.push(']');
        }
    }
    if kstr == "InductiveK" && ko.fields.len() >= 2 {
        out.push_str(" (params=");
        put_int_val(store, ko.fields[0], &mut out);
        out.push_str(" indices=");
        put_int_val(store, ko.fields[1], &mut out);
        out.push(')');
    } else if kstr == "CtorK" && ko.fields.len() >= 4 {
        out.push_str(" (induct=");
        out.push_str(&kc_name_to_str(prog, store, ko.fields[0], true));
        out.push_str(" cidx=");
        put_int_val(store, ko.fields[1], &mut out);
        out.push_str(" params=");
        put_int_val(store, ko.fields[2], &mut out);
        out.push_str(" fields=");
        put_int_val(store, ko.fields[3], &mut out);
        out.push(')');
    } else if kstr == "RecK" && !ko.fields.is_empty() {
        out.push_str(" (induct=");
        out.push_str(&kc_name_to_str(prog, store, ko.fields[0], true));
        out.push(')');
    }
    out.push_str(" : ");
    kc_canon_expr(prog, store, ty, &mut out);
    if kstr == "DefK" {
        if let Val::Con(vcid) = val {
            let vo = &store.cons[vcid as usize];
            if prog.sym_names[vo.tag as usize] == "Some" && !vo.fields.is_empty() {
                out.push_str(" := ");
                kc_canon_expr(prog, store, vo.fields[0], &mut out);
            }
        }
    }
    out
}

fn collect_env_index(prog: &Program, store: &Store, tree: Val, idx: &mut HashMap<String, Val>, by_str: &mut HashMap<String, Val>) {
    let mut stk = vec![tree];
    while let Some(cur) = stk.pop() {
        let Val::Con(cid) = cur else { continue };
        let node = &store.cons[cid as usize];
        if prog.sym_names[node.tag as usize] != "Node" || node.fields.len() < 5 {
            continue;
        }
        stk.push(node.fields[4]);
        let key_val = node.fields[2];
        let cval = node.fields[3];
        idx.insert(kc_name_key(prog, store, key_val), cval);
        by_str.insert(kc_name_to_str(prog, store, key_val, false), cval);
        by_str.insert(kc_name_to_str(prog, store, key_val, true), cval);
        stk.push(node.fields[1]);
    }
}

fn show_declaration(
    prog: &Program,
    store: &Store,
    env: Val,
    target_str: &str,
    hashes: bool,
    strict_names: bool,
) -> i32 {
    let Val::Con(ecid) = env else {
        eprintln!("error: invalid environment");
        return 3;
    };
    let tree = store.cons[ecid as usize].fields[0];
    let mut env_idx = HashMap::new();
    let mut by_str = HashMap::new();
    collect_env_index(prog, store, tree, &mut env_idx, &mut by_str);
    let Some(&tval) = by_str.get(target_str) else {
        eprintln!("error: declaration {} not found in checked environment", target_str);
        return 1;
    };
    let Val::Con(tcid) = tval else { return 3 };
    let tname = store.cons[tcid as usize].fields[0];

    let mut visited: HashSet<String> = HashSet::new();
    let mut order: Vec<Val> = Vec::new();

    fn walk_expr(
        prog: &Program,
        store: &Store,
        e: Val,
        env_idx: &HashMap<String, Val>,
        visited: &mut HashSet<String>,
        order: &mut Vec<Val>,
    ) {
        let Val::Con(cid) = e else { return };
        let node = &store.cons[cid as usize];
        match prog.sym_names[node.tag as usize].as_str() {
            "Const" => visit_name(prog, store, node.fields[0], env_idx, visited, order),
            "App" | "Lam" | "Pi" => {
                walk_expr(prog, store, node.fields[0], env_idx, visited, order);
                walk_expr(prog, store, node.fields[1], env_idx, visited, order);
            }
            "Let" => {
                walk_expr(prog, store, node.fields[0], env_idx, visited, order);
                walk_expr(prog, store, node.fields[1], env_idx, visited, order);
                walk_expr(prog, store, node.fields[2], env_idx, visited, order);
            }
            "Proj" => {
                visit_name(prog, store, node.fields[0], env_idx, visited, order);
                walk_expr(prog, store, node.fields[2], env_idx, visited, order);
            }
            _ => {}
        }
    }

    fn visit_name(
        prog: &Program,
        store: &Store,
        name: Val,
        env_idx: &HashMap<String, Val>,
        visited: &mut HashSet<String>,
        order: &mut Vec<Val>,
    ) {
        let k = kc_name_key(prog, store, name);
        if !visited.insert(k.clone()) {
            return;
        }
        let Some(&cval) = env_idx.get(&k) else { return };
        let Val::Con(cid) = cval else { return };
        let co = &store.cons[cid as usize];
        walk_expr(prog, store, co.fields[3], env_idx, visited, order);
        if let Val::Con(kid) = co.fields[1] {
            let ko = &store.cons[kid as usize];
            match prog.sym_names[ko.tag as usize].as_str() {
                "DefK" => {
                    if let Val::Con(vid) = co.fields[4] {
                        let vo = &store.cons[vid as usize];
                        if prog.sym_names[vo.tag as usize] == "Some" {
                            walk_expr(prog, store, vo.fields[0], env_idx, visited, order);
                        }
                    }
                }
                "InductiveK" if ko.fields.len() >= 4 => {
                    for &list_field in &[ko.fields[2], ko.fields[3]] {
                        let mut xs = list_field;
                        while let Val::Con(lcid) = xs {
                            let lnode = &store.cons[lcid as usize];
                            if lnode.tag != prog.s_cons {
                                break;
                            }
                            visit_name(prog, store, lnode.fields[0], env_idx, visited, order);
                            xs = lnode.fields[1];
                        }
                    }
                }
                "CtorK" | "RecK" if !ko.fields.is_empty() => {
                    visit_name(prog, store, ko.fields[0], env_idx, visited, order);
                }
                _ => {}
            }
        }
        order.push(cval);
    }

    visit_name(prog, store, tname, &env_idx, &mut visited, &mut order);
    let n_closure = order.len().saturating_sub(1);
    let mut hygiene_hit = false;
    let mut block = String::new();

    let mut check_hygiene = |nm: Val| {
        let mut issues = Vec::new();
        kc_name_hygiene(prog, store, nm, &mut issues);
        if !issues.is_empty() {
            hygiene_hit = true;
            let cn = kc_name_to_str(prog, store, nm, true);
            eprint!("WARNING [name-hygiene]: suspicious character{}", if issues.len() == 1 { "" } else { "s" });
            for cp in issues {
                eprint!(" U+{:04X}", cp);
            }
            eprintln!(" in name {}", cn);
        }
    };

    println!("=== CLOSURE ({} declarations) ===", n_closure);
    for &cval in &order {
        if cval == tval {
            continue;
        }
        let Val::Con(cid) = cval else { continue };
        check_hygiene(store.cons[cid as usize].fields[0]);
        let line = kc_canon_constant(prog, store, cval);
        block.push_str(&line);
        block.push('\n');
        println!("{}", line);
        if hashes {
            println!("  sha256: {}", sha256_hex(line.as_bytes()));
        }
    }

    println!("=== TARGET ===");
    check_hygiene(tname);
    let tline = kc_canon_constant(prog, store, tval);
    block.push_str(&tline);
    block.push('\n');
    println!("{}", tline);
    if hashes {
        println!("  sha256: {}", sha256_hex(tline.as_bytes()));
    }

    let mut axs: Vec<(String, Val)> = Vec::new();
    let mut ax_cur = store.cons[tcid as usize].fields[7];
    while let Val::Con(lcid) = ax_cur {
        let lnode = &store.cons[lcid as usize];
        if lnode.tag != prog.s_cons {
            break;
        }
        let an = lnode.fields[0];
        if let Val::Con(acid) = an {
            if prog.sym_names[store.cons[acid as usize].tag as usize] != "Ext" {
                let ak = kc_name_key(prog, store, an);
                if let Some(&acval) = env_idx.get(&ak) {
                    axs.push((kc_name_to_str(prog, store, an, true), acval));
                }
            }
        }
        ax_cur = lnode.fields[1];
    }
    axs.sort_by(|a, b| a.0.cmp(&b.0));

    println!("=== AXIOMS ({}) ===", axs.len());
    for (_, acval) in &axs {
        let Val::Con(acid) = *acval else { continue };
        let an = store.cons[acid as usize].fields[0];
        check_hygiene(an);
        let aline = kc_canon_constant(prog, store, *acval);
        let raw = kc_name_to_str(prog, store, an, false);
        let std_p = matches!(raw.as_str(), "propext" | "Quot.sound" | "Classical.choice");
        block.push_str(&aline);
        block.push('\n');
        println!("{} [{}]", aline, if std_p { "standard" } else { "non-standard" });
        if hashes {
            println!("  sha256: {}", sha256_hex(aline.as_bytes()));
        }
    }
    if hashes {
        println!("STATEMENT_SHA256: {}", sha256_hex(block.as_bytes()));
    }
    if strict_names && hygiene_hit { 1 } else { 0 }
}

fn decl_failed_dep(prog: &Program, store: &Store, failed: &HashMap<String, u8>, root: Val) -> u8 {
    let mut worst = 0u8;
    let mut stk = vec![root];
    while let Some(cur) = stk.pop() {
        let Val::Con(cid) = cur else { continue };
        let node = &store.cons[cid as usize];
        if prog.sym_names[node.tag as usize] == "Const" && !node.fields.is_empty() {
            let k = kc_name_key(prog, store, node.fields[0]);
            if let Some(&st) = failed.get(&k) {
                if st > worst {
                    worst = st;
                }
            }
        } else {
            for &f in &node.fields {
                if matches!(f, Val::Con(_)) {
                    stk.push(f);
                }
            }
        }
    }
    worst
}

fn run_check_export(
    prog: &Program,
    store: &mut Store,
    path: &str,
    fuel: u64,
    progress: bool,
    emit_tsv: bool,
    restrict_axioms: bool,
    allowed_axioms: &[String],
    show_name: Option<&str>,
    hashes: bool,
    strict_names: bool,
) -> i32 {
    let t_start = Instant::now();
    let file = match fs::File::open(path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("cannot open {}: {}", path, e);
            return 4;
        }
    };
    let mut reader = io::BufReader::new(file);
    let mut line_buf: Vec<u8> = Vec::new();

    // Header line
    line_buf.clear();
    let n1 = reader.read_until(b'\n', &mut line_buf).unwrap_or(0);
    if n1 == 0 {
        if emit_tsv {
            print!("VERDICT\t?\tREJECTED\tMALFORMED\t\nCOUNT\t1\n");
            return 1;
        }
        println!("RESULT REJECTED [malformed] (empty file)");
        return 1;
    }
    if line_buf.last() == Some(&b'\n') {
        line_buf.pop();
    }
    let line1 = store.json_line(prog, &line_buf);
    let mut st = match store.run(prog, "read-header", &[line1], fuel) {
        Ok(RunResult::Value(v)) => v,
        Ok(RunResult::Abort(tag, _)) => {
            let tname = if let Val::Con(cid) = tag {
                prog.sym_names[store.cons[cid as usize].tag as usize].as_str()
            } else {
                ""
            };
            if tname == "Unsupported" {
                if emit_tsv {
                    print!("VERDICT\t?\tUNKNOWN\tUNSUPPORTED\t\nCOUNT\t1\n");
                    return 2;
                }
                println!("RESULT UNKNOWN [unsupported] (header version)");
                return 2;
            }
            if emit_tsv {
                print!("VERDICT\t?\tREJECTED\tMALFORMED\t\nCOUNT\t1\n");
                return 1;
            }
            println!("RESULT REJECTED [malformed] (header)");
            return 1;
        }
        Err(_) => return 3,
    };

    // Read lines in chunks of 20,000
    let mut line_no: i64 = 2;
    loop {
        let mut chunk_vals = Vec::new();
        for _ in 0..20_000 {
            line_buf.clear();
            let nb = reader.read_until(b'\n', &mut line_buf).unwrap_or(0);
            if nb == 0 {
                break;
            }
            if line_buf.last() == Some(&b'\n') {
                line_buf.pop();
            }
            chunk_vals.push(store.json_line(prog, &line_buf));
        }
        if chunk_vals.is_empty() {
            break;
        }
        let n_chunk = chunk_vals.len() as i64;
        let jlist = store.mk_list(prog.s_cons, &chunk_vals);
        match store.run(prog, "read-lines", &[jlist, Val::Small(line_no), st], fuel) {
            Ok(RunResult::Value(v)) => st = v,
            Ok(RunResult::Abort(tag, payload)) => {
                let tname = if let Val::Con(cid) = tag {
                    prog.sym_names[store.cons[cid as usize].tag as usize].as_str()
                } else {
                    ""
                };
                if tname == "Reject" || tname == "Malformed" {
                    let bad_ln = if let Val::Small(k) = payload { k } else { line_no };
                    if emit_tsv {
                        print!("VERDICT\t?\tREJECTED\tMALFORMED\t\nCOUNT\t1\n");
                        return 1;
                    }
                    println!("RESULT REJECTED [malformed] (line {})", bad_ln);
                    return 1;
                }
                if emit_tsv {
                    print!("VERDICT\t?\tUNKNOWN\tRESOURCE\t\nCOUNT\t1\n");
                    return 2;
                }
                println!("RESULT UNKNOWN [resource/internal] (read-lines)");
                return 2;
            }
            Err(_) => return 3,
        }
        line_no += n_chunk;
    }

    let items = match store.run(prog, "read-items", &[st], fuel) {
        Ok(RunResult::Value(Val::Con(cid))) if prog.sym_names[store.cons[cid as usize].tag as usize] == "Items" => {
            store.cons[cid as usize].fields[0]
        }
        _ => {
            if emit_tsv {
                print!("VERDICT\t?\tUNKNOWN\tRESOURCE\t\nCOUNT\t1\n");
                return 2;
            }
            println!("RESULT UNKNOWN [resource/internal] (read-items)");
            return 2;
        }
    };
    let t_read = t_start.elapsed().as_secs_f64();

    let mut env = match store.run(prog, "empty-env", &[], fuel) {
        Ok(RunResult::Value(v)) => v,
        _ => return 3,
    };

    let t_check_start = Instant::now();
    let (mut n_acc, mut n_rej, mut n_unk, mut n_total) = (0u64, 0u64, 0u64, 0u64);
    let mut seen_axioms: HashSet<String> = HashSet::new();
    let mut failed: HashMap<String, u8> = HashMap::new();

    let mut cur = items;
    while let Val::Con(lcid) = cur {
        let lnode = store.cons[lcid as usize].clone();
        if lnode.tag != prog.s_cons || lnode.fields.len() != 2 {
            break;
        }
        let item = lnode.fields[0];
        cur = lnode.fields[1];
        n_total += 1;

        let Val::Con(icid) = item else {
            n_unk += 1;
            if emit_tsv {
                print!("VERDICT\t?\tUNKNOWN\tINTERNAL\t\n");
            }
            continue;
        };
        let inode = store.cons[icid as usize].clone();
        let itag = prog.sym_names[inode.tag as usize].clone();

        if itag == "Pending" {
            let pnames = inode.fields[0];
            let is_unsafe = if inode.fields.len() >= 2 {
                inode.fields[1] == store.v_true
            } else {
                false
            };
            let kind_mark = if is_unsafe { 2u8 } else { 1u8 };
            let mut first_key: Option<String> = None;
            let mut pcur = pnames;
            while let Val::Con(pcid) = pcur {
                let pnode = &store.cons[pcid as usize];
                if pnode.tag != prog.s_cons {
                    break;
                }
                let k = kc_name_key(prog, store, pnode.fields[0]);
                if first_key.is_none() {
                    first_key = Some(k.clone());
                }
                failed.insert(k, kind_mark);
                pcur = pnode.fields[1];
            }
            n_unk += 1;
            if emit_tsv {
                println!("VERDICT\t{}\tUNKNOWN\tUNSUPPORTED\t", first_key.unwrap_or_else(|| "?".to_string()));
            }
        } else if itag == "Check" {
            let vname = inode.fields[0];
            let inames = inode.fields[1];
            let decl = inode.fields[2];

            let mut any_reused = false;
            let mut in_keys = Vec::new();
            let mut icur = inames;
            while let Val::Con(ncid) = icur {
                let nnode = &store.cons[ncid as usize];
                if nnode.tag != prog.s_cons {
                    break;
                }
                let k = kc_name_key(prog, store, nnode.fields[0]);
                if failed.contains_key(&k) {
                    any_reused = true;
                }
                in_keys.push(k);
                icur = nnode.fields[1];
            }

            let (st_str, cat_str);
            let mut decl_ax: Vec<String> = Vec::new();
            let dep_fail = if any_reused { 0 } else { decl_failed_dep(prog, store, &failed, decl) };

            if any_reused {
                for k in in_keys {
                    failed.insert(k, 1);
                }
                n_rej += 1;
                st_str = "REJECTED";
                cat_str = "KERNEL-RULE";
            } else if dep_fail == 2 {
                for k in in_keys {
                    failed.insert(k, 1);
                }
                n_rej += 1;
                st_str = "REJECTED";
                cat_str = "KERNEL-RULE";
            } else if dep_fail == 1 {
                for k in in_keys {
                    failed.insert(k, 1);
                }
                n_unk += 1;
                st_str = "UNKNOWN";
                cat_str = "DEPENDENCY";
            } else {
                match store.run(prog, "check-declaration", &[env, decl], fuel) {
                    Ok(RunResult::Value(Val::Con(ok_id)))
                        if prog.sym_names[store.cons[ok_id as usize].tag as usize] == "Ok" =>
                    {
                        env = store.cons[ok_id as usize].fields[0];
                        match store.run(prog, "env-lookup", &[env, vname], fuel) {
                            Ok(RunResult::Value(Val::Con(some_id)))
                                if prog.sym_names[store.cons[some_id as usize].tag as usize] == "Some" =>
                            {
                                let cval = store.cons[some_id as usize].fields[0];
                                let Val::Con(ccid) = cval else { unreachable!() };
                                let mut policy_fail = false;
                                let mut ax = store.cons[ccid as usize].fields[7];
                                while let Val::Con(acid) = ax {
                                    let anode = &store.cons[acid as usize];
                                    if anode.tag != prog.s_cons {
                                        break;
                                    }
                                    let aitem = anode.fields[0];
                                    let is_ext = if let Val::Con(ecid) = aitem {
                                        prog.sym_names[store.cons[ecid as usize].tag as usize] == "Ext"
                                    } else {
                                        false
                                    };
                                    let aname = kc_name_to_str(prog, store, aitem, false);
                                    if !is_ext {
                                        seen_axioms.insert(aname.clone());
                                    }
                                    if emit_tsv {
                                        let akey = kc_name_key(prog, store, aitem);
                                        if !decl_ax.contains(&akey) {
                                            decl_ax.push(akey);
                                        }
                                    }
                                    if restrict_axioms {
                                        if is_ext || !allowed_axioms.iter().any(|x| x == &aname) {
                                            policy_fail = true;
                                        }
                                    }
                                    ax = anode.fields[1];
                                }
                                if policy_fail {
                                    n_rej += 1;
                                    st_str = "REJECTED";
                                    cat_str = "AXIOM-POLICY";
                                } else {
                                    n_acc += 1;
                                    st_str = "ACCEPTED";
                                    cat_str = "OK";
                                }
                            }
                            _ => {
                                for k in in_keys {
                                    failed.insert(k, 1);
                                }
                                n_unk += 1;
                                st_str = "UNKNOWN";
                                cat_str = "INTERNAL";
                            }
                        }
                    }
                    Ok(RunResult::Abort(Val::Con(ab_id), _)) => {
                        for k in in_keys {
                            failed.insert(k, 1);
                        }
                        match prog.sym_names[store.cons[ab_id as usize].tag as usize].as_str() {
                            "Reject" => {
                                n_rej += 1;
                                st_str = "REJECTED";
                                cat_str = "KERNEL-RULE";
                            }
                            "Malformed" => {
                                n_rej += 1;
                                st_str = "REJECTED";
                                cat_str = "MALFORMED";
                            }
                            "Unsupported" => {
                                n_unk += 1;
                                st_str = "UNKNOWN";
                                cat_str = "UNSUPPORTED";
                            }
                            "OutOfFuel" => {
                                n_unk += 1;
                                st_str = "UNKNOWN";
                                cat_str = "RESOURCE";
                            }
                            _ => {
                                n_unk += 1;
                                st_str = "UNKNOWN";
                                cat_str = "INTERNAL";
                            }
                        }
                    }
                    _ => {
                        for k in in_keys {
                            failed.insert(k, 1);
                        }
                        n_unk += 1;
                        st_str = "UNKNOWN";
                        cat_str = "INTERNAL";
                    }
                }
            }
            if emit_tsv {
                decl_ax.sort();
                let vkey = kc_name_key(prog, store, vname);
                println!("VERDICT\t{}\t{}\t{}\t{}", vkey, st_str, cat_str, decl_ax.join(","));
            }
        }
        if progress && (n_total % 5000 == 0) {
            eprintln!(
                "[kc-rt] {} decls: {} acc, {} rej, {} unk ({:.1}s)",
                n_total,
                n_acc,
                n_rej,
                n_unk,
                t_check_start.elapsed().as_secs_f64()
            );
        }
    }

    if emit_tsv {
        println!("COUNT\t{}", n_total);
        return if n_total == 0 {
            2
        } else if n_rej > 0 {
            1
        } else if n_unk > 0 {
            2
        } else {
            0
        };
    }

    if !seen_axioms.is_empty() {
        let mut sorted: Vec<String> = seen_axioms.into_iter().collect();
        sorted.sort();
        println!("AXIOMS: {}", sorted.join(", "));
    } else {
        println!("AXIOMS: none");
    }
    let t_check = t_check_start.elapsed().as_secs_f64();
    let t_all = t_start.elapsed().as_secs_f64();
    let verdict = if n_total == 0 {
        "UNKNOWN"
    } else if n_rej > 0 {
        "REJECTED"
    } else if n_unk > 0 {
        "UNKNOWN"
    } else {
        "ACCEPTED"
    };
    println!(
        "RESULT {} ({} accepted, {} rejected, {} unknown) in {:.2}s (read {:.2}s, check {:.2}s)",
        verdict, n_acc, n_rej, n_unk, t_all, t_read, t_check
    );
    let rc = if n_total == 0 {
        2
    } else if n_rej > 0 {
        1
    } else if n_unk > 0 {
        2
    } else {
        0
    };
    if let Some(sname) = show_name {
        if rc == 0 {
            return show_declaration(prog, store, env, sname, hashes, strict_names);
        }
    }
    rc
}

// =====================================================================
// (h) Command Line
// =====================================================================

fn run_cli() -> i32 {
    let argv: Vec<String> = env::args().skip(1).collect();
    let mut files: Vec<String> = Vec::new();
    let mut call_fn: Option<String> = None;
    let mut args_text = String::new();
    let mut args_file: Option<String> = None;
    let mut json_file: Option<String> = None;
    let mut check_export: Option<String> = None;
    let mut show_name: Option<String> = None;
    let mut fuel: u64 = DEFAULT_FUEL;
    let mut show_time = false;
    let mut progress = false;
    let mut emit_tsv = false;
    let mut restrict_axioms = false;
    let mut allowed_axioms: Vec<String> = Vec::new();
    let mut hashes = false;
    let mut strict_names = false;

    let mut i = 0;
    while i < argv.len() {
        match argv[i].as_str() {
            "--call" if i + 1 < argv.len() => {
                call_fn = Some(argv[i + 1].clone());
                i += 2;
            }
            "--args" if i + 1 < argv.len() => {
                args_text = argv[i + 1].clone();
                i += 2;
            }
            "--args-file" if i + 1 < argv.len() => {
                args_file = Some(argv[i + 1].clone());
                i += 2;
            }
            "--json-file" if i + 1 < argv.len() => {
                json_file = Some(argv[i + 1].clone());
                i += 2;
            }
            "--check-export" if i + 1 < argv.len() => {
                check_export = Some(argv[i + 1].clone());
                i += 2;
            }
            "--certify-export" if i + 1 < argv.len() => {
                check_export = Some(argv[i + 1].clone());
                emit_tsv = true;
                i += 2;
            }
            "--show" if i + 1 < argv.len() => {
                show_name = Some(argv[i + 1].clone());
                i += 2;
            }
            "--fuel" if i + 1 < argv.len() => {
                let parsed: i64 = argv[i + 1].parse().unwrap_or(0);
                fuel = if parsed <= 0 { 0 } else { parsed as u64 };
                i += 2;
            }
            "--jobs" if i + 1 < argv.len() => {
                i += 2;
            }
            "--time" => {
                show_time = true;
                i += 1;
            }
            "--progress" => {
                progress = true;
                i += 1;
            }
            "--hashes" => {
                hashes = true;
                i += 1;
            }
            "--strict-names" => {
                strict_names = true;
                i += 1;
            }
            "--no-axioms" => {
                restrict_axioms = true;
                i += 1;
            }
            "--allow-standard-axioms" => {
                restrict_axioms = true;
                for std_ax in ["propext", "Quot.sound", "Classical.choice"] {
                    if !allowed_axioms.iter().any(|x| x == std_ax) {
                        allowed_axioms.push(std_ax.to_string());
                    }
                }
                i += 1;
            }
            "--allow-axioms" if i + 1 < argv.len() => {
                restrict_axioms = true;
                for tok in argv[i + 1].split(',') {
                    if !tok.is_empty() && !allowed_axioms.iter().any(|x| x == tok) {
                        allowed_axioms.push(tok.to_string());
                    }
                }
                i += 2;
            }
            other => {
                files.push(other.to_string());
                i += 1;
            }
        }
    }

    if call_fn.is_none() && check_export.is_none() {
        let _ = writeln!(
            io::stderr(),
            "usage: kc-interp-rt PROGRAM.kc... (--call FN ... | --check-export FILE.ndjson ...)"
        );
        return 1;
    }

    let mut prog = Program::new();
    if let Err(e) = prog.load_files(&files) {
        let _ = writeln!(io::stderr(), "{}", e);
        println!("(static-error)");
        return 0;
    }
    let mut store = Store::new(&prog);

    if let Some(exp_path) = check_export {
        return run_check_export(
            &prog,
            &mut store,
            &exp_path,
            fuel,
            progress,
            emit_tsv,
            restrict_axioms,
            &allowed_axioms,
            show_name.as_deref(),
            hashes,
            strict_names,
        );
    }

    let fn_name = call_fn.unwrap();
    let raw_args = if let Some(af) = args_file {
        match fs::read_to_string(&af) {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(io::stderr(), "{}", e);
                println!("(static-error)");
                return 0;
            }
        }
    } else {
        args_text
    };

    let mut args = match store.parse_arg_values(&mut prog, &raw_args) {
        Ok(a) => a,
        Err(e) => {
            let _ = writeln!(io::stderr(), "{}", e);
            println!("(static-error)");
            return 0;
        }
    };

    if let Some(jf) = json_file {
        match fs::read(&jf) {
            Ok(bytes) => {
                let jval = store.json_lines(&prog, &bytes);
                args.push(jval);
            }
            Err(e) => {
                let _ = writeln!(io::stderr(), "{}", e);
                println!("(static-error)");
                return 0;
            }
        }
    }

    // Entry static check (C-10)
    if let Err(e) = store.run(&prog, &fn_name, &args, 0) {
        let _ = writeln!(io::stderr(), "{}", e);
        println!("(static-error)");
        return 0;
    }

    let t0 = Instant::now();
    let res = match store.run(&prog, &fn_name, &args, fuel) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(io::stderr(), "{}", e);
            println!("(static-error)");
            return 0;
        }
    };
    if show_time {
        let _ = writeln!(io::stderr(), "eval-seconds {:.6}", t0.elapsed().as_secs_f64());
    }
    println!("{}", store.format_result(&prog, &res));
    0
}

fn main() {
    let code = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(run_cli)
        .and_then(|h| h.join().map_err(|_| io::Error::other("panic")))
        .unwrap_or(3);
    std::process::exit(code);
}
