#![forbid(unsafe_code)]
//! kc/ref-rs: Minimal, zero-unsafe, zero-dependency, Aeneas-friendly Rust
//! reference interpreter for the KC kernel calculus (IP-8 Stage 1 / O-INT-1).
//!
//! Matches doc/design/calculus.md §§1-4, §10 (C-1..C-14), §11 byte-for-byte
//! against kc/ref/interp.lisp, kc/ref/interp.py, and kc/ref/interp.c.

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::rc::Rc;
use std::time::Instant;

const DEFAULT_FUEL: i64 = 10_000_000_000;
const BUILTIN: &str =
    "(data Bool (False) (True)) (data List (Nil) (Cons head tail)) (data Fault (TypeError) (MatchFailure) (OutOfFuel))";

// =========================================================================
// Arbitrary-precision signed integer (zero external crates, exact floor div/mod)
// =========================================================================
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct BigInt {
    neg: bool,
    limbs: Vec<u32>, // little-endian base 2^32, no trailing zeros
}

impl BigInt {
    fn zero() -> Self {
        BigInt { neg: false, limbs: Vec::new() }
    }
    fn from_u64(mag: u64) -> Self {
        if mag == 0 {
            return Self::zero();
        }
        let lo = mag as u32;
        let hi = (mag >> 32) as u32;
        let limbs = if hi != 0 { vec![lo, hi] } else { vec![lo] };
        BigInt { neg: false, limbs }
    }
    fn norm(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }
    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }
    fn parse_dec(s: &str) -> Result<Self, String> {
        let bytes = s.as_bytes();
        if bytes.is_empty() {
            return Err("empty int".into());
        }
        let mut i = 0;
        let mut neg = false;
        if bytes[0] == b'-' {
            neg = true;
            i = 1;
        }
        if i >= bytes.len() {
            return Err("bad int".into());
        }
        let mut limbs: Vec<u32> = Vec::new();
        while i < bytes.len() {
            let c = bytes[i];
            if !c.is_ascii_digit() {
                return Err("bad int digit".into());
            }
            let d = (c - b'0') as u64;
            let mut carry = d;
            for l in limbs.iter_mut() {
                let v = (*l as u64) * 10 + carry;
                *l = v as u32;
                carry = v >> 32;
            }
            if carry != 0 {
                limbs.push(carry as u32);
            }
            i += 1;
        }
        let mut out = BigInt { neg, limbs };
        out.norm();
        Ok(out)
    }
    fn to_dec_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut tmp = self.limbs.clone();
        let mut chunks: Vec<u32> = Vec::new();
        while !tmp.is_empty() {
            let mut rem: u64 = 0;
            for idx in (0..tmp.len()).rev() {
                let cur = (rem << 32) | (tmp[idx] as u64);
                tmp[idx] = (cur / 1_000_000_000) as u32;
                rem = cur % 1_000_000_000;
            }
            while tmp.last() == Some(&0) {
                tmp.pop();
            }
            chunks.push(rem as u32);
        }
        let mut out = String::new();
        if self.neg {
            out.push('-');
        }
        if let Some(&top) = chunks.last() {
            out.push_str(&top.to_string());
            for &c in chunks[..chunks.len() - 1].iter().rev() {
                out.push_str(&format!("{:09}", c));
            }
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
    fn cmp_signed(&self, other: &Self) -> std::cmp::Ordering {
        if self.neg != other.neg {
            return if self.neg {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            };
        }
        let c = Self::cmp_mag(&self.limbs, &other.limbs);
        if self.neg { c.reverse() } else { c }
    }
    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let m = a.len().max(b.len());
        let mut r = Vec::with_capacity(m + 1);
        let mut carry: u64 = 0;
        for i in 0..m {
            let av = if i < a.len() { a[i] as u64 } else { 0 };
            let bv = if i < b.len() { b[i] as u64 } else { 0 };
            let s = av + bv + carry;
            r.push(s as u32);
            carry = s >> 32;
        }
        if carry != 0 {
            r.push(carry as u32);
        }
        r
    }
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        // Precondition: a >= b
        let mut r = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = if i < b.len() { b[i] as i64 } else { 0 };
            let mut d = av - bv - borrow;
            if d < 0 {
                d += 1_i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.push(d as u32);
        }
        while r.last() == Some(&0) {
            r.pop();
        }
        r
    }
    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut r = vec![0u32; a.len() + b.len()];
        for i in 0..a.len() {
            let mut carry: u64 = 0;
            let ai = a[i] as u64;
            for j in 0..b.len() {
                let p = ai * (b[j] as u64) + (r[i + j] as u64) + carry;
                r[i + j] = p as u32;
                carry = p >> 32;
            }
            r[i + b.len()] = carry as u32;
        }
        while r.last() == Some(&0) {
            r.pop();
        }
        r
    }
    fn divmod_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        if Self::cmp_mag(a, b) == std::cmp::Ordering::Less {
            return (Vec::new(), a.to_vec());
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            for i in (0..a.len()).rev() {
                let cur = (rem << 32) | (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem != 0 { vec![rem as u32] } else { Vec::new() };
            return (q, r);
        }
        // Knuth Algorithm D
        let n = b.len();
        let m = a.len() - n;
        let s = b[n - 1].leading_zeros();
        let mut v = vec![0u32; n];
        let mut u = vec![0u32; a.len() + 1];
        if s > 0 {
            for i in (1..n).rev() {
                v[i] = (b[i] << s) | (b[i - 1] >> (32 - s));
            }
            v[0] = b[0] << s;
            u[a.len()] = a[a.len() - 1] >> (32 - s);
            for i in (1..a.len()).rev() {
                u[i] = (a[i] << s) | (a[i - 1] >> (32 - s));
            }
            u[0] = a[0] << s;
        } else {
            v.copy_from_slice(b);
            u[..a.len()].copy_from_slice(a);
        }
        let mut q = vec![0u32; m + 1];
        let vn1 = v[n - 1] as u64;
        let vn2 = v[n - 2] as u64;
        for j in (0..=m).rev() {
            let top = ((u[j + n] as u64) << 32) | (u[j + n - 1] as u64);
            let mut qhat = top / vn1;
            let mut rhat = top % vn1;
            while qhat >= (1u64 << 32)
                || qhat * vn2 > ((rhat << 32) | (u[j + n - 2] as u64))
            {
                qhat -= 1;
                rhat += vn1;
                if rhat >= (1u64 << 32) {
                    break;
                }
            }
            let mut borrow: i128 = 0;
            for i in 0..n {
                let p = (qhat as u128) * (v[i] as u128);
                let t = (u[j + i] as i128) - ((p & 0xFFFF_FFFF) as i128) - borrow;
                u[j + i] = (t & 0xFFFF_FFFF) as u32;
                borrow = ((p >> 32) as i128) - (t >> 32);
            }
            let t = (u[j + n] as i128) - borrow;
            u[j + n] = (t & 0xFFFF_FFFF) as u32;
            if t < 0 {
                qhat -= 1;
                let mut carry: u64 = 0;
                for i in 0..n {
                    let sum = (u[j + i] as u64) + (v[i] as u64) + carry;
                    u[j + i] = sum as u32;
                    carry = sum >> 32;
                }
                u[j + n] = u[j + n].wrapping_add(carry as u32);
            }
            q[j] = qhat as u32;
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        let mut r = vec![0u32; n];
        if s > 0 {
            for i in 0..n - 1 {
                r[i] = (u[i] >> s) | (u[i + 1] << (32 - s));
            }
            r[n - 1] = u[n - 1] >> s;
        } else {
            r.copy_from_slice(&u[..n]);
        }
        while r.last() == Some(&0) {
            r.pop();
        }
        (q, r)
    }
    fn add(&self, other: &Self) -> Self {
        let mut out = if self.neg == other.neg {
            BigInt { neg: self.neg, limbs: Self::add_mag(&self.limbs, &other.limbs) }
        } else {
            match Self::cmp_mag(&self.limbs, &other.limbs) {
                std::cmp::Ordering::Greater | std::cmp::Ordering::Equal => {
                    BigInt { neg: self.neg, limbs: Self::sub_mag(&self.limbs, &other.limbs) }
                }
                std::cmp::Ordering::Less => {
                    BigInt { neg: other.neg, limbs: Self::sub_mag(&other.limbs, &self.limbs) }
                }
            }
        };
        out.norm();
        out
    }
    fn sub(&self, other: &Self) -> Self {
        let mut neg_other = other.clone();
        if !neg_other.is_zero() {
            neg_other.neg = !neg_other.neg;
        }
        self.add(&neg_other)
    }
    fn mul(&self, other: &Self) -> Self {
        let mut out = BigInt {
            neg: self.neg != other.neg,
            limbs: Self::mul_mag(&self.limbs, &other.limbs),
        };
        out.norm();
        out
    }
    fn floor_divmod(&self, other: &Self) -> (Self, Self) {
        let (mut qm, mut rm) = Self::divmod_mag(&self.limbs, &other.limbs);
        let diff_sign = self.neg != other.neg;
        if diff_sign && !rm.is_empty() {
            qm = Self::add_mag(&qm, &[1]);
            rm = Self::sub_mag(&other.limbs, &rm);
        }
        let mut q = BigInt { neg: diff_sign, limbs: qm };
        let mut r = BigInt { neg: other.neg, limbs: rm };
        q.norm();
        r.norm();
        (q, r)
    }
}

// =========================================================================
// (a) Reader & S-expressions
// =========================================================================
#[derive(Clone, Debug)]
enum Sexpr {
    Sym(String),
    Int(BigInt),
    Str(String),
    List(Vec<Sexpr>),
}

fn read_source(text: &str) -> Result<Vec<Sexpr>, String> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut i = 0;
    let mut stack: Vec<Vec<Sexpr>> = vec![Vec::new()];
    while i < n {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c == b';' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if c == b'(' {
            stack.push(Vec::new());
            i += 1;
            continue;
        }
        if c == b')' {
            if stack.len() == 1 {
                return Err("unmatched ')'".into());
            }
            let list = stack.pop().unwrap();
            stack.last_mut().unwrap().push(Sexpr::List(list));
            i += 1;
            continue;
        }
        if c == b'"' {
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < n {
                let ch = text[i..].chars().next().unwrap();
                i += ch.len_utf8();
                if ch == '"' {
                    closed = true;
                    break;
                }
                if ch == '\\' {
                    if i >= n {
                        return Err("unterminated escape".into());
                    }
                    let esc = text[i..].chars().next().unwrap();
                    i += esc.len_utf8();
                    match esc {
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        _ => return Err(format!("bad escape \\{}", esc)),
                    }
                } else {
                    s.push(ch);
                }
            }
            if !closed {
                return Err("unterminated string".into());
            }
            stack.last_mut().unwrap().push(Sexpr::Str(s));
            continue;
        }
        let start = i;
        while i < n && !bytes[i].is_ascii_whitespace() && !matches!(bytes[i], b'(' | b')' | b';' | b'"') {
            i += 1;
        }
        let tok = &text[start..i];
        let tb = tok.as_bytes();
        let is_int = (tb.first() == Some(&b'-') && tb.len() > 1 && tb[1..].iter().all(|b| b.is_ascii_digit()))
            || (!tb.is_empty() && tb.iter().all(|b| b.is_ascii_digit()));
        if is_int {
            stack.last_mut().unwrap().push(Sexpr::Int(BigInt::parse_dec(tok)?));
        } else {
            let starts_num = tb.first().map_or(false, |b| b.is_ascii_digit())
                || (matches!(tb.first(), Some(b'+' | b'-')) && tb.get(1).map_or(false, |b| b.is_ascii_digit()));
            if starts_num || !tb.iter().all(|&b| (0x21..=0x7E).contains(&b)) {
                return Err(format!("bad token {}", tok));
            }
            stack.last_mut().unwrap().push(Sexpr::Sym(tok.to_string()));
        }
    }
    if stack.len() != 1 {
        return Err("unclosed '('".into());
    }
    Ok(stack.pop().unwrap())
}

// =========================================================================
// (b)-(c) Desugaring, AST, Static Checker
// =========================================================================
fn sym_of(s: &Sexpr) -> Option<&str> {
    if let Sexpr::Sym(name) = s { Some(name.as_str()) } else { None }
}
fn head_is(s: &Sexpr, name: &str) -> bool {
    if let Sexpr::List(xs) = s {
        xs.first().and_then(sym_of) == Some(name)
    } else {
        false
    }
}

fn desugar(e: &Sexpr) -> Result<Sexpr, String> {
    match e {
        Sexpr::Str(_) => Ok(e.clone()),
        Sexpr::List(xs) if !xs.is_empty() => {
            if let Some(h) = sym_of(&xs[0]) {
                match h {
                    "if" => {
                        if xs.len() != 4 { return Err("bad if".into()); }
                        Ok(Sexpr::List(vec![
                            Sexpr::Sym("match".into()),
                            desugar(&xs[1])?,
                            Sexpr::List(vec![Sexpr::List(vec![Sexpr::Sym("True".into())]), desugar(&xs[2])?]),
                            Sexpr::List(vec![Sexpr::List(vec![Sexpr::Sym("False".into())]), desugar(&xs[3])?]),
                        ]))
                    }
                    "let*" => {
                        if xs.len() != 3 { return Err("bad let*".into()); }
                        let binds = match &xs[1] {
                            Sexpr::List(bs) => bs,
                            _ => return Err("bad let* bindings".into()),
                        };
                        let mut acc = desugar(&xs[2])?;
                        for b in binds.iter().rev() {
                            match b {
                                Sexpr::List(pair) if pair.len() == 2 => {
                                    acc = Sexpr::List(vec![
                                        Sexpr::Sym("let".into()),
                                        pair[0].clone(),
                                        desugar(&pair[1])?,
                                        acc,
                                    ]);
                                }
                                _ => return Err("bad let* binding".into()),
                            }
                        }
                        Ok(acc)
                    }
                    "and" => {
                        if xs.len() != 3 { return Err("and takes 2 arguments".into()); }
                        desugar(&Sexpr::List(vec![
                            Sexpr::Sym("if".into()),
                            xs[1].clone(),
                            xs[2].clone(),
                            Sexpr::List(vec![Sexpr::Sym("False".into())]),
                        ]))
                    }
                    "or" => {
                        if xs.len() != 3 { return Err("or takes 2 arguments".into()); }
                        desugar(&Sexpr::List(vec![
                            Sexpr::Sym("if".into()),
                            xs[1].clone(),
                            Sexpr::List(vec![Sexpr::Sym("True".into())]),
                            xs[2].clone(),
                        ]))
                    }
                    "cond" => {
                        if xs.len() < 2 { return Err("bad cond".into()); }
                        let last = xs.last().unwrap();
                        let mut acc = match last {
                            Sexpr::List(pair) if pair.len() == 2 && sym_of(&pair[0]) == Some("else") => {
                                desugar(&pair[1])?
                            }
                            _ => return Err("cond must end with else".into()),
                        };
                        for cl in xs[1..xs.len() - 1].iter().rev() {
                            match cl {
                                Sexpr::List(pair) if pair.len() == 2 => {
                                    acc = desugar(&Sexpr::List(vec![
                                        Sexpr::Sym("if".into()),
                                        pair[0].clone(),
                                        pair[1].clone(),
                                        acc,
                                    ]))?;
                                }
                                _ => return Err("bad cond clause".into()),
                            }
                        }
                        Ok(acc)
                    }
                    "list" => {
                        let mut acc = Sexpr::List(vec![Sexpr::Sym("Nil".into())]);
                        for x in xs[1..].iter().rev() {
                            acc = Sexpr::List(vec![Sexpr::Sym("Cons".into()), desugar(x)?, acc]);
                        }
                        Ok(acc)
                    }
                    "match" => {
                        if xs.len() < 2 { return Err("bad match".into()); }
                        let mut out = vec![Sexpr::Sym("match".into()), desugar(&xs[1])?];
                        for cl in &xs[2..] {
                            match cl {
                                Sexpr::List(pair) if pair.len() == 2 => {
                                    out.push(Sexpr::List(vec![pair[0].clone(), desugar(&pair[1])?]));
                                }
                                _ => return Err("bad match clause".into()),
                            }
                        }
                        Ok(Sexpr::List(out))
                    }
                    "lambda" => {
                        if xs.len() != 3 { return Err("bad lambda".into()); }
                        Ok(Sexpr::List(vec![xs[0].clone(), xs[1].clone(), desugar(&xs[2])?]))
                    }
                    "let" => {
                        if xs.len() != 4 { return Err("bad let".into()); }
                        Ok(Sexpr::List(vec![xs[0].clone(), xs[1].clone(), desugar(&xs[2])?, desugar(&xs[3])?]))
                    }
                    _ => {
                        let mut out = vec![xs[0].clone()];
                        for a in &xs[1..] {
                            out.push(desugar(a)?);
                        }
                        Ok(Sexpr::List(out))
                    }
                }
            } else {
                Err("bad application head".into())
            }
        }
        _ => Ok(e.clone()),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrimOp { Add, Sub, Mul, Div, Mod, Lt, Eq, Equal, IntP }

#[derive(Clone, Debug)]
struct Clause {
    is_default: bool,
    ctor: String,
    vars: Vec<String>,
    body: Expr,
}

#[derive(Clone, Debug)]
enum Expr {
    Int(BigInt),
    StrLit(String),
    Var(String),
    Con(String, Vec<Expr>),
    Global(String, Vec<Expr>),
    Prim(PrimOp, Vec<Expr>),
    Lam(Vec<String>, Box<Expr>),
    Call(Vec<Expr>), // [fn, a1, ..., ak]
    Let(String, Box<Expr>, Box<Expr>),
    Abort(Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<Clause>),
}

#[derive(Clone, Debug)]
enum Entry {
    Keyword,
    Type,
    Prim(PrimOp, usize),
    Ctor(usize),
    Global { params: Vec<String>, body: Expr, memo: bool },
    RawGlobal { params: Vec<Sexpr>, body: Sexpr, memo: bool },
}

struct Program {
    entries: HashMap<String, Entry>,
}

impl Program {
    fn new() -> Self {
        let mut entries = HashMap::new();
        for kw in [
            "data", "define", "define-memo", "lambda", "call", "let", "match", "abort",
            "if", "let*", "and", "or", "cond", "else", "list", "_",
        ] {
            entries.insert(kw.into(), Entry::Keyword);
        }
        for (name, op, ar) in [
            ("+", PrimOp::Add, 2), ("-", PrimOp::Sub, 2), ("*", PrimOp::Mul, 2),
            ("div", PrimOp::Div, 2), ("mod", PrimOp::Mod, 2), ("<", PrimOp::Lt, 2),
            ("=", PrimOp::Eq, 2), ("equal", PrimOp::Equal, 2), ("int?", PrimOp::IntP, 1),
        ] {
            entries.insert(name.into(), Entry::Prim(op, ar));
        }
        Program { entries }
    }
    fn declare(&mut self, name: &str, entry: Entry) -> Result<(), String> {
        if self.entries.contains_key(name) {
            return Err(format!("repeated name {}", name));
        }
        self.entries.insert(name.to_string(), entry);
        Ok(())
    }
    fn declare_decl(&mut self, d: &Sexpr) -> Result<(), String> {
        if head_is(d, "data") {
            let xs = match d { Sexpr::List(xs) => xs, _ => unreachable!() };
            if xs.len() < 3 { return Err("bad data".into()); }
            let tname = sym_of(&xs[1]).ok_or("bad data name")?;
            self.declare(tname, Entry::Type)?;
            for c in &xs[2..] {
                let cs = match c { Sexpr::List(v) if !v.is_empty() => v, _ => return Err("bad ctor".into()) };
                let cname = sym_of(&cs[0]).ok_or("bad ctor name")?;
                let mut seen = HashSet::new();
                for f in &cs[1..] {
                    let fnm = sym_of(f).ok_or("bad field name")?;
                    if !seen.insert(fnm) { return Err("field twice".into()); }
                }
                self.declare(cname, Entry::Ctor(cs.len() - 1))?;
            }
            Ok(())
        } else if head_is(d, "define") || head_is(d, "define-memo") {
            let xs = match d { Sexpr::List(xs) => xs, _ => unreachable!() };
            let memo = head_is(d, "define-memo");
            if xs.len() != 3 { return Err("bad define".into()); }
            let sig = match &xs[1] { Sexpr::List(v) if !v.is_empty() => v, _ => return Err("bad define sig".into()) };
            let gname = sym_of(&sig[0]).ok_or("bad global name")?;
            self.declare(gname, Entry::RawGlobal {
                params: sig[1..].to_vec(),
                body: xs[2].clone(),
                memo,
            })
        } else {
            Err("bad declaration".into())
        }
    }
    fn check_params(&self, xs: &[Sexpr]) -> Result<Vec<String>, String> {
        let mut out = Vec::with_capacity(xs.len());
        let mut seen = HashSet::new();
        for x in xs {
            let name = sym_of(x).ok_or("bad param")?;
            if self.entries.contains_key(name) || !seen.insert(name) {
                return Err(format!("bad or duplicate param {}", name));
            }
            out.push(name.to_string());
        }
        Ok(out)
    }
    fn check_expr(&self, e: &Sexpr, scope: &HashSet<String>) -> Result<Expr, String> {
        match e {
            Sexpr::Int(n) => Ok(Expr::Int(n.clone())),
            Sexpr::Sym(s) => {
                if scope.contains(s) { Ok(Expr::Var(s.clone())) }
                else { Err(format!("unbound variable {}", s)) }
            }
            Sexpr::Str(s) => Ok(Expr::StrLit(s.clone())),
            Sexpr::List(xs) if !xs.is_empty() => {
                let h = sym_of(&xs[0]).ok_or("bad head")?;
                match h {
                    "lambda" => {
                        if xs.len() != 3 { return Err("bad lambda".into()); }
                        let ps = match &xs[1] { Sexpr::List(v) => self.check_params(v)?, _ => return Err("bad lambda params".into()) };
                        let mut sc = scope.clone();
                        for p in &ps { sc.insert(p.clone()); }
                        Ok(Expr::Lam(ps, Box::new(self.check_expr(&xs[2], &sc)?)))
                    }
                    "let" => {
                        if xs.len() != 4 { return Err("bad let".into()); }
                        let ps = self.check_params(&xs[1..2])?;
                        let v1 = self.check_expr(&xs[2], scope)?;
                        let mut sc = scope.clone();
                        sc.insert(ps[0].clone());
                        let v2 = self.check_expr(&xs[3], &sc)?;
                        Ok(Expr::Let(ps[0].clone(), Box::new(v1), Box::new(v2)))
                    }
                    "call" => {
                        if xs.len() < 2 { return Err("bad call".into()); }
                        let mut subs = Vec::with_capacity(xs.len() - 1);
                        for a in &xs[1..] { subs.push(self.check_expr(a, scope)?); }
                        Ok(Expr::Call(subs))
                    }
                    "abort" => {
                        if xs.len() != 3 { return Err("bad abort".into()); }
                        Ok(Expr::Abort(
                            Box::new(self.check_expr(&xs[1], scope)?),
                            Box::new(self.check_expr(&xs[2], scope)?),
                        ))
                    }
                    "match" => {
                        if xs.len() < 2 { return Err("bad match".into()); }
                        let scr = self.check_expr(&xs[1], scope)?;
                        let mut clauses = Vec::with_capacity(xs.len() - 2);
                        for cl in &xs[2..] {
                            let pair = match cl { Sexpr::List(v) if v.len() == 2 => v, _ => return Err("bad clause".into()) };
                            if sym_of(&pair[0]) == Some("_") {
                                clauses.push(Clause {
                                    is_default: true,
                                    ctor: String::new(),
                                    vars: Vec::new(),
                                    body: self.check_expr(&pair[1], scope)?,
                                });
                            } else if let Sexpr::List(pat) = &pair[0] {
                                if pat.is_empty() { return Err("empty pattern".into()); }
                                let cn = sym_of(&pat[0]).ok_or("bad pat ctor")?;
                                let ar = match self.entries.get(cn) {
                                    Some(Entry::Ctor(a)) => *a,
                                    _ => return Err(format!("unknown ctor {}", cn)),
                                };
                                if pat.len() - 1 != ar { return Err("wrong pat arity".into()); }
                                let vars = self.check_params(&pat[1..])?;
                                let mut sc = scope.clone();
                                for v in &vars { sc.insert(v.clone()); }
                                clauses.push(Clause {
                                    is_default: false,
                                    ctor: cn.to_string(),
                                    vars,
                                    body: self.check_expr(&pair[1], &sc)?,
                                });
                            } else {
                                return Err("bad pattern".into());
                            }
                        }
                        Ok(Expr::Match(Box::new(scr), clauses))
                    }
                    _ => {
                        match self.entries.get(h) {
                            Some(Entry::Ctor(ar)) => {
                                if xs.len() - 1 != *ar { return Err("wrong ctor arity".into()); }
                                let mut subs = Vec::with_capacity(*ar);
                                for a in &xs[1..] { subs.push(self.check_expr(a, scope)?); }
                                Ok(Expr::Con(h.to_string(), subs))
                            }
                            Some(Entry::Prim(op, ar)) => {
                                if xs.len() - 1 != *ar { return Err("wrong prim arity".into()); }
                                let mut subs = Vec::with_capacity(*ar);
                                for a in &xs[1..] { subs.push(self.check_expr(a, scope)?); }
                                Ok(Expr::Prim(*op, subs))
                            }
                            Some(Entry::Global { params, .. }) => {
                                if xs.len() - 1 != params.len() { return Err("wrong global arity".into()); }
                                let mut subs = Vec::with_capacity(params.len());
                                for a in &xs[1..] { subs.push(self.check_expr(a, scope)?); }
                                Ok(Expr::Global(h.to_string(), subs))
                            }
                            Some(Entry::RawGlobal { params, .. }) => {
                                if xs.len() - 1 != params.len() { return Err("wrong global arity".into()); }
                                let mut subs = Vec::with_capacity(params.len());
                                for a in &xs[1..] { subs.push(self.check_expr(a, scope)?); }
                                Ok(Expr::Global(h.to_string(), subs))
                            }
                            _ => Err(format!("bad head {}", h)),
                        }
                    }
                }
            }
            _ => Err("empty list".into()),
        }
    }
    fn load(paths: &[String]) -> Result<Self, String> {
        let mut prog = Program::new();
        for d in read_source(BUILTIN)? {
            prog.declare_decl(&d)?;
        }
        for p in paths {
            let bytes = fs::read(p).map_err(|e| format!("read {}: {}", p, e))?;
            let text = String::from_utf8(bytes).map_err(|_| format!("invalid utf-8 in {}", p))?;
            for d in read_source(&text)? {
                prog.declare_decl(&d)?;
            }
        }
        let names: Vec<String> = prog.entries.keys().cloned().collect();
        for g in names {
            if let Some(Entry::RawGlobal { params, body, memo }) = prog.entries.get(&g).cloned() {
                let ps = prog.check_params(&params)?;
                let scope: HashSet<String> = ps.iter().cloned().collect();
                let ds = desugar(&body)?;
                let checked = prog.check_expr(&ds, &scope)?;
                prog.entries.insert(g, Entry::Global { params: ps, body: checked, memo });
            }
        }
        Ok(prog)
    }
}

// =========================================================================
// (d)-(e) Values, Structural Equality, Primitives, and Explicit-Stack CEK Machine
// =========================================================================
#[derive(Clone, Debug)]
enum EnvNode {
    Nil,
    Cons(String, Val, Rc<EnvNode>),
}
impl Drop for EnvNode {
    fn drop(&mut self) {
        let mut stack: Vec<Rc<EnvNode>> = Vec::new();
        if let EnvNode::Cons(_, _, ref mut rest) = self {
            stack.push(std::mem::replace(rest, Rc::new(EnvNode::Nil)));
        }
        while let Some(rc) = stack.pop() {
            if let Ok(mut node) = Rc::try_unwrap(rc) {
                if let EnvNode::Cons(_, _, ref mut rest) = node {
                    stack.push(std::mem::replace(rest, Rc::new(EnvNode::Nil)));
                }
            }
        }
    }
}
type Env = Rc<EnvNode>;

#[derive(Clone, Debug)]
struct ConVal {
    tag: String,
    fields: Vec<Val>,
    has_closure: bool,
    hash: u64,
}
impl Drop for ConVal {
    fn drop(&mut self) {
        if self.fields.is_empty() { return; }
        let mut stack: Vec<Val> = std::mem::take(&mut self.fields);
        while let Some(v) = stack.pop() {
            if let Val::Con(rc) = v {
                if let Ok(mut cv) = Rc::try_unwrap(rc) {
                    stack.append(&mut cv.fields);
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
enum Val {
    Int(Rc<BigInt>),
    Con(Rc<ConVal>),
    Closure(Rc<(Vec<String>, Expr, Env)>),
}

fn mix64(mut h: u64, x: u64) -> u64 {
    h ^= x.wrapping_add(0x9e3779b97f4a7c15).wrapping_add(h << 6).wrapping_add(h >> 2);
    h = (h ^ (h >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    h = (h ^ (h >> 27)).wrapping_mul(0x94d049bb133111eb);
    h ^ (h >> 31)
}

fn hash_str(s: &str) -> u64 {
    let mut h: u64 = 14695981039346656037;
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(1099511628211);
    }
    h
}

impl Val {
    fn int(bi: BigInt) -> Self {
        Val::Int(Rc::new(bi))
    }
    fn con(tag: &str, fields: Vec<Val>) -> Self {
        let mut hc = false;
        let mut h = mix64(0x9e3779b97f4a7c15, hash_str(tag));
        for f in &fields {
            if f.has_closure() { hc = true; }
            h = mix64(h, f.val_hash());
        }
        Val::Con(Rc::new(ConVal {
            tag: tag.to_string(),
            fields,
            has_closure: hc,
            hash: h,
        }))
    }
    fn closure(ps: Vec<String>, body: Expr, env: Env) -> Self {
        Val::Closure(Rc::new((ps, body, env)))
    }
    fn val_hash(&self) -> u64 {
        match self {
            Val::Int(bi) => {
                let mut h = mix64(0x5555555555555555, if bi.neg { 1 } else { 0 });
                for &l in &bi.limbs { h = mix64(h, l as u64); }
                h
            }
            Val::Con(c) => c.hash,
            Val::Closure(_) => 7,
        }
    }
    fn has_closure(&self) -> bool {
        match self {
            Val::Int(_) => false,
            Val::Con(c) => c.has_closure,
            Val::Closure(_) => true,
        }
    }
    fn kc_bool(b: bool) -> Self {
        Val::con(if b { "True" } else { "False" }, Vec::new())
    }
    fn kc_list(items: Vec<Val>) -> Self {
        let mut acc = Val::con("Nil", Vec::new());
        for x in items.into_iter().rev() {
            acc = Val::con("Cons", vec![x, acc]);
        }
        acc
    }
}

fn kc_equal(a: &Val, b: &Val) -> bool {
    let mut todo: Vec<(&Val, &Val)> = vec![(a, b)];
    while let Some((x, y)) = todo.pop() {
        match (x, y) {
            (Val::Int(ix), Val::Int(iy)) => {
                if !Rc::ptr_eq(ix, iy) && ix.as_ref() != iy.as_ref() { return false; }
            }
            (Val::Con(cx), Val::Con(cy)) => {
                if Rc::ptr_eq(cx, cy) { continue; }
                if cx.hash != cy.hash || cx.tag != cy.tag || cx.fields.len() != cy.fields.len() {
                    return false;
                }
                for i in 0..cx.fields.len() {
                    todo.push((&cx.fields[i], &cy.fields[i]));
                }
            }
            _ => return false,
        }
    }
    true
}

fn env_bind(xs: &[String], vs: Vec<Val>, mut env: Env) -> Env {
    for (x, v) in xs.iter().zip(vs.into_iter()) {
        env = Rc::new(EnvNode::Cons(x.clone(), v, env));
    }
    env
}

fn env_lookup(name: &str, env: &Env) -> Val {
    let mut cur = env.as_ref();
    while let EnvNode::Cons(k, v, rest) = cur {
        if k == name {
            return v.clone();
        }
        cur = rest.as_ref();
    }
    panic!("unbound variable in checked AST: {}", name);
}

#[derive(Clone, Debug)]
enum EvalResult {
    Value(Val),
    Abort(Val, Val),
}

fn apply_prim(op: PrimOp, vals: Vec<Val>) -> EvalResult {
    if op == PrimOp::IntP {
        return EvalResult::Value(Val::kc_bool(matches!(vals[0], Val::Int(_))));
    }
    if op == PrimOp::Equal {
        if !vals[0].has_closure() && !vals[1].has_closure() {
            return EvalResult::Value(Val::kc_bool(kc_equal(&vals[0], &vals[1])));
        }
        return EvalResult::Abort(Val::con("TypeError", Vec::new()), Val::kc_list(vals));
    }
    if let (Val::Int(a), Val::Int(b)) = (&vals[0], &vals[1]) {
        match op {
            PrimOp::Add => return EvalResult::Value(Val::int(a.add(b))),
            PrimOp::Sub => return EvalResult::Value(Val::int(a.sub(b))),
            PrimOp::Mul => return EvalResult::Value(Val::int(a.mul(b))),
            PrimOp::Div if !b.is_zero() => return EvalResult::Value(Val::int(a.floor_divmod(b).0)),
            PrimOp::Mod if !b.is_zero() => return EvalResult::Value(Val::int(a.floor_divmod(b).1)),
            PrimOp::Lt => return EvalResult::Value(Val::kc_bool(a.cmp_signed(b) == std::cmp::Ordering::Less)),
            PrimOp::Eq => return EvalResult::Value(Val::kc_bool(a == b)),
            _ => {}
        }
    }
    EvalResult::Abort(Val::con("TypeError", Vec::new()), Val::kc_list(vals))
}

#[derive(Clone, Debug)]
enum ArgsHead {
    Con(String),
    Prim(PrimOp),
    Global(String),
    Call,
    Abort,
}

#[derive(Clone, Debug)]
struct MemoKey {
    gsym: String,
    args: Vec<Val>,
    hash: u64,
}

impl PartialEq for MemoKey {
    fn eq(&self, other: &Self) -> bool {
        if self.hash != other.hash || self.gsym != other.gsym || self.args.len() != other.args.len() {
            return false;
        }
        for i in 0..self.args.len() {
            if !kc_equal(&self.args[i], &other.args[i]) {
                return false;
            }
        }
        true
    }
}
impl Eq for MemoKey {}
impl std::hash::Hash for MemoKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

fn make_memo_key(gsym: &str, args: &[Val]) -> MemoKey {
    let mut h = mix64(0x243f6a8885a308d3, hash_str(gsym));
    for v in args {
        h = mix64(h, v.val_hash());
    }
    MemoKey { gsym: gsym.to_string(), args: args.to_vec(), hash: h }
}

#[derive(Clone, Debug)]
enum Frame {
    Args { head: ArgsHead, done: Vec<Val>, todo: Vec<Expr>, idx: usize, env: Env },
    Let { var: String, body: Expr, env: Env },
    Match { clauses: Vec<Clause>, env: Env },
    Memo { key: MemoKey },
}

enum Mode {
    Eval(Expr),
    Next,
    Return(Val),
}

const MEMO_LIMIT: usize = 2_000_000;

fn eval_cek(prog: &Program, init_expr: Expr, init_env: Env, mut fuel: i64) -> EvalResult {
    let mut mode = Mode::Eval(init_expr);
    let mut env = init_env;
    let mut frames: Vec<Frame> = Vec::new();
    let mut memo: HashMap<MemoKey, Val> = HashMap::new();
    let oof = || EvalResult::Abort(Val::con("OutOfFuel", Vec::new()), Val::int(BigInt::zero()));

    loop {
        match mode {
            Mode::Eval(expr) => match expr {
                Expr::Int(n) => mode = Mode::Return(Val::int(n)),
                Expr::StrLit(s) => {
                    let mut acc = Val::con("Nil", Vec::new());
                    for ch in s.chars().rev() {
                        acc = Val::con("Cons", vec![Val::int(BigInt::from_u64(ch as u64)), acc]);
                    }
                    mode = Mode::Return(acc);
                }
                Expr::Var(x) => mode = Mode::Return(env_lookup(&x, &env)),
                Expr::Lam(ps, body) => mode = Mode::Return(Val::closure(ps, *body, env.clone())),
                Expr::Let(x, e1, e2) => {
                    frames.push(Frame::Let { var: x, body: *e2, env: env.clone() });
                    mode = Mode::Eval(*e1);
                }
                Expr::Match(scr, clauses) => {
                    frames.push(Frame::Match { clauses, env: env.clone() });
                    mode = Mode::Eval(*scr);
                }
                Expr::Con(tag, args) => {
                    if args.is_empty() {
                        mode = Mode::Return(Val::con(&tag, Vec::new()));
                    } else {
                        frames.push(Frame::Args { head: ArgsHead::Con(tag), done: Vec::with_capacity(args.len()), todo: args, idx: 0, env: env.clone() });
                        mode = Mode::Next;
                    }
                }
                Expr::Prim(op, args) => {
                    frames.push(Frame::Args { head: ArgsHead::Prim(op), done: Vec::with_capacity(args.len()), todo: args, idx: 0, env: env.clone() });
                    mode = Mode::Next;
                }
                Expr::Global(name, args) => {
                    frames.push(Frame::Args { head: ArgsHead::Global(name), done: Vec::with_capacity(args.len()), todo: args, idx: 0, env: env.clone() });
                    mode = Mode::Next;
                }
                Expr::Call(args) => {
                    frames.push(Frame::Args { head: ArgsHead::Call, done: Vec::with_capacity(args.len()), todo: args, idx: 0, env: env.clone() });
                    mode = Mode::Next;
                }
                Expr::Abort(e1, e2) => {
                    frames.push(Frame::Args { head: ArgsHead::Abort, done: Vec::with_capacity(2), todo: vec![*e1, *e2], idx: 0, env: env.clone() });
                    mode = Mode::Next;
                }
            },
            Mode::Next => {
                let top = frames.last_mut().unwrap();
                let next_e = if let Frame::Args { todo, idx, env: fenv, .. } = top {
                    if *idx < todo.len() {
                        let e = todo[*idx].clone();
                        *idx += 1;
                        env = fenv.clone();
                        Some(e)
                    } else {
                        None
                    }
                } else {
                    unreachable!()
                };
                if let Some(e) = next_e {
                    mode = Mode::Eval(e);
                } else {
                    let frame = frames.pop().unwrap();
                    if let Frame::Args { head, mut done, .. } = frame {
                        match head {
                            ArgsHead::Con(tag) => mode = Mode::Return(Val::con(&tag, done)),
                            ArgsHead::Prim(op) => match apply_prim(op, done) {
                                EvalResult::Value(v) => mode = Mode::Return(v),
                                ab => return ab,
                            },
                            ArgsHead::Abort => {
                                let p = done.pop().unwrap();
                                let t = done.pop().unwrap();
                                return EvalResult::Abort(t, p);
                            }
                            ArgsHead::Global(name) => {
                                if fuel <= 0 { return oof(); }
                                fuel -= 1;
                                if let Some(Entry::Global { params, body, memo: is_memo }) = prog.entries.get(&name) {
                                    if *is_memo && !done.iter().any(|v| v.has_closure()) {
                                        let key = make_memo_key(&name, &done);
                                        if let Some(hit) = memo.get(&key) {
                                            mode = Mode::Return(hit.clone());
                                            continue;
                                        }
                                        frames.push(Frame::Memo { key });
                                    }
                                    env = env_bind(params, done, Rc::new(EnvNode::Nil));
                                    mode = Mode::Eval(body.clone());
                                } else {
                                    unreachable!()
                                }
                            }
                            ArgsHead::Call => {
                                let fval = done.remove(0);
                                if let Val::Closure(ref cl) = fval {
                                    let (ref ps, ref body, ref cenv) = **cl;
                                    if ps.len() == done.len() {
                                        if fuel <= 0 { return oof(); }
                                        fuel -= 1;
                                        env = env_bind(ps, done, cenv.clone());
                                        mode = Mode::Eval(body.clone());
                                    } else {
                                        return EvalResult::Abort(Val::con("TypeError", Vec::new()), fval);
                                    }
                                } else {
                                    return EvalResult::Abort(Val::con("TypeError", Vec::new()), fval);
                                }
                            }
                        }
                    }
                }
            }
            Mode::Return(val) => {
                if let Some(top) = frames.last_mut() {
                    match top {
                        Frame::Args { done, .. } => {
                            done.push(val);
                            mode = Mode::Next;
                        }
                        Frame::Memo { .. } => {
                            let Frame::Memo { key } = frames.pop().unwrap() else { unreachable!() };
                            if memo.len() >= MEMO_LIMIT {
                                memo.clear();
                            }
                            memo.insert(key, val.clone());
                            mode = Mode::Return(val);
                        }
                        Frame::Let { .. } => {
                            let Frame::Let { var, body, env: fenv } = frames.pop().unwrap() else { unreachable!() };
                            env = Rc::new(EnvNode::Cons(var, val, fenv));
                            mode = Mode::Eval(body);
                        }
                        Frame::Match { .. } => {
                            let Frame::Match { clauses, env: fenv } = frames.pop().unwrap() else { unreachable!() };
                            let mut next_body: Option<(Expr, Env)> = None;
                            for cl in clauses {
                                if cl.is_default {
                                    next_body = Some((cl.body, fenv));
                                    break;
                                }
                                if let Val::Con(ref c) = val {
                                    if c.tag == cl.ctor {
                                        let new_env = env_bind(&cl.vars, c.fields.clone(), fenv);
                                        next_body = Some((cl.body, new_env));
                                        break;
                                    }
                                }
                            }
                            if let Some((body, new_env)) = next_body {
                                env = new_env;
                                mode = Mode::Eval(body);
                            } else {
                                return EvalResult::Abort(Val::con("MatchFailure", Vec::new()), val);
                            }
                        }
                    }
                } else {
                    return EvalResult::Value(val);
                }
            }
        }
    }
}

// =========================================================================
// (f) Canonical Printer (iterative worklist, C-12)
// =========================================================================
enum PrintItem<'a> {
    Val(&'a Val),
    Str(&'static str),
}

fn show_val(v: &Val) -> String {
    let mut out = String::new();
    let mut todo = vec![PrintItem::Val(v)];
    while let Some(item) = todo.pop() {
        match item {
            PrintItem::Str(s) => out.push_str(s),
            PrintItem::Val(Val::Int(n)) => out.push_str(&n.to_dec_string()),
            PrintItem::Val(Val::Closure(cl)) => out.push_str(&format!("#<closure {}>", cl.0.len())),
            PrintItem::Val(Val::Con(c)) => {
                out.push('(');
                out.push_str(&c.tag);
                todo.push(PrintItem::Str(")"));
                for f in c.fields.iter().rev() {
                    todo.push(PrintItem::Val(f));
                    todo.push(PrintItem::Str(" "));
                }
            }
        }
    }
    out
}

fn show_result(r: &EvalResult) -> String {
    match r {
        EvalResult::Value(v) => format!("(value {})", show_val(v)),
        EvalResult::Abort(t, p) => format!("(abort {} {})", show_val(t), show_val(p)),
    }
}

// =========================================================================
// (i) JSON step (C-14, strict RFC 8259, max depth 512)
// =========================================================================
struct JsonP<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JsonP<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }
    fn parse_str(&mut self) -> Result<Vec<u32>, ()> {
        if self.i >= self.b.len() || self.b[self.i] != b'"' { return Err(()); }
        self.i += 1;
        let mut cps = Vec::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            if c == b'"' {
                self.i += 1;
                return Ok(cps);
            }
            if c < 0x20 { return Err(()); }
            if c == b'\\' {
                self.i += 1;
                if self.i >= self.b.len() { return Err(()); }
                let e = self.b[self.i];
                self.i += 1;
                match e {
                    b'"' => cps.push(0x22),
                    b'\\' => cps.push(0x5C),
                    b'/' => cps.push(0x2F),
                    b'b' => cps.push(0x08),
                    b'f' => cps.push(0x0C),
                    b'n' => cps.push(0x0A),
                    b'r' => cps.push(0x0D),
                    b't' => cps.push(0x09),
                    b'u' => {
                        let hi = self.parse_hex4()?;
                        if (0xDC00..=0xDFFF).contains(&hi) { return Err(()); }
                        if (0xD800..=0xDBFF).contains(&hi) {
                            if self.i + 2 > self.b.len() || self.b[self.i] != b'\\' || self.b[self.i + 1] != b'u' {
                                return Err(());
                            }
                            self.i += 2;
                            let lo = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&lo) { return Err(()); }
                            cps.push(0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00));
                        } else {
                            cps.push(hi);
                        }
                    }
                    _ => return Err(()),
                }
            } else {
                let s = std::str::from_utf8(&self.b[self.i..]).map_err(|_| ())?;
                let ch = s.chars().next().ok_or(())?;
                self.i += ch.len_utf8();
                cps.push(ch as u32);
            }
        }
        Err(())
    }
    fn parse_hex4(&mut self) -> Result<u32, ()> {
        if self.i + 4 > self.b.len() { return Err(()); }
        let mut v = 0u32;
        for _ in 0..4 {
            let d = match self.b[self.i] {
                b'0'..=b'9' => (self.b[self.i] - b'0') as u32,
                b'a'..=b'f' => (self.b[self.i] - b'a' + 10) as u32,
                b'A'..=b'F' => (self.b[self.i] - b'A' + 10) as u32,
                _ => return Err(()),
            };
            v = (v << 4) | d;
            self.i += 1;
        }
        Ok(v)
    }
    fn parse_val(&mut self, depth: usize) -> Result<Val, ()> {
        if depth > 512 { return Err(()); }
        self.skip_ws();
        if self.i >= self.b.len() { return Err(()); }
        match self.b[self.i] {
            b'n' => {
                if self.b[self.i..].starts_with(b"null") { self.i += 4; Ok(Val::con("JNull", Vec::new())) }
                else { Err(()) }
            }
            b't' => {
                if self.b[self.i..].starts_with(b"true") { self.i += 4; Ok(Val::con("JTrue", Vec::new())) }
                else { Err(()) }
            }
            b'f' => {
                if self.b[self.i..].starts_with(b"false") { self.i += 5; Ok(Val::con("JFalse", Vec::new())) }
                else { Err(()) }
            }
            b'"' => {
                let cps = self.parse_str()?;
                let list = Val::kc_list(cps.into_iter().map(|c| Val::int(BigInt::from_u64(c as u64))).collect());
                Ok(Val::con("JStr", vec![list]))
            }
            b'[' => {
                self.i += 1;
                self.skip_ws();
                let mut items = Vec::new();
                if self.i < self.b.len() && self.b[self.i] == b']' {
                    self.i += 1;
                    return Ok(Val::con("JArr", vec![Val::kc_list(items)]));
                }
                loop {
                    items.push(self.parse_val(depth + 1)?);
                    self.skip_ws();
                    if self.i >= self.b.len() { return Err(()); }
                    if self.b[self.i] == b']' { self.i += 1; break; }
                    if self.b[self.i] != b',' { return Err(()); }
                    self.i += 1;
                }
                Ok(Val::con("JArr", vec![Val::kc_list(items)]))
            }
            b'{' => {
                self.i += 1;
                self.skip_ws();
                let mut fields = Vec::new();
                if self.i < self.b.len() && self.b[self.i] == b'}' {
                    self.i += 1;
                    return Ok(Val::con("JObj", vec![Val::kc_list(fields)]));
                }
                loop {
                    self.skip_ws();
                    let kcps = self.parse_str()?;
                    let klist = Val::kc_list(kcps.into_iter().map(|c| Val::int(BigInt::from_u64(c as u64))).collect());
                    self.skip_ws();
                    if self.i >= self.b.len() || self.b[self.i] != b':' { return Err(()); }
                    self.i += 1;
                    let v = self.parse_val(depth + 1)?;
                    fields.push(Val::con("JField", vec![klist, v]));
                    self.skip_ws();
                    if self.i >= self.b.len() { return Err(()); }
                    if self.b[self.i] == b'}' { self.i += 1; break; }
                    if self.b[self.i] != b',' { return Err(()); }
                    self.i += 1;
                }
                Ok(Val::con("JObj", vec![Val::kc_list(fields)]))
            }
            b'-' | b'0'..=b'9' => {
                let start = self.i;
                if self.b[self.i] == b'-' { self.i += 1; }
                if self.i >= self.b.len() { return Err(()); }
                if self.b[self.i] == b'0' {
                    self.i += 1;
                } else if self.b[self.i].is_ascii_digit() {
                    while self.i < self.b.len() && self.b[self.i].is_ascii_digit() { self.i += 1; }
                } else {
                    return Err(());
                }
                if self.i < self.b.len() && matches!(self.b[self.i], b'.' | b'e' | b'E') {
                    return Err(()); // non-integer JSON number -> JBad per C-14
                }
                let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| ())?;
                let bi = BigInt::parse_dec(s).map_err(|_| ())?;
                Ok(Val::con("JInt", vec![Val::int(bi)]))
            }
            _ => Err(()),
        }
    }
}

fn json_line(raw: &[u8]) -> Val {
    if std::str::from_utf8(raw).is_err() {
        return Val::con("JBad", Vec::new());
    }
    let mut p = JsonP { b: raw, i: 0 };
    match p.parse_val(0) {
        Ok(v) => {
            p.skip_ws();
            if p.i == p.b.len() { v } else { Val::con("JBad", Vec::new()) }
        }
        Err(()) => Val::con("JBad", Vec::new()),
    }
}

fn json_lines(data: &[u8]) -> Val {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < data.len() {
        let start = pos;
        while pos < data.len() && data[pos] != b'\n' { pos += 1; }
        let end = pos;
        if pos < data.len() && data[pos] == b'\n' { pos += 1; }
        out.push(json_line(&data[start..end]));
    }
    Val::kc_list(out)
}

fn parse_const_val(e: &Expr) -> Result<Val, String> {
    match e {
        Expr::Int(n) => Ok(Val::int(n.clone())),
        Expr::StrLit(s) => {
            let mut acc = Val::con("Nil", Vec::new());
            for ch in s.chars().rev() {
                acc = Val::con("Cons", vec![Val::int(BigInt::from_u64(ch as u64)), acc]);
            }
            Ok(acc)
        }
        Expr::Con(tag, args) => {
            let mut fs = Vec::with_capacity(args.len());
            for a in args { fs.push(parse_const_val(a)?); }
            Ok(Val::con(tag, fs))
        }
        _ => Err("argument must be a constant value".into()),
    }
}

fn self_check_overflow() {
    // Runtime overflow-check self-test (inspired by AnTT Kernel::open).
    assert!(u32::MAX.checked_add(1).is_none());
    assert!(i64::MAX.checked_add(1).is_none());
}

fn main() {
    self_check_overflow();
    let argv: Vec<String> = env::args().skip(1).collect();
    let mut files: Vec<String> = Vec::new();
    let mut call_fn: Option<String> = None;
    let mut args_text = String::new();
    let mut args_file: Option<String> = None;
    let mut json_file: Option<String> = None;
    let mut fuel: i64 = DEFAULT_FUEL;
    let mut show_time = false;

    let mut i = 0;
    while i < argv.len() {
        match argv[i].as_str() {
            "--call" if i + 1 < argv.len() => { call_fn = Some(argv[i + 1].clone()); i += 2; }
            "--args" if i + 1 < argv.len() => { args_text = argv[i + 1].clone(); i += 2; }
            "--args-file" if i + 1 < argv.len() => { args_file = Some(argv[i + 1].clone()); i += 2; }
            "--json-file" if i + 1 < argv.len() => { json_file = Some(argv[i + 1].clone()); i += 2; }
            "--fuel" if i + 1 < argv.len() => { fuel = argv[i + 1].parse().unwrap_or(DEFAULT_FUEL); i += 2; }
            "--time" => { show_time = true; i += 1; }
            _ => { files.push(argv[i].clone()); i += 1; }
        }
    }
    let fn_name = match call_fn {
        Some(f) => f,
        None => {
            eprintln!("usage: kc-interp-rs PROGRAM.kc... --call FN [--args TEXT | --args-file PATH] [--json-file PATH] [--fuel N] [--time]");
            std::process::exit(1);
        }
    };

    let run = || -> Result<EvalResult, String> {
        let prog = Program::load(&files)?;
        let atext = if let Some(ref af) = args_file {
            let bytes = fs::read(af).map_err(|e| format!("read {}: {}", af, e))?;
            String::from_utf8(bytes).map_err(|_| "bad utf-8 in args-file".to_string())?
        } else {
            args_text.clone()
        };
        let empty_scope = HashSet::new();
        let mut arg_vals = Vec::new();
        for f in read_source(&atext)? {
            let ds = desugar(&f)?;
            let ce = prog.check_expr(&ds, &empty_scope)?;
            arg_vals.push(parse_const_val(&ce)?);
        }
        if let Some(ref jf) = json_file {
            let data = fs::read(jf).map_err(|e| format!("read {}: {}", jf, e))?;
            arg_vals.push(json_lines(&data));
        }
        let (params, body) = match prog.entries.get(&fn_name) {
            Some(Entry::Global { params, body, .. }) if params.len() == arg_vals.len() => {
                (params.clone(), body.clone())
            }
            _ => return Err(format!("bad entry call {}/{}", fn_name, arg_vals.len())),
        };
        let t0 = Instant::now();
        let res = if fuel <= 0 {
            EvalResult::Abort(Val::con("OutOfFuel", Vec::new()), Val::int(BigInt::zero()))
        } else {
            let env = env_bind(&params, arg_vals, Rc::new(EnvNode::Nil));
            eval_cek(&prog, body, env, fuel - 1)
        };
        if show_time {
            eprintln!("{:.3}s", t0.elapsed().as_secs_f64());
        }
        Ok(res)
    };

    match run() {
        Ok(res) => println!("{}", show_result(&res)),
        Err(_) => println!("(static-error)"),
    }
}
