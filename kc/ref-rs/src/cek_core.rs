//! kc/ref-rs/src/cek_core.rs -- Pure, flat Vec-indexed KC CEK + S-1 + S-2 core (OP-5).
//!
//! Designed specifically for mechanical Rust-to-Lean extraction (Charon + Aeneas)
//! and 1-to-1 correspondence with `meta/proofs/O_INT_1_Rust.lean`:
//!   - Zero `unsafe` (`#![forbid(unsafe_code)]` at crate root)
//!   - Zero `Rc`, zero `Box`, zero `RefCell`, zero trait objects, zero closures
//!   - Zero `std::collections::HashMap` (uses deterministic flat `Vec<u32>` tables,
//!     avoiding `RandomState` OS entropy and `hashbrown` unsafe internals)
//!   - All AST nodes, constructor values, closures, BigInts, and lexical
//!     environments live in append-only `Vec` arenas indexed by `u32`.

use std::cmp::Ordering;

pub type SymId = u32;
pub type ExprId = u32;
pub type EnvId = u32;

pub const ENV_NIL: EnvId = u32::MAX;
const HC_EMPTY: u32 = u32::MAX;
const HC_CAP: usize = 1 << 20; // 1,048,576 open-addressing slots (S-1)
const MEMO_CAP: usize = 1 << 20; // 1,048,576 open-addressing slots (S-2)
const INFO_LIMIT: usize = 700_000;
const MEMO_LIMIT: usize = 700_000;

// =========================================================================
// Arbitrary-precision signed integer (little-endian base 2^32, canonical)
// =========================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt {
    pub neg: bool,
    pub limbs: Vec<u32>,
}

impl BigInt {
    pub fn zero() -> Self {
        BigInt { neg: false, limbs: Vec::new() }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn from_u64(mag: u64) -> Self {
        if mag == 0 {
            return Self::zero();
        }
        let lo = mag as u32;
        let hi = (mag >> 32) as u32;
        let limbs = if hi != 0 { vec![lo, hi] } else { vec![lo] };
        BigInt { neg: false, limbs }
    }

    pub fn from_i64(n: i64) -> Self {
        if n == 0 {
            return Self::zero();
        }
        let neg = n < 0;
        let mag = n.unsigned_abs();
        let mut out = Self::from_u64(mag);
        out.neg = neg;
        out
    }

    pub fn to_i64(&self) -> Option<i64> {
        if self.limbs.is_empty() {
            return Some(0);
        }
        if self.limbs.len() > 2 {
            return None;
        }
        let lo = self.limbs[0] as u64;
        let hi = if self.limbs.len() == 2 { self.limbs[1] as u64 } else { 0 };
        let mag = (hi << 32) | lo;
        if !self.neg {
            if mag <= (i64::MAX as u64) { Some(mag as i64) } else { None }
        } else if mag <= (i64::MAX as u64) {
            Some(-(mag as i64))
        } else if mag == (i64::MAX as u64) + 1 {
            Some(i64::MIN)
        } else {
            None
        }
    }

    pub fn norm(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    pub fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        let mut i = a.len();
        while i > 0 {
            i -= 1;
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    pub fn cmp_signed(&self, other: &Self) -> Ordering {
        if self.neg != other.neg {
            return if self.neg { Ordering::Less } else { Ordering::Greater };
        }
        let c = Self::cmp_mag(&self.limbs, &other.limbs);
        if self.neg { c.reverse() } else { c }
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let m = if a.len() > b.len() { a.len() } else { b.len() };
        let mut r = Vec::with_capacity(m + 1);
        let mut carry: u64 = 0;
        let mut i = 0;
        while i < m {
            let av = if i < a.len() { a[i] as u64 } else { 0 };
            let bv = if i < b.len() { b[i] as u64 } else { 0 };
            let s = av + bv + carry;
            r.push(s as u32);
            carry = s >> 32;
            i += 1;
        }
        if carry != 0 {
            r.push(carry as u32);
        }
        r
    }

    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut r = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        let mut i = 0;
        while i < a.len() {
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
            i += 1;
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
        let mut i = 0;
        while i < a.len() {
            let mut carry: u64 = 0;
            let ai = a[i] as u64;
            let mut j = 0;
            while j < b.len() {
                let p = ai * (b[j] as u64) + (r[i + j] as u64) + carry;
                r[i + j] = p as u32;
                carry = p >> 32;
                j += 1;
            }
            r[i + b.len()] = carry as u32;
            i += 1;
        }
        while r.last() == Some(&0) {
            r.pop();
        }
        r
    }

    fn divmod_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        if Self::cmp_mag(a, b) == Ordering::Less {
            return (Vec::new(), a.to_vec());
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            let mut i = a.len();
            while i > 0 {
                i -= 1;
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
        let n = b.len();
        let m = a.len() - n;
        let s = b[n - 1].leading_zeros();
        let mut v = vec![0u32; n];
        let mut u = vec![0u32; a.len() + 1];
        if s > 0 {
            let mut i = n - 1;
            while i > 0 {
                v[i] = (b[i] << s) | (b[i - 1] >> (32 - s));
                i -= 1;
            }
            v[0] = b[0] << s;
            u[a.len()] = a[a.len() - 1] >> (32 - s);
            let mut k = a.len() - 1;
            while k > 0 {
                u[k] = (a[k] << s) | (a[k - 1] >> (32 - s));
                k -= 1;
            }
            u[0] = a[0] << s;
        } else {
            v.copy_from_slice(b);
            u[..a.len()].copy_from_slice(a);
        }
        let mut q = vec![0u32; m + 1];
        let vn1 = v[n - 1] as u64;
        let vn2 = v[n - 2] as u64;
        let mut j_plus_1 = m + 1;
        while j_plus_1 > 0 {
            let j = j_plus_1 - 1;
            j_plus_1 -= 1;
            let top = ((u[j + n] as u64) << 32) | (u[j + n - 1] as u64);
            let mut qhat = top / vn1;
            let mut rhat = top % vn1;
            while qhat >= (1u64 << 32) || qhat * vn2 > ((rhat << 32) | (u[j + n - 2] as u64)) {
                qhat -= 1;
                rhat += vn1;
                if rhat >= (1u64 << 32) {
                    break;
                }
            }
            let mut borrow: i128 = 0;
            let mut i = 0;
            while i < n {
                let p = (qhat as u128) * (v[i] as u128);
                let t = (u[j + i] as i128) - ((p & 0xFFFF_FFFF) as i128) - borrow;
                u[j + i] = (t & 0xFFFF_FFFF) as u32;
                borrow = ((p >> 32) as i128) - (t >> 32);
                i += 1;
            }
            let t = (u[j + n] as i128) - borrow;
            u[j + n] = (t & 0xFFFF_FFFF) as u32;
            if t < 0 {
                qhat -= 1;
                let mut carry: u64 = 0;
                let mut k = 0;
                while k < n {
                    let sum = (u[j + k] as u64) + (v[k] as u64) + carry;
                    u[j + k] = sum as u32;
                    carry = sum >> 32;
                    k += 1;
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
            let mut i = 0;
            while i < n - 1 {
                r[i] = (u[i] >> s) | (u[i + 1] << (32 - s));
                i += 1;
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

    pub fn add(&self, other: &Self) -> Self {
        let mut out = if self.neg == other.neg {
            BigInt { neg: self.neg, limbs: Self::add_mag(&self.limbs, &other.limbs) }
        } else {
            match Self::cmp_mag(&self.limbs, &other.limbs) {
                Ordering::Greater | Ordering::Equal => {
                    BigInt { neg: self.neg, limbs: Self::sub_mag(&self.limbs, &other.limbs) }
                }
                Ordering::Less => {
                    BigInt { neg: other.neg, limbs: Self::sub_mag(&other.limbs, &self.limbs) }
                }
            }
        };
        out.norm();
        out
    }

    pub fn sub(&self, other: &Self) -> Self {
        let mut neg_other = other.clone();
        if !neg_other.is_zero() {
            neg_other.neg = !neg_other.neg;
        }
        self.add(&neg_other)
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut out = BigInt {
            neg: self.neg != other.neg,
            limbs: Self::mul_mag(&self.limbs, &other.limbs),
        };
        out.norm();
        out
    }

    pub fn floor_divmod(&self, other: &Self) -> (Self, Self) {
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
// Flat Arena-Indexed KC Core AST (`CoreProg`)
// =========================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrimOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Lt,
    EqNum,
    Equal,
    IntP,
}

#[derive(Clone, Copy, Debug)]
pub struct MatchClause {
    pub is_default: bool,
    pub ctor: SymId,
    pub arity: usize,
    pub body: ExprId,
}

#[derive(Clone, Debug)]
pub enum CoreExpr {
    IntSmall(i64),
    IntBig(BigInt),
    StrLit(Vec<u32>),
    Var(u32), // de Bruijn index into lexical EnvCell chain (0 = innermost)
    Con(SymId, Vec<ExprId>),
    Global(SymId, Vec<ExprId>),
    Prim(PrimOp, Vec<ExprId>),
    Lam(usize, ExprId),
    Call(Vec<ExprId>),
    Let(ExprId, ExprId),
    Abort(ExprId, ExprId),
    Match(ExprId, Vec<MatchClause>),
}

#[derive(Clone, Copy, Debug)]
pub struct GlobalDef {
    pub arity: usize,
    pub body: ExprId,
    pub memo: bool,
}

pub struct CoreProg {
    pub exprs: Vec<CoreExpr>,
    pub globals: Vec<Option<GlobalDef>>, // indexed directly by SymId
    pub s_false: SymId,
    pub s_true: SymId,
    pub s_nil: SymId,
    pub s_cons: SymId,
    pub s_type_error: SymId,
    pub s_match_failure: SymId,
    pub s_out_of_fuel: SymId,
}

// =========================================================================
// Flat Arena-Indexed Value Store (S-1 Hash-Consing + S-2 Memoization)
// =========================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Val {
    Small(i64),
    Big(u32),
    Con(u32),
    Clos(u32),
}

#[derive(Clone, Debug)]
pub struct ConNode {
    pub tag: SymId,
    pub fields: Vec<Val>,
    pub hash: u64,
    pub has_closure: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct ClosureNode {
    pub arity: usize,
    pub body: ExprId,
    pub env: EnvId,
}

#[derive(Clone, Copy, Debug)]
pub struct EnvCell {
    pub val: Val,
    pub next: EnvId,
}

#[derive(Clone, Debug)]
pub struct MemoEntry {
    pub gid: SymId,
    pub args: Vec<Val>,
    pub hash: u64,
    pub result: Val,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalResult {
    Value(Val),
    Abort(Val, Val),
}

pub struct ArenaStore {
    pub bigs: Vec<BigInt>,
    pub cons: Vec<ConNode>,
    pub closures: Vec<ClosureNode>,
    pub envs: Vec<EnvCell>,
    hc_slots: Vec<u32>,
    hc_count: usize,
    memo_entries: Vec<MemoEntry>,
    memo_slots: Vec<u32>,
    pub v_false: Val,
    pub v_true: Val,
    pub v_nil: Val,
    pub v_type_error: Val,
    pub v_match_failure: Val,
    pub v_out_of_fuel: Val,
}

#[inline]
pub fn mix64(h: u64, x: u64) -> u64 {
    let mut z = h.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(x);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

impl ArenaStore {
    pub fn new(prog: &CoreProg) -> Self {
        let mut s = ArenaStore {
            bigs: Vec::new(),
            cons: Vec::new(),
            closures: Vec::new(),
            envs: Vec::new(),
            hc_slots: vec![HC_EMPTY; HC_CAP],
            hc_count: 0,
            memo_entries: Vec::new(),
            memo_slots: vec![HC_EMPTY; MEMO_CAP],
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

    pub fn mk_int(&mut self, mut bi: BigInt) -> Val {
        bi.norm();
        if let Some(sm) = bi.to_i64() {
            return Val::Small(sm);
        }
        let mut i = 0;
        while i < self.bigs.len() {
            if self.bigs[i] == bi {
                return Val::Big(i as u32);
            }
            i += 1;
        }
        let id = self.bigs.len() as u32;
        self.bigs.push(bi);
        Val::Big(id)
    }

    pub fn get_bigint(&self, v: Val) -> Option<BigInt> {
        match v {
            Val::Small(n) => Some(BigInt::from_i64(n)),
            Val::Big(id) => Some(self.bigs[id as usize].clone()),
            _ => None,
        }
    }

    pub fn is_int(&self, v: Val) -> bool {
        matches!(v, Val::Small(_) | Val::Big(_))
    }

    pub fn has_closure(&self, v: Val) -> bool {
        match v {
            Val::Small(_) | Val::Big(_) => false,
            Val::Clos(_) => true,
            Val::Con(id) => self.cons[id as usize].has_closure,
        }
    }

    pub fn val_hash(&self, v: Val) -> u64 {
        match v {
            Val::Small(n) => mix64(1, n as u64),
            Val::Big(id) => {
                let bi = &self.bigs[id as usize];
                let mut h = mix64(2, if bi.neg { 1 } else { 0 });
                let mut i = 0;
                while i < bi.limbs.len() {
                    h = mix64(h, bi.limbs[i] as u64);
                    i += 1;
                }
                h
            }
            Val::Con(id) => self.cons[id as usize].hash,
            Val::Clos(_) => 7,
        }
    }

    pub fn mk_con(&mut self, tag: SymId, fields: Vec<Val>) -> Val {
        let mut h = mix64(3, tag as u64);
        let mut has_clos = false;
        let mut i = 0;
        while i < fields.len() {
            let f = fields[i];
            h = mix64(h, self.val_hash(f));
            if self.has_closure(f) {
                has_clos = true;
            }
            i += 1;
        }
        let mask = HC_CAP - 1;
        if !has_clos {
            let mut pos = (h as usize) & mask;
            loop {
                let slot = self.hc_slots[pos];
                if slot == HC_EMPTY {
                    break;
                }
                let node = &self.cons[slot as usize];
                if node.hash == h && node.tag == tag && node.fields == fields {
                    return Val::Con(slot);
                }
                pos = (pos + 1) & mask;
            }
        }
        let cid = self.cons.len() as u32;
        self.cons.push(ConNode { tag, fields, hash: h, has_closure: has_clos });
        if !has_clos {
            if self.hc_count >= INFO_LIMIT {
                self.hc_slots.fill(HC_EMPTY);
                self.hc_count = 0;
            }
            let mut pos = (h as usize) & mask;
            while self.hc_slots[pos] != HC_EMPTY {
                pos = (pos + 1) & mask;
            }
            self.hc_slots[pos] = cid;
            self.hc_count += 1;
        }
        Val::Con(cid)
    }

    pub fn mk_clos(&mut self, arity: usize, body: ExprId, env: EnvId) -> Val {
        let id = self.closures.len() as u32;
        self.closures.push(ClosureNode { arity, body, env });
        Val::Clos(id)
    }

    pub fn mk_bool(&self, b: bool) -> Val {
        if b { self.v_true } else { self.v_false }
    }

    pub fn mk_codepoint_list(&mut self, s_cons: SymId, cps: &[u32]) -> Val {
        let mut acc = self.v_nil;
        let mut i = cps.len();
        while i > 0 {
            i -= 1;
            acc = self.mk_con(s_cons, vec![Val::Small(cps[i] as i64), acc]);
        }
        acc
    }

    pub fn mk_list(&mut self, s_cons: SymId, items: &[Val]) -> Val {
        let mut acc = self.v_nil;
        let mut i = items.len();
        while i > 0 {
            i -= 1;
            acc = self.mk_con(s_cons, vec![items[i], acc]);
        }
        acc
    }

    pub fn env_push(&mut self, val: Val, next: EnvId) -> EnvId {
        let id = self.envs.len() as u32;
        self.envs.push(EnvCell { val, next });
        id
    }

    pub fn env_bind(&mut self, vals: &[Val], mut env: EnvId) -> EnvId {
        let mut i = vals.len();
        while i > 0 {
            i -= 1;
            env = self.env_push(vals[i], env);
        }
        env
    }

    pub fn env_lookup(&self, mut env: EnvId, mut idx: u32) -> Val {
        while idx > 0 {
            env = self.envs[env as usize].next;
            idx -= 1;
        }
        self.envs[env as usize].val
    }

    pub fn val_eq(&self, a: Val, b: Val) -> bool {
        if a == b {
            return true;
        }
        let mut todo: Vec<(Val, Val)> = vec![(a, b)];
        while let Some((x, y)) = todo.pop() {
            if x == y {
                continue;
            }
            match (x, y) {
                (Val::Big(ix), Val::Big(iy)) => {
                    if self.bigs[ix as usize] != self.bigs[iy as usize] {
                        return false;
                    }
                }
                (Val::Con(ix), Val::Con(iy)) => {
                    let nx = &self.cons[ix as usize];
                    let ny = &self.cons[iy as usize];
                    if nx.hash != ny.hash || nx.tag != ny.tag || nx.fields.len() != ny.fields.len() {
                        return false;
                    }
                    let mut i = 0;
                    while i < nx.fields.len() {
                        todo.push((nx.fields[i], ny.fields[i]));
                        i += 1;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    pub fn val_list_eq(&self, xs: &[Val], ys: &[Val]) -> bool {
        if xs.len() != ys.len() {
            return false;
        }
        let mut i = 0;
        while i < xs.len() {
            if !self.val_eq(xs[i], ys[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    pub fn memo_lookup(&self, gid: SymId, args: &[Val]) -> (Option<Val>, Option<u64>) {
        let mut i = 0;
        let mut h = mix64(5, gid as u64);
        while i < args.len() {
            if self.has_closure(args[i]) {
                return (None, None);
            }
            h = mix64(h, self.val_hash(args[i]));
            i += 1;
        }
        let mask = MEMO_CAP - 1;
        let mut pos = (h as usize) & mask;
        loop {
            let slot = self.memo_slots[pos];
            if slot == HC_EMPTY {
                return (None, Some(h));
            }
            let ent = &self.memo_entries[slot as usize];
            if ent.hash == h && ent.gid == gid && self.val_list_eq(&ent.args, args) {
                return (Some(ent.result), Some(h));
            }
            pos = (pos + 1) & mask;
        }
    }

    pub fn memo_store(&mut self, gid: SymId, args: Vec<Val>, hash: u64, result: Val) {
        if self.memo_entries.len() >= MEMO_LIMIT {
            self.memo_entries.clear();
            self.memo_slots.fill(HC_EMPTY);
        }
        let mask = MEMO_CAP - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.memo_slots[pos];
            if slot == HC_EMPTY {
                let id = self.memo_entries.len() as u32;
                self.memo_entries.push(MemoEntry { gid, args, hash, result });
                self.memo_slots[pos] = id;
                return;
            }
            let ent = &self.memo_entries[slot as usize];
            if ent.hash == hash && ent.gid == gid && self.val_list_eq(&ent.args, &args) {
                self.memo_entries[slot as usize].result = result;
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    pub fn apply_prim(&mut self, prog: &CoreProg, op: PrimOp, vals: &[Val]) -> EvalResult {
        if op == PrimOp::IntP {
            return EvalResult::Value(self.mk_bool(self.is_int(vals[0])));
        }
        if op == PrimOp::Equal {
            if !self.has_closure(vals[0]) && !self.has_closure(vals[1]) {
                return EvalResult::Value(self.mk_bool(self.val_eq(vals[0], vals[1])));
            }
            let p = self.mk_list(prog.s_cons, vals);
            return EvalResult::Abort(self.v_type_error, p);
        }
        if let (Val::Small(a), Val::Small(b)) = (vals[0], vals[1]) {
            match op {
                PrimOp::Add => {
                    if let Some(r) = a.checked_add(b) {
                        return EvalResult::Value(Val::Small(r));
                    }
                }
                PrimOp::Sub => {
                    if let Some(r) = a.checked_sub(b) {
                        return EvalResult::Value(Val::Small(r));
                    }
                }
                PrimOp::Mul => {
                    if let Some(r) = a.checked_mul(b) {
                        return EvalResult::Value(Val::Small(r));
                    }
                }
                PrimOp::Lt => return EvalResult::Value(self.mk_bool(a < b)),
                PrimOp::EqNum => return EvalResult::Value(self.mk_bool(a == b)),
                _ => {}
            }
        }
        if let (Some(a), Some(b)) = (self.get_bigint(vals[0]), self.get_bigint(vals[1])) {
            match op {
                PrimOp::Add => return EvalResult::Value(self.mk_int(a.add(&b))),
                PrimOp::Sub => return EvalResult::Value(self.mk_int(a.sub(&b))),
                PrimOp::Mul => return EvalResult::Value(self.mk_int(a.mul(&b))),
                PrimOp::Div if !b.is_zero() => {
                    return EvalResult::Value(self.mk_int(a.floor_divmod(&b).0));
                }
                PrimOp::Mod if !b.is_zero() => {
                    return EvalResult::Value(self.mk_int(a.floor_divmod(&b).1));
                }
                PrimOp::Lt => {
                    return EvalResult::Value(self.mk_bool(a.cmp_signed(&b) == Ordering::Less));
                }
                PrimOp::EqNum => return EvalResult::Value(self.mk_bool(a == b)),
                _ => {}
            }
        }
        let p = self.mk_list(prog.s_cons, vals);
        EvalResult::Abort(self.v_type_error, p)
    }
}

// =========================================================================
// Explicit-Stack Flat CEK + S-2 Memo Evaluator (`run_cek`)
// =========================================================================

#[derive(Clone, Copy, Debug)]
enum ArgsHead {
    Con(SymId),
    Prim(PrimOp),
    Global(SymId),
    Call,
    Abort,
}

enum Frame {
    Args {
        head: ArgsHead,
        done: Vec<Val>,
        todo_expr: ExprId,
        next_idx: usize,
        total: usize,
        env: EnvId,
    },
    Let {
        body: ExprId,
        env: EnvId,
    },
    Match {
        match_expr: ExprId,
        env: EnvId,
    },
    Memo {
        gid: SymId,
        args: Vec<Val>,
        hash: u64,
    },
}

enum Mode {
    Eval(ExprId),
    Next,
    Return(Val),
}

fn child_expr_at(node: &CoreExpr, idx: usize) -> ExprId {
    match node {
        CoreExpr::Con(_, xs)
        | CoreExpr::Global(_, xs)
        | CoreExpr::Prim(_, xs)
        | CoreExpr::Call(xs) => xs[idx],
        CoreExpr::Abort(e1, e2) => {
            if idx == 0 { *e1 } else { *e2 }
        }
        _ => 0,
    }
}

pub fn run_cek(
    prog: &CoreProg,
    store: &mut ArenaStore,
    init_expr: ExprId,
    init_env: EnvId,
    mut fuel: i64,
) -> EvalResult {
    let mut mode = Mode::Eval(init_expr);
    let mut env = init_env;
    let mut frames: Vec<Frame> = Vec::new();

    loop {
        match mode {
            Mode::Eval(eid) => match &prog.exprs[eid as usize] {
                CoreExpr::IntSmall(n) => mode = Mode::Return(Val::Small(*n)),
                CoreExpr::IntBig(bi) => {
                    let v = store.mk_int(bi.clone());
                    mode = Mode::Return(v);
                }
                CoreExpr::StrLit(cps) => {
                    let v = store.mk_codepoint_list(prog.s_cons, cps);
                    mode = Mode::Return(v);
                }
                CoreExpr::Var(idx) => mode = Mode::Return(store.env_lookup(env, *idx)),
                CoreExpr::Lam(arity, body) => {
                    let v = store.mk_clos(*arity, *body, env);
                    mode = Mode::Return(v);
                }
                CoreExpr::Let(e1, e2) => {
                    frames.push(Frame::Let { body: *e2, env });
                    mode = Mode::Eval(*e1);
                }
                CoreExpr::Match(scr, _) => {
                    frames.push(Frame::Match { match_expr: eid, env });
                    mode = Mode::Eval(*scr);
                }
                CoreExpr::Con(tag, args) => {
                    if args.is_empty() {
                        let v = store.mk_con(*tag, Vec::new());
                        mode = Mode::Return(v);
                    } else {
                        frames.push(Frame::Args {
                            head: ArgsHead::Con(*tag),
                            done: Vec::with_capacity(args.len()),
                            todo_expr: eid,
                            next_idx: 0,
                            total: args.len(),
                            env,
                        });
                        mode = Mode::Next;
                    }
                }
                CoreExpr::Prim(op, args) => {
                    frames.push(Frame::Args {
                        head: ArgsHead::Prim(*op),
                        done: Vec::with_capacity(args.len()),
                        todo_expr: eid,
                        next_idx: 0,
                        total: args.len(),
                        env,
                    });
                    mode = Mode::Next;
                }
                CoreExpr::Global(gid, args) => {
                    frames.push(Frame::Args {
                        head: ArgsHead::Global(*gid),
                        done: Vec::with_capacity(args.len()),
                        todo_expr: eid,
                        next_idx: 0,
                        total: args.len(),
                        env,
                    });
                    mode = Mode::Next;
                }
                CoreExpr::Call(args) => {
                    frames.push(Frame::Args {
                        head: ArgsHead::Call,
                        done: Vec::with_capacity(args.len()),
                        todo_expr: eid,
                        next_idx: 0,
                        total: args.len(),
                        env,
                    });
                    mode = Mode::Next;
                }
                CoreExpr::Abort(_, _) => {
                    frames.push(Frame::Args {
                        head: ArgsHead::Abort,
                        done: Vec::with_capacity(2),
                        todo_expr: eid,
                        next_idx: 0,
                        total: 2,
                        env,
                    });
                    mode = Mode::Next;
                }
            },
            Mode::Next => {
                let step_child = if let Some(Frame::Args {
                    todo_expr,
                    next_idx,
                    total,
                    env: fenv,
                    ..
                }) = frames.last_mut()
                {
                    if *next_idx < *total {
                        let ce = child_expr_at(&prog.exprs[*todo_expr as usize], *next_idx);
                        *next_idx += 1;
                        env = *fenv;
                        Some(ce)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(ce) = step_child {
                    mode = Mode::Eval(ce);
                } else if let Some(Frame::Args { head, done, .. }) = frames.pop() {
                    match head {
                        ArgsHead::Con(tag) => {
                            let v = store.mk_con(tag, done);
                            mode = Mode::Return(v);
                        }
                        ArgsHead::Prim(op) => match store.apply_prim(prog, op, &done) {
                            EvalResult::Value(v) => mode = Mode::Return(v),
                            ab => return ab,
                        },
                        ArgsHead::Abort => {
                            return EvalResult::Abort(done[0], done[1]);
                        }
                        ArgsHead::Global(gid) => {
                            if fuel <= 0 {
                                return EvalResult::Abort(store.v_out_of_fuel, Val::Small(0));
                            }
                            fuel -= 1;
                            let gdef = prog.globals[gid as usize].unwrap();
                            if gdef.memo {
                                let (hit, mhash) = store.memo_lookup(gid, &done);
                                if let Some(v) = hit {
                                    mode = Mode::Return(v);
                                    continue;
                                }
                                if let Some(h) = mhash {
                                    frames.push(Frame::Memo { gid, args: done.clone(), hash: h });
                                }
                            }
                            env = store.env_bind(&done, ENV_NIL);
                            mode = Mode::Eval(gdef.body);
                        }
                        ArgsHead::Call => {
                            let fval = done[0];
                            if let Val::Clos(cid) = fval {
                                let cl = store.closures[cid as usize];
                                if cl.arity == done.len() - 1 {
                                    if fuel <= 0 {
                                        return EvalResult::Abort(
                                            store.v_out_of_fuel,
                                            Val::Small(0),
                                        );
                                    }
                                    fuel -= 1;
                                    env = store.env_bind(&done[1..], cl.env);
                                    mode = Mode::Eval(cl.body);
                                } else {
                                    return EvalResult::Abort(store.v_type_error, fval);
                                }
                            } else {
                                return EvalResult::Abort(store.v_type_error, fval);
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
                            if let Some(Frame::Memo { gid, args, hash }) = frames.pop() {
                                store.memo_store(gid, args, hash, val);
                            }
                            mode = Mode::Return(val);
                        }
                        Frame::Let { .. } => {
                            if let Some(Frame::Let { body, env: fenv }) = frames.pop() {
                                env = store.env_push(val, fenv);
                                mode = Mode::Eval(body);
                            }
                        }
                        Frame::Match { .. } => {
                            let Some(Frame::Match { match_expr, env: fenv }) = frames.pop() else {
                                return EvalResult::Abort(store.v_match_failure, val);
                            };
                            let CoreExpr::Match(_, ref clauses) = prog.exprs[match_expr as usize]
                            else {
                                return EvalResult::Abort(store.v_match_failure, val);
                            };
                            let mut matched: Option<(ExprId, EnvId)> = None;
                            let mut ci = 0;
                            while ci < clauses.len() {
                                let cl = clauses[ci];
                                if cl.is_default {
                                    matched = Some((cl.body, fenv));
                                    break;
                                }
                                if let Val::Con(cid) = val {
                                    if store.cons[cid as usize].tag == cl.ctor
                                        && store.cons[cid as usize].fields.len() == cl.arity
                                    {
                                        let fields = store.cons[cid as usize].fields.clone();
                                        let nenv = store.env_bind(&fields, fenv);
                                        matched = Some((cl.body, nenv));
                                        break;
                                    }
                                }
                                ci += 1;
                            }
                            if let Some((body, nenv)) = matched {
                                env = nenv;
                                mode = Mode::Eval(body);
                            } else {
                                return EvalResult::Abort(store.v_match_failure, val);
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
