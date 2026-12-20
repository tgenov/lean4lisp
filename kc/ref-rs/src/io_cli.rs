//! kc/ref-rs/src/io_cli.rs -- Untrusted reader, static checker, JSON step, and CLI
//! front-end driving the pure flat-arena `cek_core` evaluator (OP-5).

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::time::Instant;

use crate::cek_core::{
    run_cek, ArenaStore, BigInt, CoreExpr, CoreProg, EvalResult, ExprId, GlobalDef, MatchClause,
    PrimOp, SymId, Val, ENV_NIL,
};

const DEFAULT_FUEL: i64 = 10_000_000_000;
const BUILTIN: &str =
    "(data Bool (False) (True)) (data List (Nil) (Cons head tail)) (data Fault (TypeError) (MatchFailure) (OutOfFuel))";

pub fn parse_bigint_dec(s: &str) -> Result<BigInt, String> {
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

pub fn bigint_to_dec(bi: &BigInt) -> String {
    if bi.is_zero() {
        return "0".to_string();
    }
    let mut tmp = bi.limbs.clone();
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
    if bi.neg {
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
        while i < n
            && !bytes[i].is_ascii_whitespace()
            && !matches!(bytes[i], b'(' | b')' | b';' | b'"')
        {
            i += 1;
        }
        let tok = &text[start..i];
        let tb = tok.as_bytes();
        let is_int = (tb.first() == Some(&b'-')
            && tb.len() > 1
            && tb[1..].iter().all(|b| b.is_ascii_digit()))
            || (!tb.is_empty() && tb.iter().all(|b| b.is_ascii_digit()));
        if is_int {
            stack.last_mut().unwrap().push(Sexpr::Int(parse_bigint_dec(tok)?));
        } else {
            let starts_num = tb.first().map_or(false, |b| b.is_ascii_digit())
                || (matches!(tb.first(), Some(b'+' | b'-'))
                    && tb.get(1).map_or(false, |b| b.is_ascii_digit()));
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
                        if xs.len() != 4 {
                            return Err("bad if".into());
                        }
                        Ok(Sexpr::List(vec![
                            Sexpr::Sym("match".into()),
                            desugar(&xs[1])?,
                            Sexpr::List(vec![
                                Sexpr::List(vec![Sexpr::Sym("True".into())]),
                                desugar(&xs[2])?,
                            ]),
                            Sexpr::List(vec![
                                Sexpr::List(vec![Sexpr::Sym("False".into())]),
                                desugar(&xs[3])?,
                            ]),
                        ]))
                    }
                    "let*" => {
                        if xs.len() != 3 {
                            return Err("bad let*".into());
                        }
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
                        if xs.len() != 3 {
                            return Err("and takes 2 arguments".into());
                        }
                        desugar(&Sexpr::List(vec![
                            Sexpr::Sym("if".into()),
                            xs[1].clone(),
                            xs[2].clone(),
                            Sexpr::List(vec![Sexpr::Sym("False".into())]),
                        ]))
                    }
                    "or" => {
                        if xs.len() != 3 {
                            return Err("or takes 2 arguments".into());
                        }
                        desugar(&Sexpr::List(vec![
                            Sexpr::Sym("if".into()),
                            xs[1].clone(),
                            Sexpr::List(vec![Sexpr::Sym("True".into())]),
                            xs[2].clone(),
                        ]))
                    }
                    "cond" => {
                        if xs.len() < 2 {
                            return Err("bad cond".into());
                        }
                        let last = xs.last().unwrap();
                        let mut acc = match last {
                            Sexpr::List(pair)
                                if pair.len() == 2 && sym_of(&pair[0]) == Some("else") =>
                            {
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
                        if xs.len() < 2 {
                            return Err("bad match".into());
                        }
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
                        if xs.len() != 3 {
                            return Err("bad lambda".into());
                        }
                        Ok(Sexpr::List(vec![xs[0].clone(), xs[1].clone(), desugar(&xs[2])?]))
                    }
                    "let" => {
                        if xs.len() != 4 {
                            return Err("bad let".into());
                        }
                        Ok(Sexpr::List(vec![
                            xs[0].clone(),
                            xs[1].clone(),
                            desugar(&xs[2])?,
                            desugar(&xs[3])?,
                        ]))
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

#[derive(Clone, Debug)]
enum FrontEntry {
    Keyword,
    Type,
    Prim(PrimOp, usize),
    Ctor(usize),
    RawGlobal { params: Vec<Sexpr>, body: Sexpr, memo: bool },
    Global(GlobalDef),
}

pub struct LoadedProgram {
    pub sym_names: Vec<String>,
    pub sym_ids: HashMap<String, SymId>,
    front: HashMap<SymId, FrontEntry>,
    pub core: CoreProg,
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

impl LoadedProgram {
    fn new() -> Self {
        let mut lp = LoadedProgram {
            sym_names: Vec::new(),
            sym_ids: HashMap::new(),
            front: HashMap::new(),
            core: CoreProg {
                exprs: Vec::new(),
                globals: Vec::new(),
                s_false: 0,
                s_true: 0,
                s_nil: 0,
                s_cons: 0,
                s_type_error: 0,
                s_match_failure: 0,
                s_out_of_fuel: 0,
            },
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
        for kw in [
            "data", "define", "define-memo", "lambda", "call", "let", "match", "abort", "if",
            "let*", "and", "or", "cond", "else", "list", "_",
        ] {
            let id = lp.intern(kw);
            lp.front.insert(id, FrontEntry::Keyword);
        }
        for (name, op, ar) in [
            ("+", PrimOp::Add, 2),
            ("-", PrimOp::Sub, 2),
            ("*", PrimOp::Mul, 2),
            ("div", PrimOp::Div, 2),
            ("mod", PrimOp::Mod, 2),
            ("<", PrimOp::Lt, 2),
            ("=", PrimOp::EqNum, 2),
            ("equal", PrimOp::Equal, 2),
            ("int?", PrimOp::IntP, 1),
        ] {
            let id = lp.intern(name);
            lp.front.insert(id, FrontEntry::Prim(op, ar));
        }
        lp.core.s_false = lp.intern("False");
        lp.core.s_true = lp.intern("True");
        lp.core.s_nil = lp.intern("Nil");
        lp.core.s_cons = lp.intern("Cons");
        lp.core.s_type_error = lp.intern("TypeError");
        lp.core.s_match_failure = lp.intern("MatchFailure");
        lp.core.s_out_of_fuel = lp.intern("OutOfFuel");
        lp.s_jtrue = lp.intern("JTrue");
        lp.s_jfalse = lp.intern("JFalse");
        lp.s_jnull = lp.intern("JNull");
        lp.s_jbad = lp.intern("JBad");
        lp.s_jint = lp.intern("JInt");
        lp.s_jstr = lp.intern("JStr");
        lp.s_jarr = lp.intern("JArr");
        lp.s_jobj = lp.intern("JObj");
        lp.s_jfield = lp.intern("JField");
        lp
    }

    pub fn intern(&mut self, name: &str) -> SymId {
        if let Some(&id) = self.sym_ids.get(name) {
            return id;
        }
        let id = self.sym_names.len() as SymId;
        self.sym_names.push(name.to_string());
        self.sym_ids.insert(name.to_string(), id);
        self.core.globals.push(None);
        id
    }

    fn push_expr(&mut self, node: CoreExpr) -> ExprId {
        let id = self.core.exprs.len() as ExprId;
        self.core.exprs.push(node);
        id
    }

    fn declare(&mut self, name: &str, entry: FrontEntry) -> Result<SymId, String> {
        let id = self.intern(name);
        if self.front.contains_key(&id) {
            return Err(format!("repeated name {}", name));
        }
        self.front.insert(id, entry);
        Ok(id)
    }

    fn declare_decl(&mut self, d: &Sexpr) -> Result<(), String> {
        if head_is(d, "data") {
            let Sexpr::List(xs) = d else { unreachable!() };
            if xs.len() < 3 {
                return Err("bad data".into());
            }
            let tname = sym_of(&xs[1]).ok_or("bad data name")?;
            self.declare(tname, FrontEntry::Type)?;
            for c in &xs[2..] {
                let Sexpr::List(cs) = c else { return Err("bad ctor".into()) };
                if cs.is_empty() {
                    return Err("bad ctor".into());
                }
                let cname = sym_of(&cs[0]).ok_or("bad ctor name")?;
                let mut seen = HashSet::new();
                for f in &cs[1..] {
                    let fnm = sym_of(f).ok_or("bad field name")?;
                    if !seen.insert(fnm) {
                        return Err("field twice".into());
                    }
                }
                self.declare(cname, FrontEntry::Ctor(cs.len() - 1))?;
            }
            Ok(())
        } else if head_is(d, "define") || head_is(d, "define-memo") {
            let Sexpr::List(xs) = d else { unreachable!() };
            let memo = head_is(d, "define-memo");
            if xs.len() != 3 {
                return Err("bad define".into());
            }
            let Sexpr::List(sig) = &xs[1] else { return Err("bad define sig".into()) };
            if sig.is_empty() {
                return Err("bad define sig".into());
            }
            let gname = sym_of(&sig[0]).ok_or("bad global name")?;
            self.declare(
                gname,
                FrontEntry::RawGlobal {
                    params: sig[1..].to_vec(),
                    body: xs[2].clone(),
                    memo,
                },
            )?;
            Ok(())
        } else {
            Err("bad declaration".into())
        }
    }

    fn check_params(&mut self, xs: &[Sexpr]) -> Result<Vec<SymId>, String> {
        let mut out = Vec::with_capacity(xs.len());
        let mut seen = HashSet::new();
        for x in xs {
            let name = sym_of(x).ok_or("bad param")?;
            let id = self.intern(name);
            if self.front.contains_key(&id) || !seen.insert(id) {
                return Err(format!("bad or duplicate param {}", name));
            }
            out.push(id);
        }
        Ok(out)
    }

    // `scope` lists bound SymIds from innermost (index 0) to outermost.
    fn check_expr(&mut self, e: &Sexpr, scope: &[SymId]) -> Result<ExprId, String> {
        match e {
            Sexpr::Int(n) => {
                if let Some(sm) = n.to_i64() {
                    Ok(self.push_expr(CoreExpr::IntSmall(sm)))
                } else {
                    Ok(self.push_expr(CoreExpr::IntBig(n.clone())))
                }
            }
            Sexpr::Sym(s) => {
                let id = self.intern(s);
                if let Some(pos) = scope.iter().position(|&x| x == id) {
                    Ok(self.push_expr(CoreExpr::Var(pos as u32)))
                } else {
                    Err(format!("unbound variable {}", s))
                }
            }
            Sexpr::Str(s) => {
                let cps: Vec<u32> = s.chars().map(|c| c as u32).collect();
                Ok(self.push_expr(CoreExpr::StrLit(cps)))
            }
            Sexpr::List(xs) if !xs.is_empty() => {
                let h = sym_of(&xs[0]).ok_or("bad head")?;
                let hid = self.intern(h);
                match h {
                    "lambda" => {
                        if xs.len() != 3 {
                            return Err("bad lambda".into());
                        }
                        let Sexpr::List(v) = &xs[1] else { return Err("bad lambda params".into()) };
                        let ps = self.check_params(v)?;
                        let mut nscope = Vec::with_capacity(ps.len() + scope.len());
                        nscope.extend_from_slice(&ps);
                        nscope.extend_from_slice(scope);
                        let body = self.check_expr(&xs[2], &nscope)?;
                        Ok(self.push_expr(CoreExpr::Lam(ps.len(), body)))
                    }
                    "let" => {
                        if xs.len() != 4 {
                            return Err("bad let".into());
                        }
                        let ps = self.check_params(&xs[1..2])?;
                        let e1 = self.check_expr(&xs[2], scope)?;
                        let mut nscope = Vec::with_capacity(1 + scope.len());
                        nscope.push(ps[0]);
                        nscope.extend_from_slice(scope);
                        let e2 = self.check_expr(&xs[3], &nscope)?;
                        Ok(self.push_expr(CoreExpr::Let(e1, e2)))
                    }
                    "call" => {
                        if xs.len() < 2 {
                            return Err("call needs fn".into());
                        }
                        let mut subs = Vec::with_capacity(xs.len() - 1);
                        for a in &xs[1..] {
                            subs.push(self.check_expr(a, scope)?);
                        }
                        Ok(self.push_expr(CoreExpr::Call(subs)))
                    }
                    "abort" => {
                        if xs.len() != 3 {
                            return Err("bad abort".into());
                        }
                        let e1 = self.check_expr(&xs[1], scope)?;
                        let e2 = self.check_expr(&xs[2], scope)?;
                        Ok(self.push_expr(CoreExpr::Abort(e1, e2)))
                    }
                    "match" => {
                        if xs.len() < 2 {
                            return Err("match needs scrutinee".into());
                        }
                        let scr = self.check_expr(&xs[1], scope)?;
                        let mut clauses = Vec::with_capacity(xs.len() - 2);
                        for cl in &xs[2..] {
                            let Sexpr::List(pair) = cl else { return Err("bad clause".into()) };
                            if pair.len() != 2 {
                                return Err("bad clause".into());
                            }
                            if sym_of(&pair[0]) == Some("_") {
                                let body = self.check_expr(&pair[1], scope)?;
                                clauses.push(MatchClause {
                                    is_default: true,
                                    ctor: 0,
                                    arity: 0,
                                    body,
                                });
                            } else if let Sexpr::List(pat) = &pair[0] {
                                if pat.is_empty() {
                                    return Err("empty pattern".into());
                                }
                                let cname = sym_of(&pat[0]).ok_or("bad pattern ctor")?;
                                let cid = self.intern(cname);
                                let ar = match self.front.get(&cid) {
                                    Some(FrontEntry::Ctor(a)) => *a,
                                    _ => return Err(format!("not a ctor: {}", cname)),
                                };
                                if pat.len() - 1 != ar {
                                    return Err("wrong pattern arity".into());
                                }
                                let vars = self.check_params(&pat[1..])?;
                                let mut nscope = Vec::with_capacity(vars.len() + scope.len());
                                nscope.extend_from_slice(&vars);
                                nscope.extend_from_slice(scope);
                                let body = self.check_expr(&pair[1], &nscope)?;
                                clauses.push(MatchClause {
                                    is_default: false,
                                    ctor: cid,
                                    arity: ar,
                                    body,
                                });
                            } else {
                                return Err("bad pattern".into());
                            }
                        }
                        Ok(self.push_expr(CoreExpr::Match(scr, clauses)))
                    }
                    _ => match self.front.get(&hid).cloned() {
                        Some(FrontEntry::Ctor(ar)) => {
                            if xs.len() - 1 != ar {
                                return Err("wrong ctor arity".into());
                            }
                            let mut subs = Vec::with_capacity(ar);
                            for a in &xs[1..] {
                                subs.push(self.check_expr(a, scope)?);
                            }
                            Ok(self.push_expr(CoreExpr::Con(hid, subs)))
                        }
                        Some(FrontEntry::Prim(op, ar)) => {
                            if xs.len() - 1 != ar {
                                return Err("wrong prim arity".into());
                            }
                            let mut subs = Vec::with_capacity(ar);
                            for a in &xs[1..] {
                                subs.push(self.check_expr(a, scope)?);
                            }
                            Ok(self.push_expr(CoreExpr::Prim(op, subs)))
                        }
                        Some(FrontEntry::RawGlobal { params, .. }) => {
                            if xs.len() - 1 != params.len() {
                                return Err("wrong global arity".into());
                            }
                            let mut subs = Vec::with_capacity(params.len());
                            for a in &xs[1..] {
                                subs.push(self.check_expr(a, scope)?);
                            }
                            Ok(self.push_expr(CoreExpr::Global(hid, subs)))
                        }
                        Some(FrontEntry::Global(gdef)) => {
                            if xs.len() - 1 != gdef.arity {
                                return Err("wrong global arity".into());
                            }
                            let mut subs = Vec::with_capacity(gdef.arity);
                            for a in &xs[1..] {
                                subs.push(self.check_expr(a, scope)?);
                            }
                            Ok(self.push_expr(CoreExpr::Global(hid, subs)))
                        }
                        _ => Err(format!("bad head {}", h)),
                    },
                }
            }
            _ => Err("empty list".into()),
        }
    }

    pub fn load(paths: &[String]) -> Result<Self, String> {
        let mut lp = LoadedProgram::new();
        for d in read_source(BUILTIN)? {
            lp.declare_decl(&d)?;
        }
        for p in paths {
            let bytes = fs::read(p).map_err(|e| format!("read {}: {}", p, e))?;
            let text =
                String::from_utf8(bytes).map_err(|_| format!("invalid utf-8 in {}", p))?;
            for d in read_source(&text)? {
                lp.declare_decl(&d)?;
            }
        }
        let gids: Vec<SymId> = lp
            .front
            .iter()
            .filter_map(|(&id, ent)| {
                if matches!(ent, FrontEntry::RawGlobal { .. }) { Some(id) } else { None }
            })
            .collect();
        for gid in gids {
            if let Some(FrontEntry::RawGlobal { params, body, memo }) = lp.front.get(&gid).cloned()
            {
                let ps = lp.check_params(&params)?;
                let ds = desugar(&body)?;
                let checked = lp.check_expr(&ds, &ps)?;
                let gdef = GlobalDef { arity: ps.len(), body: checked, memo };
                lp.front.insert(gid, FrontEntry::Global(gdef));
                lp.core.globals[gid as usize] = Some(gdef);
            }
        }
        Ok(lp)
    }
}

// =========================================================================
// Canonical Printer (C-12) & Strict RFC 8259 JSON Step (C-14)
// =========================================================================

enum PrintItem {
    Val(Val),
    Str(&'static str),
}

pub fn show_val(lp: &LoadedProgram, store: &ArenaStore, v: Val) -> String {
    let mut out = String::new();
    let mut todo = vec![PrintItem::Val(v)];
    while let Some(item) = todo.pop() {
        match item {
            PrintItem::Str(s) => out.push_str(s),
            PrintItem::Val(Val::Small(n)) => out.push_str(&n.to_string()),
            PrintItem::Val(Val::Big(id)) => out.push_str(&bigint_to_dec(&store.bigs[id as usize])),
            PrintItem::Val(Val::Clos(id)) => {
                out.push_str(&format!("#<closure {}>", store.closures[id as usize].arity));
            }
            PrintItem::Val(Val::Con(id)) => {
                let node = &store.cons[id as usize];
                out.push('(');
                out.push_str(&lp.sym_names[node.tag as usize]);
                todo.push(PrintItem::Str(")"));
                for &f in node.fields.iter().rev() {
                    todo.push(PrintItem::Val(f));
                    todo.push(PrintItem::Str(" "));
                }
            }
        }
    }
    out
}

pub fn show_result(lp: &LoadedProgram, store: &ArenaStore, r: EvalResult) -> String {
    match r {
        EvalResult::Value(v) => format!("(value {})", show_val(lp, store, v)),
        EvalResult::Abort(t, p) => {
            format!("(abort {} {})", show_val(lp, store, t), show_val(lp, store, p))
        }
    }
}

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
    fn parse_hex4(&mut self) -> Result<u32, ()> {
        if self.i + 4 > self.b.len() {
            return Err(());
        }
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
    fn parse_str(&mut self) -> Result<Vec<u32>, ()> {
        if self.i >= self.b.len() || self.b[self.i] != b'"' {
            return Err(());
        }
        self.i += 1;
        let mut cps = Vec::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            if c == b'"' {
                self.i += 1;
                return Ok(cps);
            }
            if c < 0x20 {
                return Err(());
            }
            if c == b'\\' {
                self.i += 1;
                if self.i >= self.b.len() {
                    return Err(());
                }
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
                        if (0xDC00..=0xDFFF).contains(&hi) {
                            return Err(());
                        }
                        if (0xD800..=0xDBFF).contains(&hi) {
                            if self.i + 2 > self.b.len()
                                || self.b[self.i] != b'\\'
                                || self.b[self.i + 1] != b'u'
                            {
                                return Err(());
                            }
                            self.i += 2;
                            let lo = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&lo) {
                                return Err(());
                            }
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
    fn parse_val(&mut self, lp: &LoadedProgram, store: &mut ArenaStore, depth: usize) -> Result<Val, ()> {
        if depth > 512 {
            return Err(());
        }
        self.skip_ws();
        if self.i >= self.b.len() {
            return Err(());
        }
        match self.b[self.i] {
            b'n' => {
                if self.b[self.i..].starts_with(b"null") {
                    self.i += 4;
                    Ok(store.mk_con(lp.s_jnull, Vec::new()))
                } else {
                    Err(())
                }
            }
            b't' => {
                if self.b[self.i..].starts_with(b"true") {
                    self.i += 4;
                    Ok(store.mk_con(lp.s_jtrue, Vec::new()))
                } else {
                    Err(())
                }
            }
            b'f' => {
                if self.b[self.i..].starts_with(b"false") {
                    self.i += 5;
                    Ok(store.mk_con(lp.s_jfalse, Vec::new()))
                } else {
                    Err(())
                }
            }
            b'"' => {
                let cps = self.parse_str()?;
                let vals: Vec<Val> = cps.into_iter().map(|c| Val::Small(c as i64)).collect();
                let list = store.mk_list(lp.core.s_cons, &vals);
                Ok(store.mk_con(lp.s_jstr, vec![list]))
            }
            b'[' => {
                self.i += 1;
                self.skip_ws();
                let mut items = Vec::new();
                if self.i < self.b.len() && self.b[self.i] == b']' {
                    self.i += 1;
                    let list = store.mk_list(lp.core.s_cons, &items);
                    return Ok(store.mk_con(lp.s_jarr, vec![list]));
                }
                loop {
                    items.push(self.parse_val(lp, store, depth + 1)?);
                    self.skip_ws();
                    if self.i >= self.b.len() {
                        return Err(());
                    }
                    if self.b[self.i] == b']' {
                        self.i += 1;
                        break;
                    }
                    if self.b[self.i] != b',' {
                        return Err(());
                    }
                    self.i += 1;
                }
                let list = store.mk_list(lp.core.s_cons, &items);
                Ok(store.mk_con(lp.s_jarr, vec![list]))
            }
            b'{' => {
                self.i += 1;
                self.skip_ws();
                let mut fields = Vec::new();
                if self.i < self.b.len() && self.b[self.i] == b'}' {
                    self.i += 1;
                    let list = store.mk_list(lp.core.s_cons, &fields);
                    return Ok(store.mk_con(lp.s_jobj, vec![list]));
                }
                loop {
                    self.skip_ws();
                    let kcps = self.parse_str()?;
                    let kvals: Vec<Val> = kcps.into_iter().map(|c| Val::Small(c as i64)).collect();
                    let klist = store.mk_list(lp.core.s_cons, &kvals);
                    self.skip_ws();
                    if self.i >= self.b.len() || self.b[self.i] != b':' {
                        return Err(());
                    }
                    self.i += 1;
                    let v = self.parse_val(lp, store, depth + 1)?;
                    fields.push(store.mk_con(lp.s_jfield, vec![klist, v]));
                    self.skip_ws();
                    if self.i >= self.b.len() {
                        return Err(());
                    }
                    if self.b[self.i] == b'}' {
                        self.i += 1;
                        break;
                    }
                    if self.b[self.i] != b',' {
                        return Err(());
                    }
                    self.i += 1;
                }
                let list = store.mk_list(lp.core.s_cons, &fields);
                Ok(store.mk_con(lp.s_jobj, vec![list]))
            }
            b'-' | b'0'..=b'9' => {
                let start = self.i;
                if self.b[self.i] == b'-' {
                    self.i += 1;
                }
                if self.i >= self.b.len() {
                    return Err(());
                }
                if self.b[self.i] == b'0' {
                    self.i += 1;
                } else if self.b[self.i].is_ascii_digit() {
                    while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
                        self.i += 1;
                    }
                } else {
                    return Err(());
                }
                if self.i < self.b.len() && matches!(self.b[self.i], b'.' | b'e' | b'E') {
                    return Err(());
                }
                let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| ())?;
                let bi = parse_bigint_dec(s).map_err(|_| ())?;
                let iv = store.mk_int(bi);
                Ok(store.mk_con(lp.s_jint, vec![iv]))
            }
            _ => Err(()),
        }
    }
}

fn json_line(lp: &LoadedProgram, store: &mut ArenaStore, raw: &[u8]) -> Val {
    if std::str::from_utf8(raw).is_err() {
        return store.mk_con(lp.s_jbad, Vec::new());
    }
    let mut p = JsonP { b: raw, i: 0 };
    match p.parse_val(lp, store, 0) {
        Ok(v) => {
            p.skip_ws();
            if p.i == p.b.len() { v } else { store.mk_con(lp.s_jbad, Vec::new()) }
        }
        Err(()) => store.mk_con(lp.s_jbad, Vec::new()),
    }
}

fn json_lines(lp: &LoadedProgram, store: &mut ArenaStore, data: &[u8]) -> Val {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < data.len() {
        let start = pos;
        while pos < data.len() && data[pos] != b'\n' {
            pos += 1;
        }
        let end = pos;
        if pos < data.len() && data[pos] == b'\n' {
            pos += 1;
        }
        out.push(json_line(lp, store, &data[start..end]));
    }
    store.mk_list(lp.core.s_cons, &out)
}

fn parse_const_val(prog: &CoreProg, store: &mut ArenaStore, eid: ExprId) -> Result<Val, String> {
    match &prog.exprs[eid as usize] {
        CoreExpr::IntSmall(n) => Ok(Val::Small(*n)),
        CoreExpr::IntBig(bi) => Ok(store.mk_int(bi.clone())),
        CoreExpr::StrLit(cps) => Ok(store.mk_codepoint_list(prog.s_cons, cps)),
        CoreExpr::Con(tag, args) => {
            let tag = *tag;
            let args = args.clone();
            let mut fs = Vec::with_capacity(args.len());
            for a in args {
                fs.push(parse_const_val(prog, store, a)?);
            }
            Ok(store.mk_con(tag, fs))
        }
        _ => Err("argument must be a constant value".into()),
    }
}

pub fn cli_main() -> i32 {
    assert!(u32::MAX.checked_add(1).is_none());
    assert!(i64::MAX.checked_add(1).is_none());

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
            "--fuel" if i + 1 < argv.len() => {
                fuel = argv[i + 1].parse().unwrap_or(DEFAULT_FUEL);
                i += 2;
            }
            "--time" => {
                show_time = true;
                i += 1;
            }
            _ => {
                files.push(argv[i].clone());
                i += 1;
            }
        }
    }
    let fn_name = match call_fn {
        Some(f) => f,
        None => {
            eprintln!(
                "usage: kc-interp-rs PROGRAM.kc... --call FN [--args TEXT | --args-file PATH] [--json-file PATH] [--fuel N] [--time]"
            );
            return 1;
        }
    };

    let run = || -> Result<(LoadedProgram, ArenaStore, EvalResult), String> {
        let mut lp = LoadedProgram::load(&files)?;
        let mut store = ArenaStore::new(&lp.core);
        let atext = if let Some(ref af) = args_file {
            let bytes = fs::read(af).map_err(|e| format!("read {}: {}", af, e))?;
            String::from_utf8(bytes).map_err(|_| "bad utf-8 in args-file".to_string())?
        } else {
            args_text.clone()
        };
        let mut arg_vals = Vec::new();
        for f in read_source(&atext)? {
            let ds = desugar(&f)?;
            let ce = lp.check_expr(&ds, &[])?;
            arg_vals.push(parse_const_val(&lp.core, &mut store, ce)?);
        }
        if let Some(ref jf) = json_file {
            let data = fs::read(jf).map_err(|e| format!("read {}: {}", jf, e))?;
            arg_vals.push(json_lines(&lp, &mut store, &data));
        }
        let gid = *lp.sym_ids.get(&fn_name).ok_or_else(|| format!("unknown fn {}", fn_name))?;
        let gdef = lp.core.globals[gid as usize]
            .filter(|g| g.arity == arg_vals.len())
            .ok_or_else(|| format!("bad entry call {}/{}", fn_name, arg_vals.len()))?;
        let t0 = Instant::now();
        let res = if fuel <= 0 {
            EvalResult::Abort(store.v_out_of_fuel, Val::Small(0))
        } else {
            let env = store.env_bind(&arg_vals, ENV_NIL);
            run_cek(&lp.core, &mut store, gdef.body, env, fuel - 1)
        };
        if show_time {
            eprintln!("{:.3}s", t0.elapsed().as_secs_f64());
        }
        Ok((lp, store, res))
    };

    match run() {
        Ok((lp, store, res)) => {
            println!("{}", show_result(&lp, &store, res));
            0
        }
        Err(_) => {
            println!("(static-error)");
            0
        }
    }
}
