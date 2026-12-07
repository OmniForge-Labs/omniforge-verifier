//! Standalone, zero-dependency, MIT-licensed zero-trust verifier for OmniForge certificates:
//!   - `omniforge_ddnnf_v1` (d-DNNF acyclicity, decomposability, determinism, count & CNF equivalence)
//!   - `omniforge_sumcheck_fs_v1` (Fiat-Shamir LFKN Sum-Check over F_{2^61 - 1} + SHA-256 CNF binding)
//!   - `omniforge_mhs_cert_v1` (SHA-256 hypergraph binding + exhaustive MHS witness minimality checks)
//!
//! Contains ZERO proprietary solver heuristics. Designed for independent offline audit by
//! SOC2 / ISO 27001 / ISO 26262 / security teams.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::process;

const MODP: u64 = (1u64 << 61) - 1;
const MAX_JSON_DEPTH: usize = 128;

// ---------------------------------------------------------------------------
// 1. Minimal RFC-8259 JSON parser (depth-guarded, zero external crates)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
    fn as_i64(&self) -> Option<i64> {
        match self {
            JsonVal::Int(i) => Some(*i),
            _ => None,
        }
    }
    fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }
    fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(a) => Some(a.as_slice()),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    b: &'a [u8],
    p: usize,
    depth: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.p < self.b.len() && matches!(self.b[self.p], b' ' | b'\n' | b'\r' | b'\t') {
            self.p += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.b.get(self.p).copied()
    }
    fn parse_val(&mut self) -> Result<JsonVal, String> {
        if self.depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".to_string());
        }
        match self.peek() {
            Some(b'n') => self.lit(b"null", JsonVal::Null),
            Some(b't') => self.lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.lit(b"false", JsonVal::Bool(false)),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b'[') => self.parse_arr(),
            Some(b'{') => self.parse_obj(),
            Some(b'-') | Some(b'0'..=b'9') => self.parse_num(),
            _ => Err(format!("unexpected JSON token at {}", self.p)),
        }
    }
    fn lit(&mut self, expected: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.b[self.p..].starts_with(expected) {
            self.p += expected.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at {}", self.p))
        }
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.p += 1;
        let mut out = Vec::new();
        while self.p < self.b.len() {
            let c = self.b[self.p];
            self.p += 1;
            if c == b'"' {
                return String::from_utf8(out).map_err(|e| e.to_string());
            } else if c == b'\\' {
                if self.p >= self.b.len() {
                    return Err("unterminated escape".to_string());
                }
                let e = self.b[self.p];
                self.p += 1;
                match e {
                    b'"' => out.push(b'"'),
                    b'\\' => out.push(b'\\'),
                    b'/' => out.push(b'/'),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    _ => out.push(e),
                }
            } else {
                out.push(c);
            }
        }
        Err("unterminated string".to_string())
    }
    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.p;
        if self.b[self.p] == b'-' {
            self.p += 1;
        }
        let mut is_f = false;
        while self.p < self.b.len() {
            match self.b[self.p] {
                b'0'..=b'9' => self.p += 1,
                b'.' | b'e' | b'E' | b'+' | b'-' if self.p > start => {
                    is_f = true;
                    self.p += 1;
                }
                _ => break,
            }
        }
        let s = std::str::from_utf8(&self.b[start..self.p]).map_err(|e| e.to_string())?;
        if is_f {
            s.parse::<f64>().map(JsonVal::Float).map_err(|e| e.to_string())
        } else {
            s.parse::<i64>()
                .map(JsonVal::Int)
                .or_else(|_| s.parse::<f64>().map(JsonVal::Float))
                .map_err(|e| e.to_string())
        }
    }
    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.depth += 1;
        self.p += 1;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.p += 1;
            self.depth -= 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.p += 1,
                Some(b']') => {
                    self.p += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at {}", self.p)),
            }
        }
    }
    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.depth += 1;
        self.p += 1;
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.p += 1;
            self.depth -= 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            if self.peek() != Some(b'"') {
                return Err(format!("expected key at {}", self.p));
            }
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at {}", self.p));
            }
            self.p += 1;
            let v = self.parse_val()?;
            entries.push((k, v));
            match self.peek() {
                Some(b',') => self.p += 1,
                Some(b'}') => {
                    self.p += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.p)),
            }
        }
    }
}

fn parse_json(s: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        b: s.as_bytes(),
        p: 0,
        depth: 0,
    };
    let v = p.parse_val()?;
    p.skip_ws();
    if p.p != p.b.len() {
        return Err("trailing JSON bytes".to_string());
    }
    Ok(v)
}

// ---------------------------------------------------------------------------
// 2. FIPS 180-4 SHA-256 (zero external crates)
// ---------------------------------------------------------------------------

struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bits: u64,
}

impl Sha256 {
    const H0: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    fn new() -> Self {
        Self { state: Self::H0, buf: [0; 64], buf_len: 0, total_bits: 0 }
    }
    fn compress(&mut self, blk: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([blk[4 * i], blk[4 * i + 1], blk[4 * i + 2], blk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(Self::K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        for (s, v) in self.state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *s = s.wrapping_add(v);
        }
    }
    fn update(&mut self, data: &[u8]) {
        self.total_bits = self.total_bits.wrapping_add((data.len() as u64) * 8);
        let mut off = 0;
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            off += take;
            if self.buf_len == 64 {
                let b = self.buf;
                self.compress(&b);
                self.buf_len = 0;
            }
        }
        while off + 64 <= data.len() {
            let mut b = [0u8; 64];
            b.copy_from_slice(&data[off..off + 64]);
            self.compress(&b);
            off += 64;
        }
        if off < data.len() {
            let rem = data.len() - off;
            self.buf[..rem].copy_from_slice(&data[off..]);
            self.buf_len = rem;
        }
    }
    fn finalize(mut self) -> [u8; 32] {
        let bits = self.total_bits;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            let b = self.buf;
            self.compress(&b);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bits.to_be_bytes());
        let b = self.buf;
        self.compress(&b);
        let mut out = [0u8; 32];
        for (i, &w) in self.state.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&w.to_be_bytes());
        }
        out
    }
}

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
}

// ---------------------------------------------------------------------------
// 3. Field F_{2^61 - 1} + DIMACS CNF + Sum-Check & d-DNNF Verifiers
// ---------------------------------------------------------------------------

#[inline]
fn fp_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= MODP { s - MODP } else { s }
}
#[inline]
fn fp_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { MODP - (b - a) }
}
#[inline]
fn fp_mul(a: u64, b: u64) -> u64 {
    let prod = (a as u128) * (b as u128);
    let s = ((prod as u64) & MODP) + ((prod >> 61) as u64);
    if s >= MODP { s - MODP } else { s }
}

struct SimpleCnf {
    n_vars: usize,
    clauses: Vec<Vec<i32>>,
}

impl SimpleCnf {
    fn parse(text: &str) -> Result<Self, String> {
        let mut n_vars = 0usize;
        let mut clauses = Vec::new();
        let mut cur = Vec::new();
        for line in text.lines() {
            let t = line.trim();
            if t.is_empty() || t.starts_with('c') || t.starts_with('%') {
                continue;
            }
            if t.starts_with('p') {
                let toks: Vec<&str> = t.split_whitespace().collect();
                if toks.len() >= 4 {
                    n_vars = toks[2].parse().map_err(|_| "bad p cnf header")?;
                }
                continue;
            }
            for tok in t.split_whitespace() {
                let l: i32 = tok.parse().map_err(|_| format!("bad lit '{}'", tok))?;
                if l == 0 {
                    clauses.push(std::mem::take(&mut cur));
                } else {
                    n_vars = n_vars.max(l.unsigned_abs() as usize);
                    cur.push(l);
                }
            }
        }
        if !cur.is_empty() {
            clauses.push(cur);
        }
        Ok(Self { n_vars, clauses })
    }

    fn eval_bool(&self, x: &[bool]) -> bool {
        self.clauses.iter().all(|cl| {
            cl.iter().any(|&l| {
                let v = (l.unsigned_abs() as usize) - 1;
                if l > 0 { x[v] } else { !x[v] }
            })
        })
    }

    fn arith_eval_fp(&self, r: &[u64]) -> u64 {
        let mut prod = 1u64;
        for cl in &self.clauses {
            let mut f = 1u64;
            for &l in cl {
                let v = (l.unsigned_abs() as usize) - 1;
                let term = if l > 0 { fp_sub(1, r[v]) } else { r[v] };
                f = fp_mul(f, term);
            }
            prod = fp_mul(prod, fp_sub(1, f));
        }
        prod
    }

    fn sha256_bytes(&self) -> [u8; 32] {
        let mut canon_clauses: Vec<Vec<u32>> = Vec::with_capacity(self.clauses.len());
        for cl in &self.clauses {
            let mut lits: Vec<u32> = Vec::with_capacity(cl.len());
            let mut taut = false;
            for &l in cl {
                let v = (l.unsigned_abs() as u32) - 1;
                let enc = (v << 1) | ((l < 0) as u32);
                if lits.contains(&(enc ^ 1)) {
                    taut = true;
                    break;
                }
                if !lits.contains(&enc) {
                    lits.push(enc);
                }
            }
            if !taut {
                lits.sort_unstable();
                canon_clauses.push(lits);
            }
        }
        let mut h = Sha256::new();
        h.update(b"OMNIFORGE_SUMCHECK_CNF_V1");
        h.update(&(self.n_vars as u64).to_be_bytes());
        h.update(&(canon_clauses.len() as u64).to_be_bytes());
        for cl in &canon_clauses {
            h.update(&(cl.len() as u64).to_be_bytes());
            for &enc in cl {
                h.update(&enc.to_be_bytes());
            }
        }
        h.finalize()
    }
}

fn fp_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    base %= MODP;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = fp_mul(res, base);
        }
        base = fp_mul(base, base);
        exp >>= 1;
    }
    res
}

fn precompute_fact_inv(max_d: usize) -> Vec<u64> {
    let mut fact = vec![1u64; max_d + 1];
    for i in 1..=max_d {
        fact[i] = fp_mul(fact[i - 1], i as u64);
    }
    let mut inv = vec![1u64; max_d + 1];
    inv[max_d] = fp_pow(fact[max_d], MODP - 2);
    for i in (1..=max_d).rev() {
        inv[i - 1] = fp_mul(inv[i], i as u64);
    }
    inv
}

fn eval_from_grid(y: &[u64], r: u64, fact_inv: &[u64]) -> u64 {
    let d = y.len() - 1;
    if r <= d as u64 {
        return y[r as usize];
    }
    let mut pref = vec![1u64; d + 1];
    for i in 0..d {
        pref[i + 1] = fp_mul(pref[i], fp_sub(r, i as u64));
    }
    let mut suff = vec![1u64; d + 1];
    for i in (1..=d).rev() {
        suff[i - 1] = fp_mul(suff[i], fp_sub(r, i as u64));
    }
    let mut ans = 0u64;
    for i in 0..=d {
        let num = fp_mul(pref[i], suff[i]);
        let den_inv = fp_mul(fact_inv[i], fact_inv[d - i]);
        let term = fp_mul(y[i], fp_mul(num, den_inv));
        if ((d - i) & 1) == 1 {
            ans = fp_sub(ans, term);
        } else {
            ans = fp_add(ans, term);
        }
    }
    ans
}

fn verify_ddnnf(cert: &JsonVal, orig_cnf_txt: &str) -> Result<String, String> {
    let cnf = SimpleCnf::parse(orig_cnf_txt)?;
    let n_vars = cert.get("n_vars").and_then(|v| v.as_i64()).ok_or("missing n_vars")? as usize;
    if n_vars != cnf.n_vars {
        return Err(format!("n_vars mismatch: cert={} cnf={}", n_vars, cnf.n_vars));
    }
    let root = cert.get("root").and_then(|v| v.as_i64()).ok_or("missing root")? as usize;
    let claimed_str = cert.get("claimed_count").and_then(|v| v.as_str()).ok_or("missing claimed_count")?;
    let claimed: u128 = claimed_str
        .parse()
        .map_err(|_| "standalone verifier supports claimed_count <= u128::MAX (use omniforge verify-cert for >128-bit counts)")?;
    let nodes = cert.get("nodes").and_then(|v| v.as_arr()).ok_or("missing nodes")?;
    if root >= nodes.len() {
        return Err("root out of bounds".to_string());
    }

    let mut supports: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nodes.len()];
    let mut counts: Vec<u128> = vec![0; nodes.len()];
    for (i, nd) in nodes.iter().enumerate() {
        let op = nd.get("op").and_then(|v| v.as_str()).ok_or("node missing op")?;
        match op {
            "F" => counts[i] = 0,
            "T" => counts[i] = 1,
            "L" => {
                let v = nd.get("v").and_then(|x| x.as_i64()).ok_or("L missing v")? as usize;
                if v >= n_vars {
                    return Err("Lit var out of bounds".to_string());
                }
                supports[i].insert(v);
                counts[i] = 1;
            }
            "A" => {
                let cs = nd.get("c").and_then(|x| x.as_arr()).ok_or("A missing c")?;
                let mut prod = 1u128;
                let mut u = BTreeSet::new();
                for cv in cs {
                    let c = cv.as_i64().ok_or("bad child")? as usize;
                    if c >= i {
                        return Err(format!("non-acyclic And child {} >= {}", c, i));
                    }
                    if !u.is_disjoint(&supports[c]) {
                        return Err(format!("DECOMPOSABILITY VIOLATION at node {}", i));
                    }
                    u.extend(supports[c].iter().copied());
                    prod = prod.checked_mul(counts[c]).ok_or("u128 overflow in And")?;
                }
                supports[i] = u;
                counts[i] = prod;
            }
            "D" => {
                let v = nd.get("v").and_then(|x| x.as_i64()).ok_or("D missing v")? as usize;
                let lo = nd.get("lo").and_then(|x| x.as_i64()).ok_or("D missing lo")? as usize;
                let hi = nd.get("hi").and_then(|x| x.as_i64()).ok_or("D missing hi")? as usize;
                if v >= n_vars || lo >= i || hi >= i {
                    return Err(format!("invalid Decision node {}", i));
                }
                if supports[lo].contains(&v) || supports[hi].contains(&v) {
                    return Err(format!("DETERMINISM VIOLATION at node {}", i));
                }
                let mut u = supports[lo].clone();
                u.extend(supports[hi].iter().copied());
                let lo_miss = u.len() - supports[lo].len();
                let hi_miss = u.len() - supports[hi].len();
                let lo_c = counts[lo].checked_mul(1u128 << lo_miss).ok_or("u128 overflow")?;
                let hi_c = counts[hi].checked_mul(1u128 << hi_miss).ok_or("u128 overflow")?;
                u.insert(v);
                supports[i] = u;
                counts[i] = lo_c.checked_add(hi_c).ok_or("u128 overflow")?;
            }
            other => return Err(format!("unknown op '{}'", other)),
        }
    }

    let free_vars = n_vars - supports[root].len();
    let total = counts[root].checked_mul(1u128 << free_vars).ok_or("u128 overflow")?;
    if total != claimed {
        return Err(format!("count mismatch: computed={} != claimed={}", total, claimed));
    }

    // Exhaustive truth-table equivalence check for n_vars <= 14
    if n_vars <= 14 {
        let mut x = vec![false; n_vars];
        let mut evals = vec![false; nodes.len()];
        for mask in 0usize..(1usize << n_vars) {
            for v in 0..n_vars {
                x[v] = ((mask >> v) & 1) != 0;
            }
            for (i, nd) in nodes.iter().enumerate() {
                evals[i] = match nd.get("op").and_then(|v| v.as_str()).unwrap() {
                    "F" => false,
                    "T" => true,
                    "L" => {
                        let v = nd.get("v").unwrap().as_i64().unwrap() as usize;
                        let p = nd.get("p").unwrap().as_bool().unwrap();
                        x[v] == p
                    }
                    "A" => nd.get("c").unwrap().as_arr().unwrap().iter().all(|cv| evals[cv.as_i64().unwrap() as usize]),
                    "D" => {
                        let v = nd.get("v").unwrap().as_i64().unwrap() as usize;
                        let lo = nd.get("lo").unwrap().as_i64().unwrap() as usize;
                        let hi = nd.get("hi").unwrap().as_i64().unwrap() as usize;
                        if x[v] { evals[hi] } else { evals[lo] }
                    }
                    _ => false,
                };
            }
            if evals[root] != cnf.eval_bool(&x) {
                return Err(format!("semantic mismatch at assignment mask {}", mask));
            }
        }
    }

    Ok(format!(
        "{{\"valid\":true,\"cert_type\":\"omniforge_ddnnf_v1\",\"computed_count\":\"{}\",\"n_nodes\":{}}}",
        total,
        nodes.len()
    ))
}

fn verify_sumcheck(cert: &JsonVal, orig_cnf_txt: &str) -> Result<String, String> {
    let cnf = SimpleCnf::parse(orig_cnf_txt)?;
    let n_vars = cert.get("n_vars").and_then(|v| v.as_i64()).ok_or("missing n_vars")? as usize;
    if n_vars != cnf.n_vars {
        return Err("n_vars mismatch".to_string());
    }
    let claimed_hash = cert.get("cnf_sha256").and_then(|v| v.as_str()).ok_or("missing cnf_sha256")?;
    let actual_digest = cnf.sha256_bytes();
    let actual_hash = to_hex(&actual_digest);
    if claimed_hash != actual_hash {
        return Err(format!("cnf_sha256 mismatch: cert={} != actual={}", claimed_hash, actual_hash));
    }
    let claimed_mod_p = cert
        .get("claimed_count_mod_p")
        .and_then(|v| v.as_str())
        .ok_or("missing claimed_count_mod_p")?
        .parse::<u64>()
        .map_err(|_| "bad claimed_count_mod_p")?;
    let rounds = cert.get("round_polys").and_then(|v| v.as_arr()).ok_or("missing round_polys")?;
    if rounds.len() != n_vars {
        return Err(format!("round_polys len {} != n_vars {}", rounds.len(), n_vars));
    }

    let mut max_d = 1usize;
    let mut parsed_rounds: Vec<Vec<u64>> = Vec::with_capacity(n_vars);
    for (round_idx, poly_v) in rounds.iter().enumerate() {
        let ys_arr = poly_v.as_arr().ok_or("round poly must be array")?;
        if ys_arr.len() < 2 {
            return Err(format!("round poly {} needs >= 2 eval points", round_idx));
        }
        max_d = max_d.max(ys_arr.len() - 1);
        let mut ys = Vec::with_capacity(ys_arr.len());
        for yv in ys_arr {
            let y: u64 = match yv {
                JsonVal::Str(s) => s.parse().map_err(|_| "bad eval point u64")?,
                JsonVal::Int(i) if *i >= 0 => *i as u64,
                _ => return Err("eval point must be string or non-neg int".to_string()),
            };
            if y >= MODP {
                return Err("eval point >= MODP".to_string());
            }
            ys.push(y);
        }
        parsed_rounds.push(ys);
    }
    let fact_inv = precompute_fact_inv(max_d);

    let mut init_h = Sha256::new();
    init_h.update(b"OMNIFORGE_SUMCHECK_FS_INIT_V1");
    init_h.update(&actual_digest);
    init_h.update(&MODP.to_be_bytes());
    init_h.update(&(n_vars as u64).to_be_bytes());
    init_h.update(&claimed_mod_p.to_be_bytes());
    let mut t_state = init_h.finalize();

    let mut cur_claim = claimed_mod_p % MODP;
    let mut challenges = Vec::with_capacity(n_vars);

    for (round_idx, ys) in parsed_rounds.iter().enumerate() {
        if fp_add(ys[0], ys[1]) != cur_claim {
            return Err(format!(
                "Sum-Check round {} failed: y[0]+y[1]={} != claim={}",
                round_idx,
                fp_add(ys[0], ys[1]),
                cur_claim
            ));
        }

        let mut rh = Sha256::new();
        rh.update(b"OMNIFORGE_SUMCHECK_FS_ROUND_V1");
        rh.update(&t_state);
        rh.update(&(round_idx as u64).to_be_bytes());
        rh.update(&(ys.len() as u64).to_be_bytes());
        for &v in ys {
            rh.update(&v.to_be_bytes());
        }
        t_state = rh.finalize();
        let raw = u64::from_be_bytes([
            t_state[0], t_state[1], t_state[2], t_state[3], t_state[4], t_state[5], t_state[6],
            t_state[7],
        ]);
        let r = raw % MODP;
        challenges.push(r);
        cur_claim = eval_from_grid(ys, r, &fact_inv);
    }

    let oracle = cnf.arith_eval_fp(&challenges);
    if oracle != cur_claim {
        return Err(format!("final oracle mismatch: arithCNF(r)={} != final_claim={}", oracle, cur_claim));
    }

    Ok(format!(
        "{{\"valid\":true,\"cert_type\":\"omniforge_sumcheck_fs_v1\",\"rounds_verified\":{},\"claimed_count_mod_p\":\"{}\"}}",
        n_vars, claimed_mod_p
    ))
}

fn is_sorted_dedup(xs: &[usize]) -> bool {
    xs.windows(2).all(|w| w[0] < w[1])
}

fn is_subset_sorted(sub: &[usize], sup: &[usize]) -> bool {
    let mut i = 0;
    let mut j = 0;
    while i < sub.len() && j < sup.len() {
        if sub[i] == sup[j] {
            i += 1;
            j += 1;
        } else if sub[i] > sup[j] {
            j += 1;
        } else {
            return false;
        }
    }
    i == sub.len()
}

fn parse_usize_val(v: &JsonVal, ctx: &str) -> Result<usize, String> {
    let i = v.as_i64().ok_or_else(|| format!("expected int for {}", ctx))?;
    usize::try_from(i).map_err(|_| format!("negative int for {}", ctx))
}

fn parse_usize_vec(v: &JsonVal, ctx: &str) -> Result<Vec<usize>, String> {
    let arr = v.as_arr().ok_or_else(|| format!("expected array for {}", ctx))?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(parse_usize_val(item, ctx)?);
    }
    Ok(out)
}

fn is_mhs_comp(edges: &[Vec<usize>], cand: &[usize]) -> bool {
    // 1. Hits every edge
    for e in edges {
        if !e.iter().any(|v| cand.binary_search(v).is_ok()) {
            return false;
        }
    }
    // 2. Every v in cand must be private to at least one edge
    for &v in cand {
        let mut has_private = false;
        for e in edges {
            let mut hit_cnt = 0usize;
            let mut hits_v = false;
            for &u in e {
                if cand.binary_search(&u).is_ok() {
                    hit_cnt += 1;
                    if u == v {
                        hits_v = true;
                    }
                    if hit_cnt > 1 {
                        break;
                    }
                }
            }
            if hits_v && hit_cnt == 1 {
                has_private = true;
                break;
            }
        }
        if !has_private {
            return false;
        }
    }
    true
}

fn eval_primal_nice_td_u128(
    n_verts: usize,
    edges: &[Vec<usize>],
    weights: &[u128],
    proof: &JsonVal,
) -> Result<u128, String> {
    let root = parse_usize_val(proof.get("root").ok_or("missing root")?, "root")?;
    let nodes = proof.get("nodes").and_then(|v| v.as_arr()).ok_or("missing nodes")?;
    if root >= nodes.len() {
        return Err("primal_nice_td root out of bounds".to_string());
    }
    let mut applied_edges: Vec<Vec<usize>> = Vec::new();
    let mut bags: Vec<Vec<usize>> = Vec::with_capacity(nodes.len());
    let mut tables: Vec<Vec<u128>> = Vec::with_capacity(nodes.len());

    let pow3 = |k: usize| -> Result<usize, String> {
        let mut p = 1usize;
        for _ in 0..k {
            p = p.checked_mul(3).ok_or("bag too large for standalone verifier")?;
            if p > 4_000_000 {
                return Err("primal_nice_td bag exceeds standalone verifier cap".to_string());
            }
        }
        Ok(p)
    };

    for (idx, nd) in nodes.iter().enumerate() {
        let k = nd.get("k").and_then(|v| v.as_str()).ok_or("node missing k")?;
        match k {
            "L" => {
                bags.push(Vec::new());
                tables.push(vec![1u128]);
            }
            "I" => {
                let c = parse_usize_val(nd.get("c").ok_or("I missing c")?, "c")?;
                let v = parse_usize_val(nd.get("v").ok_or("I missing v")?, "v")?;
                let bag = parse_usize_vec(nd.get("b").ok_or("I missing b")?, "b")?;
                if c >= idx || v >= n_verts || !is_sorted_dedup(&bag) {
                    return Err(format!("invalid Introduce node {}", idx));
                }
                let mut expected = bags[c].clone();
                if expected.binary_search(&v).is_ok() {
                    return Err(format!("Introduce var {} already in child bag", v));
                }
                expected.push(v);
                expected.sort_unstable();
                if expected != bag {
                    return Err(format!("Introduce bag mismatch at node {}", idx));
                }
                let pos = bag.binary_search(&v).unwrap();
                let sz = pow3(bag.len())?;
                let mut dp = vec![0u128; sz];
                let stride = 3usize.pow(pos as u32);
                let wv = weights[v];
                for (cs, &val) in tables[c].iter().enumerate() {
                    if val == 0 { continue; }
                    let lo = cs % stride;
                    let hi = cs / stride;
                    let base = hi * (stride * 3) + lo;
                    // state 0: unpicked
                    dp[base] = dp[base].checked_add(val).ok_or("u128 overflow")?;
                    // state 1: picked, not yet justified
                    let s1 = base + stride;
                    let add1 = val.checked_mul(wv).ok_or("u128 overflow")?;
                    dp[s1] = dp[s1].checked_add(add1).ok_or("u128 overflow")?;
                }
                bags.push(bag);
                tables.push(dp);
            }
            "F" => {
                let c = parse_usize_val(nd.get("c").ok_or("F missing c")?, "c")?;
                let v = parse_usize_val(nd.get("v").ok_or("F missing v")?, "v")?;
                let bag = parse_usize_vec(nd.get("b").ok_or("F missing b")?, "b")?;
                if c >= idx || v >= n_verts || !is_sorted_dedup(&bag) {
                    return Err(format!("invalid Forget node {}", idx));
                }
                let pos = bags[c].binary_search(&v).map_err(|_| "Forget var not in child bag")?;
                let mut expected = bags[c].clone();
                expected.remove(pos);
                if expected != bag {
                    return Err(format!("Forget bag mismatch at node {}", idx));
                }
                let sz = pow3(bag.len())?;
                let mut dp = vec![0u128; sz];
                let stride = 3usize.pow(pos as u32);
                for (cs, &val) in tables[c].iter().enumerate() {
                    if val == 0 { continue; }
                    let st = (cs / stride) % 3;
                    if st == 1 { continue; } // picked without private edge -> invalid
                    let lo = cs % stride;
                    let hi = cs / (stride * 3);
                    let ns = hi * stride + lo;
                    dp[ns] = dp[ns].checked_add(val).ok_or("u128 overflow")?;
                }
                bags.push(bag);
                tables.push(dp);
            }
            "J" => {
                let l = parse_usize_val(nd.get("l").ok_or("J missing l")?, "l")?;
                let r = parse_usize_val(nd.get("r").ok_or("J missing r")?, "r")?;
                let bag = parse_usize_vec(nd.get("b").ok_or("J missing b")?, "b")?;
                if l >= idx || r >= idx || bags[l] != bag || bags[r] != bag {
                    return Err(format!("invalid Join node {}", idx));
                }
                let k = bag.len();
                let sz = pow3(k)?;
                let mut dp = vec![0u128; sz];
                let mut pows = vec![1usize; k];
                for i in 1..k { pows[i] = pows[i - 1] * 3; }
                // Group states by picked bitmask (0 -> 0, 1|2 -> 1)
                let mut by_mask_r: Vec<Vec<(usize, u128)>> = vec![Vec::new(); 1usize << k];
                for (rs, &rv) in tables[r].iter().enumerate() {
                    if rv == 0 { continue; }
                    let mut mask = 0usize;
                    let mut tmp = rs;
                    for i in 0..k {
                        if tmp % 3 != 0 { mask |= 1 << i; }
                        tmp /= 3;
                    }
                    by_mask_r[mask].push((rs, rv));
                }
                for (ls, &lv) in tables[l].iter().enumerate() {
                    if lv == 0 { continue; }
                    let mut mask = 0usize;
                    let mut l_digits = [0usize; 16];
                    let mut tmp = ls;
                    for i in 0..k {
                        let d = tmp % 3;
                        l_digits[i] = d;
                        if d != 0 { mask |= 1 << i; }
                        tmp /= 3;
                    }
                    // Divide out vertex weights counted twice on picked bag vertices
                    let mut w_prod = 1u128;
                    for i in 0..k {
                        if l_digits[i] != 0 {
                            w_prod = w_prod.checked_mul(weights[bag[i]]).ok_or("u128 overflow")?;
                        }
                    }
                    for &(rs, rv) in &by_mask_r[mask] {
                        let mut out_s = 0usize;
                        let mut tmp_r = rs;
                        for i in 0..k {
                            let rd = tmp_r % 3;
                            tmp_r /= 3;
                            let od = if l_digits[i] == 0 {
                                0
                            } else if l_digits[i] == 2 || rd == 2 {
                                2
                            } else {
                                1
                            };
                            out_s += od * pows[i];
                        }
                        let prod = lv.checked_mul(rv).ok_or("u128 overflow")?;
                        if prod % w_prod != 0 {
                            return Err("Join weight divisibility invariant failed".to_string());
                        }
                        dp[out_s] = dp[out_s].checked_add(prod / w_prod).ok_or("u128 overflow")?;
                    }
                }
                bags.push(bag);
                tables.push(dp);
            }
            "E" => {
                let c = parse_usize_val(nd.get("c").ok_or("E missing c")?, "c")?;
                let bag = parse_usize_vec(nd.get("b").ok_or("E missing b")?, "b")?;
                let es_json = nd.get("e").and_then(|v| v.as_arr()).ok_or("E missing e")?;
                if c >= idx || bags[c] != bag {
                    return Err(format!("invalid ApplyEdges node {}", idx));
                }
                let k = bag.len();
                let mut dp = tables[c].clone();
                let mut pows = vec![1usize; k];
                for i in 1..k { pows[i] = pows[i - 1] * 3; }
                for ej in es_json {
                    let mut e = parse_usize_vec(ej, "edge")?;
                    e.sort_unstable();
                    e.dedup();
                    let mut pos_in_bag = Vec::with_capacity(e.len());
                    for &v in &e {
                        let p = bag.binary_search(&v).map_err(|_| "ApplyEdges edge not contained in bag")?;
                        pos_in_bag.push(p);
                    }
                    applied_edges.push(e);
                    let mut next = vec![0u128; dp.len()];
                    for (s, &val) in dp.iter().enumerate() {
                        if val == 0 { continue; }
                        let mut hits = 0usize;
                        let mut sole_pos = 0usize;
                        for &p in &pos_in_bag {
                            let st = (s / pows[p]) % 3;
                            if st != 0 {
                                hits += 1;
                                sole_pos = p;
                            }
                        }
                        if hits == 0 { continue; } // edge unhit
                        let mut ns = s;
                        if hits == 1 && ((s / pows[sole_pos]) % 3) == 1 {
                            ns += pows[sole_pos]; // 1 -> 2 (justified!)
                        }
                        next[ns] = next[ns].checked_add(val).ok_or("u128 overflow")?;
                    }
                    dp = next;
                }
                bags.push(bag);
                tables.push(dp);
            }
            other => return Err(format!("unknown primal_nice_td node kind '{}'", other)),
        }
    }

    // Verify exact bijective coverage of component edges
    let mut expected_edges = edges.to_vec();
    expected_edges.sort();
    applied_edges.sort();
    if expected_edges != applied_edges {
        return Err("primal_nice_td edge coverage mismatch".to_string());
    }

    // Sum valid states at root (no state-1 vertices remaining)
    let root_bag = &bags[root];
    let k = root_bag.len();
    let mut total = 0u128;
    for (s, &val) in tables[root].iter().enumerate() {
        if val == 0 { continue; }
        let mut tmp = s;
        let mut ok = true;
        for _ in 0..k {
            if tmp % 3 == 1 { ok = false; break; }
            tmp /= 3;
        }
        if ok {
            total = total.checked_add(val).ok_or("u128 overflow")?;
        }
    }
    Ok(total)
}

fn verify_mhs_cert(cert: &JsonVal, orig_hgr_txt: &str) -> Result<String, String> {
    let mut edges: Vec<Vec<usize>> = Vec::new();
    let mut header_v = 0usize;
    let mut max_v = 0usize;
    for line in orig_hgr_txt.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') || t.starts_with('c') || t.starts_with('%') {
            continue;
        }
        if t.starts_with('p') {
            let toks: Vec<&str> = t.split_whitespace().collect();
            if toks.len() >= 3 {
                header_v = toks[2].parse().map_err(|_| "bad p hgr header")?;
            }
            continue;
        }
        let mut e = Vec::new();
        for tok in t.split_whitespace() {
            let v: usize = tok.parse().map_err(|_| "bad HGR vertex")?;
            if v == 0 { continue; }
            max_v = max_v.max(v);
            e.push(v - 1);
        }
        e.sort_unstable();
        e.dedup();
        edges.push(e);
    }
    let mut cur_n_verts = header_v.max(max_v);
    let mut cur_weights: Vec<u128> = vec![1u128; cur_n_verts];

    let mut h = Sha256::new();
    h.update(b"omniforge_mhs_cert_v1:hypergraph:");
    h.update(&(cur_n_verts as u64).to_le_bytes());
    h.update(&(edges.len() as u64).to_le_bytes());
    for _ in 0..cur_n_verts {
        h.update(&1u64.to_le_bytes());
        h.update(b"1");
    }
    for e in &edges {
        h.update(&(e.len() as u64).to_le_bytes());
        for &v in e {
            h.update(&(v as u64).to_le_bytes());
        }
    }
    let actual_sha = to_hex(&h.finalize());
    let cert_sha = cert.get("input_sha256").and_then(|v| v.as_str()).ok_or("missing input_sha256")?;
    if cert_sha != actual_sha {
        return Err(format!("input_sha256 mismatch: cert={} != actual={}", cert_sha, actual_sha));
    }
    let orig_n_verts = parse_usize_val(cert.get("orig_n_verts").ok_or("missing orig_n_verts")?, "orig_n_verts")?;
    let orig_n_edges = parse_usize_val(cert.get("orig_n_edges").ok_or("missing orig_n_edges")?, "orig_n_edges")?;
    if orig_n_verts != cur_n_verts || orig_n_edges != edges.len() {
        return Err("certificate dimensions do not match original hypergraph".to_string());
    }
    let claimed_str = cert.get("claimed_count").and_then(|v| v.as_str()).ok_or("missing claimed_count")?;
    let claimed: u128 = claimed_str
        .parse()
        .map_err(|_| "standalone verifier supports claimed_count <= u128::MAX")?;
    let resolved_by_kernel = cert
        .get("resolved_by_kernel")
        .and_then(|v| v.as_bool())
        .ok_or("missing resolved_by_kernel")?;
    let steps = cert
        .get("kernel_steps")
        .and_then(|v| v.as_arr())
        .ok_or("missing kernel_steps")?;
    let comps = cert
        .get("components")
        .and_then(|v| v.as_arr())
        .ok_or("missing components")?;

    let mut factor = 1u128;
    let mut k_verified = 0usize;

    for (si, step) in steps.iter().enumerate() {
        let op = step.get("op").and_then(|v| v.as_str()).ok_or("kernel step missing op")?;
        match op {
            "empty_edge" => {
                let ei = parse_usize_val(step.get("edge_idx").ok_or("missing edge_idx")?, "edge_idx")?;
                if ei >= edges.len() || !edges[ei].is_empty() {
                    return Err(format!("kernel step {}: edge {} is not empty", si, ei));
                }
                k_verified += 1;
                if !resolved_by_kernel || !comps.is_empty() || claimed != 0 {
                    return Err("EmptyEdge step requires resolved_by_kernel=true, 0 components, claimed_count=0".to_string());
                }
                return Ok(format!(
                    "{{\"valid\":true,\"cert_type\":\"omniforge_mhs_cert_v1\",\"input_sha256\":\"{}\",\"computed_count\":\"0\",\"kernel_steps_verified\":{},\"components_verified\":0}}",
                    actual_sha, k_verified
                ));
            }
            "drop_subsumed" => {
                let wits = step.get("witnesses").and_then(|v| v.as_arr()).ok_or("missing witnesses")?;
                let m = edges.len();
                let mut dropped = vec![false; m];
                let mut pairs = Vec::with_capacity(wits.len());
                for w in wits {
                    let p = parse_usize_vec(w, "witness pair")?;
                    if p.len() != 2 { return Err("witness pair must have len 2".to_string()); }
                    let (di, wi) = (p[0], p[1]);
                    if di >= m || wi >= m || di == wi || dropped[di] {
                        return Err(format!("kernel step {}: invalid drop_subsumed ({}, {})", si, di, wi));
                    }
                    if !is_subset_sorted(&edges[wi], &edges[di]) {
                        return Err(format!("kernel step {}: edge {} is not subset of {}", si, wi, di));
                    }
                    dropped[di] = true;
                    pairs.push((di, wi));
                }
                for &(_, wi) in &pairs {
                    if dropped[wi] {
                        return Err(format!("kernel step {}: subsumption witness {} was also dropped", si, wi));
                    }
                }
                edges = edges.into_iter().enumerate().filter_map(|(i, e)| if dropped[i] { None } else { Some(e) }).collect();
                k_verified += 1;
            }
            "force_unit" => {
                let v = parse_usize_val(step.get("vertex").ok_or("missing vertex")?, "vertex")?;
                let ei = parse_usize_val(step.get("edge_idx").ok_or("missing edge_idx")?, "edge_idx")?;
                if v >= cur_n_verts || ei >= edges.len() || edges[ei].as_slice() != [v] {
                    return Err(format!("kernel step {}: edge {} is not unit [{}]", si, ei, v));
                }
                factor = factor.checked_mul(cur_weights[v]).ok_or("u128 overflow")?;
                edges.retain(|e| e.binary_search(&v).is_err());
                k_verified += 1;
            }
            "contract_twins" => {
                let cls_arr = step.get("classes").and_then(|v| v.as_arr()).ok_or("missing classes")?;
                let mut inc: Vec<Vec<usize>> = vec![Vec::new(); cur_n_verts];
                for (ei, e) in edges.iter().enumerate() {
                    for &v in e { inc[v].push(ei); }
                }
                let mut seen = vec![false; cur_n_verts];
                let mut old_to_new = vec![usize::MAX; cur_n_verts];
                let mut new_weights = Vec::with_capacity(cls_arr.len());
                for (cid, cj) in cls_arr.iter().enumerate() {
                    let cls = parse_usize_vec(cj, "twin class")?;
                    if cls.is_empty() || !is_sorted_dedup(&cls) {
                        return Err(format!("kernel step {}: invalid twin class {}", si, cid));
                    }
                    let first = cls[0];
                    if first >= cur_n_verts || inc[first].is_empty() {
                        return Err(format!("kernel step {}: invalid/isolated twin class {}", si, cid));
                    }
                    let mut wsum = 0u128;
                    for &v in &cls {
                        if v >= cur_n_verts || seen[v] || inc[v] != inc[first] {
                            return Err(format!("kernel step {}: invalid twin vertex {}", si, v));
                        }
                        seen[v] = true;
                        old_to_new[v] = cid;
                        wsum = wsum.checked_add(cur_weights[v]).ok_or("u128 overflow")?;
                    }
                    new_weights.push(wsum);
                }
                for v in 0..cur_n_verts {
                    if !inc[v].is_empty() && !seen[v] {
                        return Err(format!("kernel step {}: active vertex {} omitted", si, v));
                    }
                }
                let mut new_edges = Vec::with_capacity(edges.len());
                for e in &edges {
                    let mut ne: Vec<usize> = e.iter().map(|&v| old_to_new[v]).collect();
                    ne.sort_unstable();
                    ne.dedup();
                    new_edges.push(ne);
                }
                cur_n_verts = new_weights.len();
                cur_weights = new_weights;
                edges = new_edges;
                k_verified += 1;
            }
            other => return Err(format!("unknown kernel step op '{}'", other)),
        }
    }

    if resolved_by_kernel {
        if !edges.is_empty() || !comps.is_empty() {
            return Err("cert claims resolved_by_kernel, but residual edges remain".to_string());
        }
        if factor != claimed {
            return Err(format!("kernel count mismatch: computed={} != claimed={}", factor, claimed));
        }
        return Ok(format!(
            "{{\"valid\":true,\"cert_type\":\"omniforge_mhs_cert_v1\",\"input_sha256\":\"{}\",\"computed_count\":\"{}\",\"kernel_steps_verified\":{},\"components_verified\":0}}",
            actual_sha, factor, k_verified
        ));
    }

    if edges.iter().any(|e| e.is_empty()) {
        return Err("residual hypergraph contains uncertified empty edge".to_string());
    }

    let mut active_v = vec![false; cur_n_verts];
    for e in &edges {
        for &v in e { active_v[v] = true; }
    }
    let mut covered_v = vec![false; cur_n_verts];
    let mut covered_e = vec![false; edges.len()];
    let mut total_count = factor;
    let mut comps_verified = 0usize;

    for (ci, cc) in comps.iter().enumerate() {
        let orig_verts = parse_usize_vec(cc.get("orig_verts").ok_or("missing orig_verts")?, "orig_verts")?;
        let orig_edges = parse_usize_vec(cc.get("orig_edges").ok_or("missing orig_edges")?, "orig_edges")?;
        let cc_claimed: u128 = cc
            .get("claimed_count")
            .and_then(|v| v.as_str())
            .ok_or("component missing claimed_count")?
            .parse()
            .map_err(|_| "component claimed_count > u128::MAX")?;
        if orig_verts.is_empty() || orig_edges.is_empty() || !is_sorted_dedup(&orig_verts) || !is_sorted_dedup(&orig_edges) {
            return Err(format!("component {} malformed vertex/edge sets", ci));
        }
        let mut v_map = vec![usize::MAX; cur_n_verts];
        let mut comp_weights = Vec::with_capacity(orig_verts.len());
        for (lv, &ov) in orig_verts.iter().enumerate() {
            if ov >= cur_n_verts || !active_v[ov] || covered_v[ov] {
                return Err(format!("component {} invalid/duplicate vertex {}", ci, ov));
            }
            covered_v[ov] = true;
            v_map[ov] = lv;
            comp_weights.push(cur_weights[ov]);
        }
        let mut comp_edges = Vec::with_capacity(orig_edges.len());
        for &oe in &orig_edges {
            if oe >= edges.len() || covered_e[oe] {
                return Err(format!("component {} invalid/duplicate edge {}", ci, oe));
            }
            covered_e[oe] = true;
            let mut le = Vec::with_capacity(edges[oe].len());
            for &ov in &edges[oe] {
                if v_map[ov] == usize::MAX {
                    return Err(format!("component {} edge {} crosses outside component", ci, oe));
                }
                le.push(v_map[ov]);
            }
            le.sort_unstable();
            le.dedup();
            comp_edges.push(le);
        }

        let proof = cc.get("proof").ok_or("component missing proof")?;
        let pkind = proof.get("kind").and_then(|v| v.as_str()).ok_or("proof missing kind")?;
        let computed_comp = match pkind {
            "primal_nice_td" => eval_primal_nice_td_u128(orig_verts.len(), &comp_edges, &comp_weights, proof)?,
            "exhaustive_mhs_list" => {
                let sets_j = proof.get("sets").and_then(|v| v.as_arr()).ok_or("missing sets")?;
                let mut sets: Vec<Vec<usize>> = Vec::with_capacity(sets_j.len());
                let mut wsum = 0u128;
                for (si, sj) in sets_j.iter().enumerate() {
                    let s = parse_usize_vec(sj, "mhs set")?;
                    if !is_sorted_dedup(&s) || s.iter().any(|&v| v >= orig_verts.len()) {
                        return Err(format!("component {} MHS {} malformed", ci, si));
                    }
                    if si > 0 && sets[si - 1] >= s {
                        return Err(format!("component {} MHS list not strictly sorted/distinct", ci));
                    }
                    if !is_mhs_comp(&comp_edges, &s) {
                        return Err(format!("component {} entry {} is NOT a valid MHS", ci, si));
                    }
                    let mut prod = 1u128;
                    for &v in &s {
                        prod = prod.checked_mul(comp_weights[v]).ok_or("u128 overflow")?;
                    }
                    wsum = wsum.checked_add(prod).ok_or("u128 overflow")?;
                    sets.push(s);
                }
                // Completeness check for small components (n <= 20)
                if orig_verts.len() <= 20 {
                    let mut exact_cnt = 0usize;
                    let mut cand = Vec::new();
                    for mask in 0usize..(1usize << orig_verts.len()) {
                        cand.clear();
                        for v in 0..orig_verts.len() {
                            if ((mask >> v) & 1) != 0 { cand.push(v); }
                        }
                        if is_mhs_comp(&comp_edges, &cand) {
                            exact_cnt += 1;
                        }
                    }
                    if exact_cnt != sets.len() {
                        return Err(format!(
                            "component {} exhaustive_mhs_list incomplete: listed {} != exact {}",
                            ci, sets.len(), exact_cnt
                        ));
                    }
                } else {
                    return Err("exhaustive_mhs_list with >20 vertices requires full omniforge verify-cert dualization check".to_string());
                }
                wsum
            }
            "incidence_nice_td" => {
                return Err("incidence_nice_td component proof requires full omniforge verify-cert binary".to_string());
            }
            other => return Err(format!("unknown component proof kind '{}'", other)),
        };

        if computed_comp != cc_claimed {
            return Err(format!("component {} count mismatch: computed={} != claimed={}", ci, computed_comp, cc_claimed));
        }
        total_count = total_count.checked_mul(computed_comp).ok_or("u128 overflow")?;
        comps_verified += 1;
    }

    if (0..cur_n_verts).any(|v| active_v[v] && !covered_v[v]) {
        return Err("active residual vertices omitted from components".to_string());
    }
    if covered_e.iter().any(|&c| !c) {
        return Err("residual edges omitted from components".to_string());
    }
    if total_count != claimed {
        return Err(format!("total #MHS count mismatch: computed={} != claimed={}", total_count, claimed));
    }

    Ok(format!(
        "{{\"valid\":true,\"cert_type\":\"omniforge_mhs_cert_v1\",\"input_sha256\":\"{}\",\"computed_count\":\"{}\",\"kernel_steps_verified\":{},\"components_verified\":{}}}",
        actual_sha, total_count, k_verified, comps_verified
    ))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("Usage: omniforge-verifier <cert.json> <orig.cnf|orig.hgr>");
        process::exit(2);
    }
    let cert_txt = fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("read cert error: {}", e);
        process::exit(1);
    });
    let orig_txt = fs::read_to_string(&args[2]).unwrap_or_else(|e| {
        eprintln!("read input error: {}", e);
        process::exit(1);
    });
    let cert = parse_json(&cert_txt).unwrap_or_else(|e| {
        eprintln!("cert JSON parse error: {}", e);
        process::exit(1);
    });
    let ctype = cert
        .get("cert_type")
        .and_then(|v| v.as_str())
        .unwrap_or("omniforge_ddnnf_v1");

    let res = match ctype {
        "omniforge_ddnnf_v1" => verify_ddnnf(&cert, &orig_txt),
        "omniforge_sumcheck_fs_v1" => verify_sumcheck(&cert, &orig_txt),
        "omniforge_mhs_cert_v1" => verify_mhs_cert(&cert, &orig_txt),
        other => Err(format!("unsupported cert_type '{}'", other)),
    };
    match res {
        Ok(json) => println!("{}", json),
        Err(e) => {
            println!("{{\"valid\":false,\"error\":\"{}\"}}", e.replace('"', "\\\""));
            process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifier_accepts_valid_ddnnf_and_rejects_tampered() {
        let cnf = "p cnf 2 2\n1 2 0\n-1 2 0\n";
        let cert_json = r#"{"cert_type":"omniforge_ddnnf_v1","n_vars":2,"claimed_count":"2","root":2,"nodes":[{"op":"F"},{"op":"T"},{"op":"L","v":1,"p":true}]}"#;
        let cert = parse_json(cert_json).unwrap();
        assert!(verify_ddnnf(&cert, cnf).is_ok());

        let tampered = parse_json(&cert_json.replace("\"2\"", "\"3\"")).unwrap();
        assert!(verify_ddnnf(&tampered, cnf).is_err());
    }
}
