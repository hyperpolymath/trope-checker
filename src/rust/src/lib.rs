// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// Rust fast-core tropechecker LIBRARY: the grade algebra, decoder, and verdict
// procedure. A SECOND
// implementation, validated against the Idris2 reference via the conformance corpus.
// Dependency-free (std only). Mirrors the calculus grade algebra (spec/calculus.adoc)
// and the prevent profile (HC-3/HC-4). Exit codes: 0 sufficient, 1 insufficient,
// 2 validation-fault, 3 io, 64 usage.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};

// ──────────────────────────── Creusot (verification only) ────────────────────────────
// Everything Creusot needs is behind `cfg(creusot)`. That cfg is set only by
// creusot-rustc (via the verification crate `verification/creusot`, which uses this
// file as its library root and adds the `creusot-std` dependency). An ordinary
// `cargo build` of tropecheck-rs sees none of it: the crate stays std-only and
// offline, and every attribute below expands to nothing. No runtime behaviour
// changes. The logical model and the laws live in `creusot_spec.rs`.
#[cfg(creusot)]
use creusot_std::prelude::*;
// creusot-std's prelude shadows four std-prelude names (Clone, PartialEq, Default,
// vec!). A glob import cannot disambiguate them, so the ones this file uses are
// imported explicitly (creusot-std prelude docs; first CI run, E0659 on `vec`).
#[cfg(creusot)]
use creusot_std::std::clone::Clone;
#[cfg(creusot)]
use creusot_std::std::cmp::PartialEq;
#[cfg(creusot)]
use creusot_std::std::vec::vec;
#[cfg(creusot)]
pub mod creusot_spec;
#[cfg(creusot)]
use creusot_spec::*;

// ──────────────────────────── Verus (verification only) ────────────────────────────
// Same arrangement for Verus. `cfg(verus_keep_ghost)` is set only by Verus itself
// (verification/verus/run.sh runs `verus` on this file; there is no extra crate
// and no Cargo dependency: `vstd` ships inside the Verus toolchain). Under plain
// rustc every `cfg_attr(verus_keep_ghost, ..)` below expands to nothing. The
// Verus model and laws live in `verus_model.rs`.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
pub mod verus_model;
#[cfg(verus_keep_ghost)]
use verus_model::*;

// ──────────────────────────── JSON (minimal, std-only) ────────────────────────────
#[derive(Clone, Debug)]
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub enum Json {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub struct P<'a> {
    s: &'a [u8],
    i: usize,
}
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
impl<'a> P<'a> {
    #[must_use]
    pub fn new(s: &'a str) -> Self {
        P {
            s: s.as_bytes(),
            i: 0,
        }
    }
    pub fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\n' | b'\t' | b'\r') {
            self.i += 1;
        }
    }
    /// Parse the next JSON value.
    ///
    /// # Errors
    /// Returns an error for a missing or malformed value.
    pub fn value(&mut self) -> Result<Json, String> {
        self.ws();
        if self.i >= self.s.len() {
            return Err("unexpected end of input".into());
        }
        match self.s[self.i] {
            b'"' => self.string().map(Json::Str),
            b'{' => self.object(),
            b'[' => self.array(),
            b't' => {
                self.lit("true")?;
                Ok(Json::Bool(true))
            }
            b'f' => {
                self.lit("false")?;
                Ok(Json::Bool(false))
            }
            b'n' => {
                self.lit("null")?;
                Ok(Json::Null)
            }
            c if c == b'-' || c.is_ascii_digit() => self.number(),
            c => Err(format!("unexpected character '{}'", c as char)),
        }
    }
    /// Consume the expected literal.
    ///
    /// # Errors
    /// Returns an error if the remaining input does not begin with `w`.
    pub fn lit(&mut self, w: &str) -> Result<(), String> {
        if self.s[self.i..].starts_with(w.as_bytes()) {
            self.i += w.len();
            Ok(())
        } else {
            Err(format!("expected '{w}'"))
        }
    }
    /// Parse a string after its opening quote.
    ///
    /// # Errors
    /// Returns an error if the string is unterminated.
    pub fn string(&mut self) -> Result<String, String> {
        self.i += 1; // opening quote
        let mut out = String::new();
        while self.i < self.s.len() {
            let c = self.s[self.i];
            self.i += 1;
            match c {
                b'"' => return Ok(out),
                b'\\' => {
                    if self.i >= self.s.len() {
                        break;
                    }
                    let e = self.s[self.i];
                    self.i += 1;
                    out.push(match e {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        _ => e as char,
                    });
                }
                _ => {
                    // pass UTF-8 bytes through: collect this byte and any continuation bytes
                    let start = self.i - 1;
                    while self.i < self.s.len() && self.s[self.i] & 0xC0 == 0x80 {
                        self.i += 1;
                    }
                    out.push_str(std::str::from_utf8(&self.s[start..self.i]).unwrap_or("?"));
                }
            }
        }
        Err("unterminated string".into())
    }
    /// Parse an integer at the current position.
    ///
    /// # Errors
    /// Returns an error for invalid integers or values outside the `i64` range
    /// (`-2^63 ..= 2^63-1`). The bound is normative (`spec/calculus.adoc`, "Machine
    /// carrier"); the Idris2 reference parser enforces the same one.
    pub fn number(&mut self) -> Result<Json, String> {
        let start = self.i;
        if self.s[self.i] == b'-' {
            self.i += 1;
        }
        while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
            self.i += 1;
        }
        // The slice can only contain b'-' and ASCII digits (that is the loop
        // invariant above), so it is always valid UTF-8 and this decode cannot
        // actually fail. It is still written as a recoverable error rather than
        // a panicking unwrap: the safety argument lives in a loop three lines
        // up, a later edit to the scanning conditions could invalidate it
        // silently, and a validation fault (exit 2) is the documented contract
        // for malformed input — a panic is not. Behaviour on every reachable
        // input is unchanged.
        std::str::from_utf8(&self.s[start..self.i])
            .map_err(|_| "bad number: not valid UTF-8".to_string())?
            .parse::<i64>()
            .map(Json::Num)
            .map_err(|_| "bad number: not an integer in the i64 range".into())
    }
    /// Parse an array after its opening bracket.
    ///
    /// # Errors
    /// Returns an error for malformed elements or missing delimiters.
    pub fn array(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut v = Vec::new();
        self.ws();
        if self.i < self.s.len() && self.s[self.i] == b']' {
            self.i += 1;
            return Ok(Json::Arr(v));
        }
        loop {
            v.push(self.value()?);
            self.ws();
            match self.s.get(self.i) {
                Some(b',') => {
                    self.i += 1;
                }
                Some(b']') => {
                    self.i += 1;
                    return Ok(Json::Arr(v));
                }
                _ => return Err("expected ',' or ']' in array".into()),
            }
        }
    }
    /// Parse an object after its opening brace.
    ///
    /// # Errors
    /// Returns an error for malformed keys, values, or delimiters.
    pub fn object(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut v = Vec::new();
        self.ws();
        if self.i < self.s.len() && self.s[self.i] == b'}' {
            self.i += 1;
            return Ok(Json::Obj(v));
        }
        loop {
            self.ws();
            if self.s.get(self.i) != Some(&b'"') {
                return Err("expected string key".into());
            }
            let k = self.string()?;
            self.ws();
            if self.s.get(self.i) != Some(&b':') {
                return Err("expected ':'".into());
            }
            self.i += 1;
            let val = self.value()?;
            v.push((k, val));
            self.ws();
            match self.s.get(self.i) {
                Some(b',') => {
                    self.i += 1;
                }
                Some(b'}') => {
                    self.i += 1;
                    return Ok(Json::Obj(v));
                }
                _ => return Err("expected ',' or '}' in object".into()),
            }
        }
    }
}
/// Parse one complete JSON value.
///
/// # Errors
/// Returns an error for malformed input or trailing content.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn parse_json(s: &str) -> Result<Json, String> {
    let mut p = P::new(s);
    let v = p.value()?;
    p.ws();
    if p.i != p.s.len() {
        return Err("trailing content after JSON value".into());
    }
    Ok(v)
}
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
impl Json {
    #[must_use]
    pub fn field(&self, k: &str) -> Option<&Json> {
        if let Json::Obj(kvs) = self {
            kvs.iter().find(|(kk, _)| kk == k).map(|(_, v)| v)
        } else {
            None
        }
    }
    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        if let Json::Str(s) = self {
            Some(s)
        } else {
            None
        }
    }
    #[must_use]
    pub fn as_arr(&self) -> Option<&Vec<Json>> {
        if let Json::Arr(a) = self {
            Some(a)
        } else {
            None
        }
    }
}

// ──────────────────────────── grade algebra (mirror) ────────────────────────────
#[derive(Clone, PartialEq)]
#[cfg_attr(creusot, derive(DeepModel), DeepModelTy = "DeltaM")]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum Delta {
    Q(i64),
    Inf,
    Top,
}
#[derive(Clone, PartialEq)]
#[cfg_attr(creusot, derive(DeepModel), DeepModelTy = "FateM")]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum Fate {
    Present,
    Atten(Delta),
    Predicated,
    Dropped,
    Falsified,
}
#[derive(Clone, PartialEq)]
#[cfg_attr(creusot, derive(DeepModel), DeepModelTy = "Bond")]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum Bond {
    Intact,
    Withheld,
    Severed,
    Misbound,
}
#[derive(Clone, PartialEq)]
#[cfg_attr(creusot, derive(DeepModel), DeepModelTy = "Merge")]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum Merge {
    Single,
    Fused,
    Conflated,
}

// loss magnitude key: bigger = more loss = less retention
#[cfg_attr(creusot, ensures(result.0@ == dtag(d.deep_model()) && result.1@ == dval(d.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.0 as int == dtag(delta_m(*d)) && r.1 as int == dval(delta_m(*d))))]
#[must_use]
pub fn dkey(d: &Delta) -> (u8, i64) {
    match d {
        Delta::Q(n) => (0, *n),
        Delta::Inf => (1, 0),
        Delta::Top => (2, 0),
    }
}
/// Add two fidelity losses. `Top` absorbs `Inf`, which absorbs finite losses.
///
/// Finite addition SATURATES: a sum outside the `i64` range is `Inf`, never a
/// wrapped value. `Inf` is the least element of the carrier above every finite
/// loss, so on non-negative operands this is the image of exact addition on
/// ℕ ∪ {∞, ⊤} under the map that sends every finite loss above `i64::MAX` to
/// `Inf` (`creusot_spec.rs`: `sat_hom`, `sat_floor`). It can only lose retention,
/// and it leaves every verdict against a representable floor unchanged
/// (`spec/calculus.adoc`, "Machine carrier"). There is no overflow precondition
/// and no panic.
#[cfg_attr(creusot, ensures(result.deep_model() == dadd_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures delta_m(r) == dadd_m(delta_m(*a), delta_m(*b))))]
#[must_use]
pub fn dadd(a: &Delta, b: &Delta) -> Delta {
    match (a, b) {
        (Delta::Top, _) | (_, Delta::Top) => Delta::Top,
        (Delta::Inf, _) | (_, Delta::Inf) => Delta::Inf,
        (Delta::Q(x), Delta::Q(y)) => match x.checked_add(*y) {
            Some(sum) => Delta::Q(sum),
            None => Delta::Inf,
        },
    }
}
// fate retention order: x ⊑ y (y retains at least as much as x).
// R-2026-07-07 (A2): a CHAIN — Falsified ⊏ Dropped ⊏ Predicated ⊏ Atten δ ⊏ Present
// (Dropped ⊑ Predicated now true; the converse stays false).
/// Return whether `hi` retains at least as much as `lo`.
///
/// Honest fates ascend from `Dropped` through `Predicated` and attenuation to
/// `Present`; smaller attenuation retains more. `Falsified` compares only with itself.
#[cfg_attr(creusot, ensures(result == fate_le_m(lo.deep_model(), hi.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fate_le_m(fate_m(*lo), fate_m(*hi))))]
#[must_use]
pub fn fate_le(lo: &Fate, hi: &Fate) -> bool {
    use Fate::{Atten, Dropped, Falsified, Predicated, Present};
    if lo == hi {
        return true;
    }
    if matches!(lo, Falsified) || matches!(hi, Falsified) {
        return false;
    }
    if matches!(hi, Present) {
        return true;
    }
    if matches!(lo, Present) {
        return false;
    }
    match (lo, hi) {
        (Atten(a), Atten(b)) => dkey(a) >= dkey(b),
        // R-2026-07-07 (A2): a checkbox ⊒ nothing.
        (Predicated | Dropped, Atten(_)) | (Dropped, Predicated) => true,
        _ => false,
    }
}
/// Compose two fates, adding attenuation losses.
///
/// `Present` is the identity; `Falsified` absorbs either operand, followed by
/// `Dropped` and then `Predicated`. For attenuation, `Top` absorbs `Inf`, which
/// absorbs finite losses. Zero attenuation is not normalised here. Finite losses
/// whose sum leaves the `i64` range saturate to `Inf` (see [`dadd`]); this
/// function has no overflow precondition and cannot panic.
#[cfg_attr(creusot, ensures(result.deep_model() == fate_compose_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures fate_m(r) == fate_compose_m(fate_m(*a), fate_m(*b))))]
#[must_use]
pub fn fate_compose(a: &Fate, b: &Fate) -> Fate {
    use Fate::{Atten, Dropped, Falsified, Predicated, Present};
    match (a, b) {
        // R-2026-07-07 (A1): the lie survives the drop.
        (Falsified, _) | (Dropped | Atten(_) | Predicated, Falsified) => Falsified,
        (Dropped, _) | (Atten(_) | Predicated, Dropped) => Dropped,
        (Present, f) => f.clone(),
        (Atten(d1), Present) => Atten(d1.clone()),
        (Atten(d1), Atten(d2)) => Atten(dadd(d1, d2)),
        (Atten(_), Predicated) | (Predicated, _) => Predicated,
    }
}
#[cfg_attr(creusot, ensures(result.deep_model() == fate_meet_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures fate_m(r) == fate_meet_m(fate_m(*a), fate_m(*b))))]
#[must_use]
pub fn fate_meet(a: &Fate, b: &Fate) -> Fate {
    if fate_le(a, b) {
        a.clone()
    } else if fate_le(b, a) {
        b.clone()
    } else {
        Fate::Dropped
    }
}
#[cfg_attr(creusot, ensures(result@ == brank(b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r as int == brank(*b)))]
#[must_use]
pub fn bond_rank(b: &Bond) -> i8 {
    match b {
        Bond::Intact => 3,
        Bond::Withheld => 2,
        Bond::Severed => 1,
        Bond::Misbound => 0,
    }
}
#[cfg_attr(creusot, ensures(result == bond_le_m(lo.deep_model(), hi.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == bond_le_m(*lo, *hi)))]
#[must_use]
pub fn bond_le(lo: &Bond, hi: &Bond) -> bool {
    if matches!(lo, Bond::Misbound) || matches!(hi, Bond::Misbound) {
        return lo == hi;
    }
    bond_rank(lo) <= bond_rank(hi)
}
#[cfg_attr(creusot, ensures(result.deep_model() == bond_compose_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == bond_compose_m(*a, *b)))]
#[must_use]
pub fn bond_compose(a: &Bond, b: &Bond) -> Bond {
    if matches!(a, Bond::Misbound) || matches!(b, Bond::Misbound) {
        return Bond::Misbound;
    }
    if bond_rank(a) <= bond_rank(b) {
        a.clone()
    } else {
        b.clone()
    }
}
#[cfg_attr(creusot, ensures(result.deep_model() == bond_compose_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == bond_compose_m(*a, *b)))]
#[must_use]
pub fn bond_meet(a: &Bond, b: &Bond) -> Bond {
    bond_compose(a, b)
}
#[cfg_attr(creusot, ensures(result@ == mrank(m.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r as int == mrank(*m)))]
#[must_use]
pub fn merge_rank(m: &Merge) -> i8 {
    match m {
        Merge::Single => 3,
        Merge::Fused => 2,
        Merge::Conflated => 1,
    }
}
#[cfg_attr(creusot, ensures(result == merge_le_m(lo.deep_model(), hi.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == merge_le_m(*lo, *hi)))]
#[must_use]
pub fn merge_le(lo: &Merge, hi: &Merge) -> bool {
    if matches!(lo, Merge::Conflated) || matches!(hi, Merge::Conflated) {
        return lo == hi;
    }
    merge_rank(lo) <= merge_rank(hi)
}
#[cfg_attr(creusot, ensures(result.deep_model() == merge_compose_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == merge_compose_m(*a, *b)))]
#[must_use]
pub fn merge_compose(a: &Merge, b: &Merge) -> Merge {
    if matches!(a, Merge::Conflated) || matches!(b, Merge::Conflated) {
        return Merge::Conflated;
    }
    if merge_rank(a) <= merge_rank(b) {
        a.clone()
    } else {
        b.clone()
    }
}
#[cfg_attr(creusot, ensures(result.deep_model() == merge_compose_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == merge_compose_m(*a, *b)))]
#[must_use]
pub fn merge_meet(a: &Merge, b: &Merge) -> Merge {
    merge_compose(a, b)
}

#[derive(Clone)]
#[cfg_attr(creusot, derive(DeepModel), DeepModelTy = "GradeM")]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Grade {
    pub q: Fate,
    pub b: Fate,
    pub c: Fate,
    pub r: Fate,
    pub bond: Bond,
    pub merge: Merge,
}
#[cfg_attr(creusot, ensures(result.deep_model() == eps_m()))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures grade_m(r) == eps_m()))]
#[must_use]
pub fn epsilon() -> Grade {
    Grade {
        q: Fate::Present,
        b: Fate::Present,
        c: Fate::Present,
        r: Fate::Present,
        bond: Bond::Intact,
        merge: Merge::Single,
    }
}
#[cfg_attr(creusot, ensures(result.deep_model() == grade_compose_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures grade_m(r) == grade_compose_m(grade_m(*a), grade_m(*b))))]
#[must_use]
pub fn grade_compose(a: &Grade, b: &Grade) -> Grade {
    Grade {
        q: fate_compose(&a.q, &b.q),
        b: fate_compose(&a.b, &b.b),
        c: fate_compose(&a.c, &b.c),
        r: fate_compose(&a.r, &b.r),
        bond: bond_compose(&a.bond, &b.bond),
        merge: merge_compose(&a.merge, &b.merge),
    }
}
#[cfg_attr(creusot, ensures(result.deep_model() == grade_meet_m(a.deep_model(), b.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures grade_m(r) == grade_meet_m(grade_m(*a), grade_m(*b))))]
#[must_use]
pub fn grade_meet(a: &Grade, b: &Grade) -> Grade {
    Grade {
        q: fate_meet(&a.q, &b.q),
        b: fate_meet(&a.b, &b.b),
        c: fate_meet(&a.c, &b.c),
        r: fate_meet(&a.r, &b.r),
        bond: bond_meet(&a.bond, &b.bond),
        merge: merge_meet(&a.merge, &b.merge),
    }
}

// ──────────────────────────── IR + decode (HC-3/HC-4) ────────────────────────────
pub struct Edge {
    pub id: String,
    pub inputs: Vec<String>,
    pub output: String,
    pub grade: Grade,
}
pub struct Node {
    pub id: String,
    pub kind: String,
    pub present: Vec<String>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Floor {
    pub q: Option<Fate>,
    pub b: Option<Fate>,
    pub c: Option<Fate>,
    pub r: Option<Fate>,
    pub bond: Option<Bond>,
    pub merge: Option<Merge>,
}
pub struct Doc {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
    pub out: String,
    pub floor: Floor,
}

/// The keys the schema allows on each closed object (`schemas/trope-ir.schema.json`).
const DOC_KEYS: &[&str] = &[
    "$schema",
    "$comment",
    "version",
    "profile",
    "nodes",
    "edges",
    "use_model",
];
const NODE_KEYS: &[&str] = &["id", "type", "present", "codomain", "label"];
const EDGE_KEYS: &[&str] = &["id", "effect", "inputs", "output", "grade", "note"];
const GRADE_KEYS: &[&str] = &["fate", "bond", "merge"];
const FATE_KEYS: &[&str] = &["quality", "bearer", "context", "record"];
const USE_MODEL_KEYS: &[&str] = &["id", "label", "output", "floor"];

/// Refuse a key the schema does not list for this object.
///
/// Every object in the schema is closed (`additionalProperties: false`). A
/// key outside `allowed` is a fault and never ignored: a misspelt demand
/// (`mrege` for `merge`) that is skipped is a demand that is not enforced.
/// A value that is not an object passes here and is left to the caller.
///
/// # Errors
/// Returns an error naming `path` and the first key not in `allowed`.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn closed(path: &str, allowed: &[&str], v: &Json) -> Result<(), String> {
    if let Json::Obj(fields) = v {
        if let Some((key, _)) = fields.iter().find(|(k, _)| !allowed.contains(&k.as_str())) {
            return Err(format!("{path}: unknown key \"{key}\""));
        }
    }
    Ok(())
}
/// Decode a fidelity delta.
///
/// # Errors
/// Returns an error unless the value is a non-negative integer, `"inf"`, or `"top"`.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_delta(path: &str, v: &Json) -> Result<Delta, String> {
    match v {
        Json::Num(n) if *n >= 0 => Ok(Delta::Q(*n)),
        Json::Str(s) if s == "inf" => Ok(Delta::Inf),
        Json::Str(s) if s == "top" => Ok(Delta::Top),
        _ => Err(format!(
            "{path}: delta must be a non-negative integer or \"inf\"/\"top\""
        )),
    }
}
/// Decode a fate, normalising zero attenuation to presence.
///
/// Set `is_q` for the quality coordinate, where `Predicated` is permitted.
/// `path` identifies the coordinate in errors, including propagated delta errors.
///
/// # Errors
/// Returns an error for malformed or deceptive fates, or predicates outside quality.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_fate(path: &str, is_q: bool, v: &Json) -> Result<Fate, String> {
    match v.field("k").and_then(|k| k.as_str()) {
        Some("Present") => closed(path, &["k"], v).map(|()| Fate::Present),
        Some("Dropped") => closed(path, &["k"], v).map(|()| Fate::Dropped),
        // R-2026-07-07-03 (A3, ADR 0004): `Attenuated(0) = Present` is imposed by
        // NORMALIZATION AT IR INGEST — Atten(Q 0) is rewritten to Present here,
        // before any grading. Composition preserves normal forms (finite tropical
        // addition reaches 0 only from 0 + 0), so the algebra mirror is untouched.
        Some("Attenuated") => {
            closed(path, &["k", "delta"], v)?;
            match v.field("delta") {
                Some(d) => Ok(match dec_delta(&format!("{path}/delta"), d)? {
                    Delta::Q(0) => Fate::Present,
                    dl => Fate::Atten(dl),
                }),
                None => Err(format!("{path}: Attenuated requires delta")),
            }
        }
        Some("Predicated") => {
            if is_q {
                closed(path, &["k", "predicate"], v).map(|()| Fate::Predicated)
            } else {
                Err(format!(
                    "{path}: Predicated is well-formed only on the quality field"
                ))
            }
        }
        Some("Falsified") => Err(format!(
            "{path}: deceptive Falsified is not writable (prevent profile)"
        )),
        Some(o) => Err(format!("{path}: unknown fate \"{o}\"")),
        None => Err(format!("{path}: fate missing \"k\"")),
    }
}
/// Decode a bond in the prevent profile.
///
/// # Errors
/// Returns an error for a missing, unknown, or deceptive bond.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_bond(path: &str, v: &Json) -> Result<Bond, String> {
    match v.field("k").and_then(|k| k.as_str()) {
        Some("Intact") => closed(path, &["k"], v).map(|()| Bond::Intact),
        Some("Withheld") => closed(path, &["k"], v).map(|()| Bond::Withheld),
        Some("Severed") => closed(path, &["k"], v).map(|()| Bond::Severed),
        Some("Misbound") => Err(format!(
            "{path}: deceptive Misbound is not writable (prevent profile)"
        )),
        Some(o) => Err(format!("{path}: unknown bond \"{o}\"")),
        None => Err(format!("{path}: bond missing \"k\"")),
    }
}
/// Decode a merge in the prevent profile.
///
/// `Fused` requires a non-empty `tau` string; the returned merge discards the tag.
///
/// # Errors
/// Returns an error for a missing, unknown, or deceptive merge, or a missing or empty fusion tag.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_merge(path: &str, v: &Json) -> Result<Merge, String> {
    match v.field("k").and_then(|k| k.as_str()) {
        Some("Single") => closed(path, &["k"], v).map(|()| Merge::Single),
        Some("Fused") => {
            closed(path, &["k", "tau"], v)?;
            match v.field("tau").and_then(|t| t.as_str()) {
                Some(t) if !t.is_empty() => Ok(Merge::Fused),
                Some(_) => Err(format!("{path}: Fused tag must be non-empty")),
                None => Err(format!(
                    "{path}: Fused requires a provenance tag (untagged merge)"
                )),
            }
        }
        Some("Conflated") => Err(format!(
            "{path}: deceptive Conflated is not writable (untagged merge)"
        )),
        Some(o) => Err(format!("{path}: unknown merge \"{o}\"")),
        None => Err(format!("{path}: merge missing \"k\"")),
    }
}
/// Look up a required JSON object field.
///
/// # Errors
/// Returns an error naming the path and key when the field is absent.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn req<'a>(path: &str, k: &str, v: &'a Json) -> Result<&'a Json, String> {
    v.field(k).ok_or_else(|| format!("{path}: missing \"{k}\""))
}
/// Decode a grade and check bearer/bond coherence.
///
/// `value` is the grade object; `epath` names its enclosing edge in errors.
/// After normalisation, a dropped bearer requires `Withheld` or `Severed`;
/// every other accepted bearer fate requires `Intact`.
///
/// # Errors
/// Returns an error for missing or invalid coordinates or an incoherent bond.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_grade(epath: &str, value: &Json) -> Result<Grade, String> {
    closed(&format!("{epath}/grade"), GRADE_KEYS, value)?;
    let fate = req(&format!("{epath}/grade"), "fate", value)?;
    closed(&format!("{epath}/grade/fate"), FATE_KEYS, fate)?;
    let quality = dec_fate(
        &format!("{epath}/grade/fate/quality"),
        true,
        req(&format!("{epath}/grade/fate"), "quality", fate)?,
    )?;
    let bearer = dec_fate(
        &format!("{epath}/grade/fate/bearer"),
        false,
        req(&format!("{epath}/grade/fate"), "bearer", fate)?,
    )?;
    let context = dec_fate(
        &format!("{epath}/grade/fate/context"),
        false,
        req(&format!("{epath}/grade/fate"), "context", fate)?,
    )?;
    let record = dec_fate(
        &format!("{epath}/grade/fate/record"),
        false,
        req(&format!("{epath}/grade/fate"), "record", fate)?,
    )?;
    let bond = dec_bond(
        &format!("{epath}/grade/bond"),
        req(&format!("{epath}/grade"), "bond", value)?,
    )?;
    let merge = dec_merge(
        &format!("{epath}/grade/merge"),
        req(&format!("{epath}/grade"), "merge", value)?,
    )?;
    let bearer_absent = bearer == Fate::Dropped;
    let coherent = if bearer_absent {
        bond != Bond::Intact
    } else {
        bond == Bond::Intact
    };
    if !coherent {
        return Err(format!(
            "{epath}/grade/bond: incoherent with the bearer's fate (HC-4)"
        ));
    }
    Ok(Grade {
        q: quality,
        b: bearer,
        c: context,
        r: record,
        bond,
        merge,
    })
}
/// Decode an array of strings, in order.
///
/// `path` names the array in errors.
///
/// # Errors
/// Returns an error if `v` is not an array or any entry is not a string: a
/// dropped entry would hide an input or a present field from every later check.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn str_list(path: &str, v: &Json) -> Result<Vec<String>, String> {
    let entries = v
        .as_arr()
        .ok_or_else(|| format!("{path}: must be an array of strings"))?;
    entries
        .iter()
        .map(|x| {
            x.as_str()
                .map(String::from)
                .ok_or_else(|| format!("{path}: entries must be strings"))
        })
        .collect()
}
/// Decode an IR node.
///
/// A missing `present` field becomes an empty list.
///
/// # Errors
/// Returns an error for a missing or non-string ID or type, an unknown type,
/// a `present` that is not an array of strings,
/// or a `FloatingQuality` node listing `bearer` in `present`.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_node(v: &Json) -> Result<Node, String> {
    let id = v
        .field("id")
        .and_then(|x| x.as_str())
        .ok_or("nodes: missing id")?
        .to_string();
    closed(&format!("nodes/{id}"), NODE_KEYS, v)?;
    let kind = v
        .field("type")
        .and_then(|x| x.as_str())
        .ok_or_else(|| format!("nodes/{id}: missing type"))?
        .to_string();
    let present = match v.field("present") {
        Some(p) => str_list(&format!("nodes/{id}/present"), p)?,
        None => Vec::new(),
    };
    if kind == "FloatingQuality" && present.iter().any(|p| p == "bearer") {
        return Err(format!(
            "nodes/{id}/present: FloatingQuality may not list a bearer"
        ));
    }
    if !matches!(kind.as_str(), "Trope" | "FloatingQuality" | "Codomain") {
        return Err(format!("nodes/{id}: unknown type \"{kind}\""));
    }
    Ok(Node { id, kind, present })
}
/// Decode an IR edge.
///
/// A missing `inputs` field becomes an empty list, which no effect allows.
/// Grade decoding errors are propagated.
///
/// The effect fixes the edge's shape, as the schema's `if`/`then`/`else` on
/// `fuse` does: `fuse` is the only two-instance effect, takes two distinct
/// inputs, and its grade must carry the labelled `Fused` merge (a `Single`
/// there is false singleness); every other effect takes exactly one input and
/// blends nothing, so its own merge is `Single`.
///
/// # Errors
/// Returns an error for a missing ID or output, an unknown effect, an `inputs`
/// that is not an array of strings, a missing or invalid grade, an
/// input count the effect does not allow, or a merge the effect does not allow.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_edge(v: &Json) -> Result<Edge, String> {
    let id = v
        .field("id")
        .and_then(|x| x.as_str())
        .ok_or("edges: missing id")?
        .to_string();
    closed(&format!("edges/{id}"), EDGE_KEYS, v)?;
    let effect = match v.field("effect").and_then(Json::as_str) {
        Some(effect @ ("preserve" | "project" | "collapse" | "detach" | "attenuate" | "fuse")) => {
            effect
        }
        Some(effect) => return Err(format!("edges/{id}/effect: unknown effect \"{effect}\"")),
        None => return Err(format!("edges/{id}/effect: missing or non-string effect")),
    };
    let inputs = match v.field("inputs") {
        Some(i) => str_list(&format!("edges/{id}/inputs"), i)?,
        None => Vec::new(),
    };
    let output = v
        .field("output")
        .and_then(|x| x.as_str())
        .ok_or_else(|| format!("edges/{id}: missing output"))?
        .to_string();
    let grade = dec_grade(
        &format!("edges/{id}"),
        req(&format!("edges/{id}"), "grade", v)?,
    )?;
    if effect == "fuse" {
        if inputs.len() != 2 {
            return Err(format!("edges/{id}/inputs: fuse takes exactly two inputs"));
        }
        if inputs[0] == inputs[1] {
            return Err(format!("edges/{id}/inputs: fuse takes two distinct inputs"));
        }
        if !matches!(grade.merge, Merge::Fused) {
            return Err(format!(
                "edges/{id}/grade/merge: fuse must carry a labelled Fused merge (false singleness)"
            ));
        }
    } else if inputs.len() != 1 {
        return Err(format!(
            "edges/{id}/inputs: {effect} takes exactly one input"
        ));
    } else if !matches!(grade.merge, Merge::Single) {
        return Err(format!(
            "edges/{id}/grade/merge: only fuse may carry a Fused merge; {effect} blends nothing"
        ));
    }
    Ok(Edge {
        id,
        inputs,
        output,
        grade,
    })
}
/// Decode the optional coordinates of a use-model floor.
///
/// Missing coordinates remain `None` and impose no requirement when checked.
/// Fate coordinates use the same zero-attenuation normalisation as edge grades.
///
/// # Errors
/// Returns an error if a supplied coordinate is invalid in the prevent profile.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_floor(v: &Json) -> Result<Floor, String> {
    // A floor that is not an object, or whose `fate` is not an object, is a
    // malformed requirement. Reading it as "no demand" would pass any grade.
    if !matches!(v, Json::Obj(_)) {
        return Err("use_model/floor: floor must be an object".into());
    }
    closed("use_model/floor", GRADE_KEYS, v)?;
    let fa = v.field("fate");
    if !matches!(fa, None | Some(Json::Obj(_))) {
        return Err("use_model/floor/fate: fate must be an object".into());
    }
    if let Some(fate) = fa {
        closed("use_model/floor/fate", FATE_KEYS, fate)?;
    }
    let ff = |k: &str, is_q: bool| -> Result<Option<Fate>, String> {
        match fa.and_then(|o| o.field(k)) {
            Some(fv) => Ok(Some(dec_fate(
                &format!("use_model/floor/fate/{k}"),
                is_q,
                fv,
            )?)),
            None => Ok(None),
        }
    };
    let bo = match v.field("bond") {
        Some(bv) => Some(dec_bond("use_model/floor/bond", bv)?),
        None => None,
    };
    let me = match v.field("merge") {
        Some(mv) => Some(dec_merge("use_model/floor/merge", mv)?),
        None => None,
    };
    let fl = Floor {
        q: ff("quality", true)?,
        b: ff("bearer", false)?,
        c: ff("context", false)?,
        r: ff("record", false)?,
        bond: bo,
        merge: me,
    };
    // The schema gives the floor and its `fate` `minProperties: 1`: a floor
    // that demands nothing is refused, not read as met.
    let no_fate = fl.q.is_none() && fl.b.is_none() && fl.c.is_none() && fl.r.is_none();
    if fa.is_some() && no_fate {
        return Err("use_model/floor/fate: fate must demand at least one field".into());
    }
    if no_fate && fl.bond.is_none() && fl.merge.is_none() {
        return Err("use_model/floor: floor must demand at least one coordinate".into());
    }
    Ok(fl)
}
/// Validate the graph structure the calculus requires before grading: node
/// and edge IDs are unique, every referenced node (edge inputs, edge outputs,
/// and `use_model.output`) is declared, each node has at most one producing
/// edge, and the producer graph is acyclic.
///
/// Structural faults are validation faults and MUST NOT produce a verdict:
/// accumulation treats a missing producer as grade ε, so without this check
/// an undeclared `use_model.output` silently returned `p-sufficient`.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
fn validate_graph(nodes: &[Node], edges: &[Edge], out: &str) -> Result<(), String> {
    let mut declared: BTreeSet<&str> = BTreeSet::new();
    for n in nodes {
        if !declared.insert(n.id.as_str()) {
            return Err(format!("nodes/{}: duplicate node id", n.id));
        }
    }
    if !declared.contains(out) {
        return Err(format!("use_model/output: undeclared node \"{out}\""));
    }
    let mut producer: BTreeMap<&str, &str> = BTreeMap::new();
    let mut edge_ids = BTreeSet::new();
    for e in edges {
        if !edge_ids.insert(e.id.as_str()) {
            return Err(format!("edges/{}: duplicate edge id", e.id));
        }
        if !declared.contains(e.output.as_str()) {
            return Err(format!(
                "edges/{}/output: undeclared node \"{}\"",
                e.id, e.output
            ));
        }
        for i in &e.inputs {
            if !declared.contains(i.as_str()) {
                return Err(format!("edges/{}/inputs: undeclared node \"{}\"", e.id, i));
            }
        }
        if let Some(prev) = producer.insert(e.output.as_str(), e.id.as_str()) {
            return Err(format!(
                "edges/{}/output: node \"{}\" already produced by edge \"{}\"",
                e.id, e.output, prev
            ));
        }
    }
    // Acyclicity: Kahn over every edge; an unemittable remainder is a cycle.
    let mut emitted: BTreeSet<&str> = BTreeSet::new();
    let mut remaining: Vec<&Edge> = edges.iter().collect();
    while !remaining.is_empty() {
        let is_ready = |e: &Edge| {
            e.inputs
                .iter()
                .all(|i| !producer.contains_key(i.as_str()) || emitted.contains(i.as_str()))
        };
        match remaining.iter().position(|e| is_ready(e)) {
            Some(idx) => {
                emitted.insert(remaining.remove(idx).output.as_str());
            }
            None => {
                return Err(format!(
                    "edges/{}: cycle in the producer graph",
                    remaining[0].id
                ));
            }
        }
    }
    Ok(())
}

/// Decode an IR document under the shared 0.1/0.2 semantics.
///
/// # Errors
/// Returns an error for unsupported versions, missing document fields,
/// invalid nodes, edges, or floors, or a structurally invalid graph
/// (duplicate node or edge IDs, undeclared node references, duplicate
/// producers, or cycles) — see `validate_graph`.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn dec_doc(v: &Json) -> Result<Doc, String> {
    closed("document", DOC_KEYS, v)?;
    // Accepted document versions (IR 0.2, R-2026-07-07). "0.1" stays accepted:
    // the wire format is identical, and 0.1 documents are normalized and graded
    // under the same (0.2) semantics.
    match v.field("version").and_then(Json::as_str) {
        Some("0.1" | "0.2") => {}
        Some(o) => return Err(format!("version: unsupported \"{o}\" (accepted: 0.1, 0.2)")),
        None => return Err("missing \"version\"".into()),
    }
    match v.field("profile").and_then(Json::as_str) {
        Some("prevent") => {}
        Some(profile) => {
            return Err(format!(
                "profile: unsupported \"{profile}\" (expected prevent)"
            ))
        }
        None => return Err("profile: missing or non-string profile".into()),
    }
    let nodes = v
        .field("nodes")
        .and_then(Json::as_arr)
        .ok_or("missing nodes")?
        .iter()
        .map(dec_node)
        .collect::<Result<Vec<_>, _>>()?;
    let edges = v
        .field("edges")
        .and_then(Json::as_arr)
        .ok_or("missing edges")?
        .iter()
        .map(dec_edge)
        .collect::<Result<Vec<_>, _>>()?;
    let um = v.field("use_model").ok_or("missing use_model")?;
    closed("use_model", USE_MODEL_KEYS, um)?;
    let out = um
        .field("output")
        .and_then(|x| x.as_str())
        .ok_or("use_model: missing output")?
        .to_string();
    let floor = dec_floor(um.field("floor").ok_or("use_model: missing floor")?)?;
    validate_graph(&nodes, &edges, &out)?;
    Ok(Doc {
        nodes,
        edges,
        out,
        floor,
    })
}

// ──────────────────────────── checker (DAG accumulate + verdict + witness) ────────
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn acc(edges: &[Edge], node: &str, fuel: usize, memo: &mut BTreeMap<String, Grade>) -> Grade {
    if fuel == 0 {
        return epsilon();
    }
    if let Some(g) = memo.get(node) {
        return g.clone();
    }
    let prod = edges.iter().find(|e| e.output == node);
    let g = match prod {
        None => epsilon(),
        Some(e) => {
            let ins: Vec<Grade> = e
                .inputs
                .iter()
                .map(|s| acc(edges, s, fuel - 1, memo))
                .collect();
            match ins.len() {
                0 => e.grade.clone(),
                1 => grade_compose(&ins[0], &e.grade),
                _ => {
                    let mut m = ins[0].clone();
                    for x in &ins[1..] {
                        m = grade_meet(&m, x);
                    }
                    grade_compose(&m, &e.grade)
                }
            }
        }
    };
    memo.insert(node.to_string(), g.clone());
    g
}
#[cfg_attr(creusot, ensures((result@.len() == 0) == floor_le_m(*fl, g.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r@.len() == 0) == floor_le_m(*fl, grade_m(*g))))]
#[must_use]
pub fn violations(fl: &Floor, g: &Grade) -> Vec<String> {
    let mut v = Vec::new();
    if let Some(d) = &fl.q {
        if !fate_le(d, &g.q) {
            v.push("fate.quality".into());
        }
    }
    if let Some(d) = &fl.b {
        if !fate_le(d, &g.b) {
            v.push("fate.bearer".into());
        }
    }
    if let Some(d) = &fl.c {
        if !fate_le(d, &g.c) {
            v.push("fate.context".into());
        }
    }
    if let Some(d) = &fl.r {
        if !fate_le(d, &g.r) {
            v.push("fate.record".into());
        }
    }
    if let Some(d) = &fl.bond {
        if !bond_le(d, &g.bond) {
            v.push("bond".into());
        }
    }
    if let Some(d) = &fl.merge {
        if !merge_le(d, &g.merge) {
            v.push("merge".into());
        }
    }
    v
}
/// The candidate witness edges in the order calculus §6.2 prescribes:
/// topological order over the selected output's *ancestor* DAG, ties
/// between ready edges broken by edge ID. JSON document order must not
/// affect the result, and a violating edge that is not an ancestor of the
/// output is never a candidate — document-order scanning got both wrong.
///
/// Documents reaching here are schema-valid DAGs. On a malformed cyclic
/// graph the unemittable remainder is simply skipped (accumulation stays
/// fuel-bounded in `acc`), never an infinite loop.
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
fn topo_witness_order(doc: &Doc) -> Vec<&Edge> {
    let producer: BTreeMap<&str, &Edge> =
        doc.edges.iter().map(|e| (e.output.as_str(), e)).collect();
    // Ancestors of the output: backwards closure through producer inputs.
    let mut ancestors: BTreeSet<&str> = BTreeSet::new();
    let mut stack: Vec<&str> = vec![doc.out.as_str()];
    while let Some(n) = stack.pop() {
        if ancestors.insert(n) {
            if let Some(e) = producer.get(n) {
                stack.extend(e.inputs.iter().map(String::as_str));
            }
        }
    }
    let mut remaining: Vec<&Edge> = ancestors
        .iter()
        .filter_map(|n| producer.get(n).copied())
        .collect();
    let mut emitted: BTreeSet<&str> = BTreeSet::new();
    let mut order: Vec<&Edge> = Vec::new();
    while !remaining.is_empty() {
        // Ready = every produced input already emitted (producerless
        // inputs are roots, grade ε). Pick the smallest edge ID.
        let is_ready = |e: &Edge| {
            e.inputs
                .iter()
                .all(|i| !producer.contains_key(i.as_str()) || emitted.contains(i.as_str()))
        };
        let ready = remaining
            .iter()
            .enumerate()
            .filter(|(_, e)| is_ready(e))
            .min_by(|(_, a), (_, b)| a.id.cmp(&b.id))
            .map(|(idx, _)| idx);
        match ready {
            Some(idx) => {
                let e = remaining.remove(idx);
                emitted.insert(e.output.as_str());
                order.push(e);
            }
            None => break,
        }
    }
    order
}

#[must_use]
#[cfg(not(creusot))] // OPEN, outside the Creusot proof scope (verification/creusot/SCOPE)
pub fn check(doc: &Doc) -> (String, Option<(String, String)>) {
    let fuel = doc.edges.len() + 1;
    let mut memo = BTreeMap::new();
    let final_g = acc(&doc.edges, &doc.out, fuel, &mut memo);
    let bad = violations(&doc.floor, &final_g);
    if bad.is_empty() {
        return ("p-sufficient".into(), None);
    }
    // Witness (calculus §6.2): the first edge in topological order over
    // the output's ancestor DAG (edge-ID tie-break) whose accumulated
    // output grade violates the floor in a failing coordinate.
    for e in topo_witness_order(doc) {
        let mut m2 = BTreeMap::new();
        let g = acc(&doc.edges, &e.output, fuel, &mut m2);
        let hit: Vec<String> = violations(&doc.floor, &g)
            .into_iter()
            .filter(|c| bad.contains(c))
            .collect();
        if let Some(c) = hit.first() {
            return ("p-insufficient".into(), Some((e.id.clone(), c.clone())));
        }
    }
    ("p-insufficient".into(), None)
}

/// The retention order ⊑ on grades: the componentwise product order.
///
/// True iff `hi` retains at least as much as `lo` in EVERY coordinate: the
/// conjunction of the four field-fates with bond and merge, built only from the
/// per-coordinate orders already used by `violations`.
///
/// On the honest fragment (no `Falsified`, `Misbound` or `Conflated`) this
/// agrees with `gradeLte` in Agda (`TB/Order.agda`) and Idris2
/// (`verification/proofs/idris2/Trope/Grade.idr`). On deceptive values it does
/// NOT: in Rust a deceptive value is comparable only with itself, while the
/// Agda/Idris2 order puts each deceptive value at the bottom. Owner ruling 13a
/// (19 Nov 2026) keeps the Rust order as it is; see the "Rust order on
/// deceptive values" row in `docs/status/PROOF-STATUS.adoc`. The prevent-profile
/// decoder never produces deceptive values, so the CLI cannot reach the
/// difference; direct library callers can.
///
/// Exposed so downstream consumers (e.g. a query engine doing loss-bounded
/// traversal) can compare grades in-process instead of reimplementing the
/// order and forking the semantics.
#[cfg_attr(creusot, ensures(result == grade_le_m(lo.deep_model(), hi.deep_model())))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == grade_le_m(grade_m(*lo), grade_m(*hi))))]
#[must_use]
pub fn grade_le(lo: &Grade, hi: &Grade) -> bool {
    fate_le(&lo.q, &hi.q)
        && fate_le(&lo.b, &hi.b)
        && fate_le(&lo.c, &hi.c)
        && fate_le(&lo.r, &hi.r)
        && bond_le(&lo.bond, &hi.bond)
        && merge_le(&lo.merge, &hi.merge)
}

#[cfg(test)]
mod grade_le_tests {
    use super::*;

    /// ⊑ is reflexive (Trope.Grade: the product order over reflexive coordinates).
    #[test]
    fn reflexive() {
        assert!(grade_le(&epsilon(), &epsilon()));
    }

    /// ε is the TOP of the retention order: everything retains at most as much.
    #[test]
    fn epsilon_is_top() {
        let mut g = epsilon();
        g.q = Fate::Atten(Delta::Q(1));
        assert!(grade_le(&g, &epsilon()), "any loss must be <= epsilon");
        assert!(
            !grade_le(&epsilon(), &g),
            "epsilon must not be <= a lossy grade"
        );
    }

    /// Retention DECREASES as loss grows, so a bigger delta is lower in the order.
    #[test]
    fn larger_delta_retains_less() {
        let (mut lo, mut hi) = (epsilon(), epsilon());
        lo.q = Fate::Atten(Delta::Q(10));
        hi.q = Fate::Atten(Delta::Q(3));
        assert!(grade_le(&lo, &hi), "Atten(10) retains less than Atten(3)");
        assert!(!grade_le(&hi, &lo));
    }

    /// Unknown (⊤) is the BOTTOM: below every finite loss, and below Total.
    #[test]
    fn unknown_is_bottom() {
        let (mut top, mut fin) = (epsilon(), epsilon());
        top.q = Fate::Atten(Delta::Top);
        fin.q = Fate::Atten(Delta::Q(9999));
        assert!(grade_le(&top, &fin), "Top must be below any finite loss");
        assert!(!grade_le(&fin, &top));
    }

    /// The order is COMPONENTWISE: failing any one coordinate fails the whole.
    #[test]
    fn componentwise() {
        let mut g = epsilon();
        g.bond = Bond::Severed;
        assert!(
            !grade_le(&epsilon(), &g),
            "a severed bond must break the order"
        );
        let mut h = epsilon();
        h.r = Fate::Dropped;
        assert!(
            !grade_le(&epsilon(), &h),
            "a dropped record must break the order"
        );
    }

    /// The pair a downstream query engine depends on: the same declared loss
    /// satisfies one floor and not another. This is the whole use-relativity claim.
    #[test]
    fn same_loss_different_floors() {
        let mut residue = epsilon();
        residue.q = Fate::Atten(Delta::Q(6));
        let (mut strict, mut loose) = (epsilon(), epsilon());
        strict.q = Fate::Atten(Delta::Q(3));
        loose.q = Fate::Atten(Delta::Q(10));
        assert!(
            !grade_le(&strict, &residue),
            "floor 3 must NOT be met by loss 6"
        );
        assert!(grade_le(&loose, &residue), "floor 10 must be met by loss 6");
    }
}

#[cfg(test)]
mod dadd_saturation_tests {
    use super::*;

    const MAX: i64 = i64::MAX;

    /// In range, finite addition is exact.
    #[test]
    fn exact_in_range() {
        assert!(dadd(&Delta::Q(2), &Delta::Q(3)) == Delta::Q(5));
        assert!(dadd(&Delta::Q(MAX - 1), &Delta::Q(1)) == Delta::Q(MAX));
    }

    /// Out of range, the sum is `Inf`: never a wrapped (negative) loss.
    #[test]
    fn saturates_to_inf() {
        assert!(dadd(&Delta::Q(MAX), &Delta::Q(1)) == Delta::Inf);
        assert!(dadd(&Delta::Q(MAX), &Delta::Q(MAX)) == Delta::Inf);
        assert!(dadd(&Delta::Q(1), &Delta::Q(MAX)) == Delta::Inf);
    }

    /// `Top` still absorbs a saturated sum, and `Inf` still absorbs finite losses.
    #[test]
    fn absorption_survives_saturation() {
        let sat = dadd(&Delta::Q(MAX), &Delta::Q(1));
        assert!(dadd(&sat, &Delta::Top) == Delta::Top);
        assert!(dadd(&sat, &Delta::Q(7)) == Delta::Inf);
    }

    /// L1 on non-negative losses, across the saturation boundary, both groupings.
    #[test]
    fn associative_across_the_boundary() {
        let vals = [0, 1, 2, MAX / 2, MAX / 2 + 1, MAX - 1, MAX];
        for &x in &vals {
            for &y in &vals {
                for &z in &vals {
                    let (a, b, c) = (Delta::Q(x), Delta::Q(y), Delta::Q(z));
                    assert!(
                        dadd(&dadd(&a, &b), &c) == dadd(&a, &dadd(&b, &c)),
                        "({x} + {y}) + {z}"
                    );
                    assert!(dadd(&a, &b) == dadd(&b, &a), "{x} + {y}");
                }
            }
        }
    }

    /// L4 on non-negative losses: more loss in, at least as much loss out.
    #[test]
    fn monotone_across_the_boundary() {
        let vals = [1, 2, MAX / 2, MAX / 2 + 1, MAX - 1, MAX];
        for &x in &vals {
            for &y in &vals {
                for &z in &vals {
                    let (a, b, c) = (
                        Fate::Atten(Delta::Q(x)),
                        Fate::Atten(Delta::Q(y)),
                        Fate::Atten(Delta::Q(z)),
                    );
                    if fate_le(&a, &b) {
                        assert!(fate_le(&fate_compose(&a, &c), &fate_compose(&b, &c)));
                        assert!(fate_le(&fate_compose(&c, &a), &fate_compose(&c, &b)));
                    }
                }
            }
        }
    }

    /// The audit's wrong accept: a saturated loss fails every finite floor and
    /// meets the floors `Atten(Inf)` and `Atten(Top)`, exactly as the true sum does.
    #[test]
    fn saturated_loss_against_floors() {
        let g = fate_compose(&Fate::Atten(Delta::Q(MAX)), &Fate::Atten(Delta::Q(1)));
        assert!(!fate_le(&Fate::Atten(Delta::Q(5)), &g));
        assert!(!fate_le(&Fate::Atten(Delta::Q(MAX)), &g));
        assert!(fate_le(&Fate::Atten(Delta::Inf), &g));
        assert!(fate_le(&Fate::Atten(Delta::Top), &g));
    }

    /// The JSON integer bound: `i64::MAX` parses, one above is a parse fault.
    #[test]
    fn integer_literal_bound() {
        assert!(matches!(
            parse_json("9223372036854775807"),
            Ok(Json::Num(MAX))
        ));
        assert!(parse_json("9223372036854775808").is_err());
        assert!(parse_json("-9223372036854775808").is_ok());
        assert!(parse_json("-9223372036854775809").is_err());
    }
}

#[cfg(test)]
mod decoder_profile_effect_tests {
    use super::*;

    fn fixture() -> Json {
        parse_json(include_str!(
            "../../../tests/conformance/fixtures/atten-zero-normalizes.ir.json"
        ))
        .unwrap()
    }

    fn set_field(value: &mut Json, name: &str, replacement: Option<Json>) {
        let Json::Obj(fields) = value else {
            panic!("expected an object");
        };
        fields.retain(|(key, _)| key != name);
        if let Some(replacement) = replacement {
            fields.push((name.to_string(), replacement));
        }
    }

    #[test]
    fn document_requires_prevent_profile() {
        assert!(dec_doc(&fixture()).is_ok());
        for value in [None, Some(Json::Null), Some(Json::Str("detect".into()))] {
            let mut doc = fixture();
            set_field(&mut doc, "profile", value);
            assert!(matches!(dec_doc(&doc), Err(e) if e.contains("profile")));
        }
    }

    #[test]
    fn edge_requires_a_writable_effect() {
        let Json::Arr(edges) = fixture().field("edges").unwrap().clone() else {
            panic!("expected edges");
        };
        let edge = &edges[0];
        for effect in ["preserve", "project", "collapse", "detach", "attenuate"] {
            let mut edge = edge.clone();
            set_field(&mut edge, "effect", Some(Json::Str(effect.into())));
            assert!(dec_edge(&edge).is_ok(), "{effect}");
        }
        assert!(dec_edge(&fuse_edge()).is_ok(), "fuse");
        for value in [None, Some(Json::Null), Some(Json::Str("falsify".into()))] {
            let mut doc = fixture();
            let Json::Obj(ref mut fields) = doc else {
                panic!("expected a document");
            };
            let Json::Arr(edges) = &mut fields
                .iter_mut()
                .find(|field| field.0 == "edges")
                .unwrap()
                .1
            else {
                panic!("expected edges");
            };
            set_field(&mut edges[0], "effect", value);
            assert!(matches!(dec_doc(&doc), Err(e) if e.contains("effect")));
        }
    }

    /// The fuse edge of the positive fixture: two inputs, labelled `Fused` merge.
    fn fuse_edge() -> Json {
        let doc = parse_json(include_str!(
            "../../../tests/conformance/fixtures/weather-fuse.ir.json"
        ))
        .unwrap();
        let Json::Arr(edges) = doc.field("edges").unwrap().clone() else {
            panic!("expected edges");
        };
        edges[0].clone()
    }

    fn inputs(names: &[&str]) -> Json {
        Json::Arr(names.iter().map(|n| Json::Str((*n).into())).collect())
    }

    /// A fuse edge must carry the labelled merge: `Single` on it is false singleness.
    #[test]
    fn fuse_requires_a_fused_merge() {
        let mut edge = fuse_edge();
        let Json::Obj(fields) = &mut edge else {
            panic!("expected an edge");
        };
        let grade = &mut fields.iter_mut().find(|f| f.0 == "grade").unwrap().1;
        let single = Json::Obj(vec![("k".into(), Json::Str("Single".into()))]);
        set_field(grade, "merge", Some(single));
        assert!(matches!(dec_edge(&edge), Err(e) if e.contains("grade/merge")));
    }

    /// Fuse is the only two-instance effect; every other effect is single-instance.
    #[test]
    fn effect_fixes_the_input_count() {
        for names in [&[][..], &["s1"], &["s1", "s2", "s1"]] {
            let mut edge = fuse_edge();
            set_field(&mut edge, "inputs", Some(inputs(names)));
            assert!(
                matches!(dec_edge(&edge), Err(e) if e.contains("inputs")),
                "fuse with {} inputs",
                names.len()
            );
        }
        let Json::Arr(edges) = fixture().field("edges").unwrap().clone() else {
            panic!("expected edges");
        };
        for names in [&[][..], &["n0", "n1"]] {
            let mut edge = edges[0].clone();
            set_field(&mut edge, "inputs", Some(inputs(names)));
            assert!(
                matches!(dec_edge(&edge), Err(e) if e.contains("inputs")),
                "single-instance effect with {} inputs",
                names.len()
            );
        }
    }
    /// A list that drops an entry hides it from every later check, so
    /// `inputs` and `present` must be arrays of strings.
    #[test]
    fn string_lists_are_strict() {
        let mut edge = fuse_edge();
        let mixed = Json::Arr(vec![
            Json::Str("s1".into()),
            Json::Str("s2".into()),
            Json::Num(7),
        ]);
        set_field(&mut edge, "inputs", Some(mixed));
        assert!(matches!(dec_edge(&edge), Err(e) if e.contains("inputs")));

        let Json::Arr(nodes) = fixture().field("nodes").unwrap().clone() else {
            panic!("expected nodes");
        };
        assert!(dec_node(&nodes[0]).is_ok());
        for present in [
            Json::Str("quality".into()),
            Json::Arr(vec![Json::Str("quality".into()), Json::Num(7)]),
        ] {
            let mut node = nodes[0].clone();
            set_field(&mut node, "present", Some(present));
            assert!(matches!(dec_node(&node), Err(e) if e.contains("present")));
        }
    }

    /// A fuse of a node with itself blends nothing, and only a fuse blends:
    /// a single-instance effect that declares `Fused` is refused.
    #[test]
    fn only_a_fuse_of_two_distinct_inputs_is_fused() {
        let mut edge = fuse_edge();
        set_field(&mut edge, "inputs", Some(inputs(&["s1", "s1"])));
        assert!(matches!(dec_edge(&edge), Err(e) if e.contains("distinct")));

        let mut edge = fuse_edge();
        set_field(&mut edge, "effect", Some(Json::Str("preserve".into())));
        set_field(&mut edge, "inputs", Some(inputs(&["s1"])));
        assert!(matches!(dec_edge(&edge), Err(e) if e.contains("grade/merge")));
    }

    /// A floor that is not an object, or that demands nothing, is a fault and
    /// never an empty requirement; so is a `fate` inside it.
    #[test]
    fn a_malformed_or_empty_floor_is_refused() {
        for bad in [
            "7",
            "null",
            "\"merge\"",
            "true",
            "[]",
            "{}",
            r#"{"mrege":1}"#,
        ] {
            let v = parse_json(bad).unwrap();
            assert!(
                matches!(dec_floor(&v), Err(e) if e.starts_with("use_model/floor:")),
                "{bad}"
            );
        }
        for bad in ["7", "null", "[]", "{}", r#"{"qualty":1}"#] {
            let v = parse_json(&format!(r#"{{"fate":{bad},"merge":{{"k":"Single"}}}}"#)).unwrap();
            assert!(
                matches!(dec_floor(&v), Err(e) if e.starts_with("use_model/floor/fate:")),
                "{bad}"
            );
        }
        let ok = parse_json(r#"{"merge":{"k":"Single"}}"#).unwrap();
        assert!(dec_floor(&ok).is_ok());
        let ok = parse_json(r#"{"fate":{"record":{"k":"Present"}}}"#).unwrap();
        assert!(dec_floor(&ok).is_ok());
    }
    /// Walk to the value at `path`: object keys, or decimal indices into arrays.
    fn at<'a>(value: &'a mut Json, path: &[&str]) -> &'a mut Json {
        let mut here = value;
        for step in path {
            here = match here {
                Json::Obj(fields) => {
                    &mut fields
                        .iter_mut()
                        .find(|field| field.0 == *step)
                        .unwrap_or_else(|| panic!("no key {step}"))
                        .1
                }
                Json::Arr(items) => &mut items[step.parse::<usize>().unwrap()],
                _ => panic!("cannot step into {step}"),
            };
        }
        here
    }

    fn add_key(doc: &mut Json, path: &[&str], key: &str) {
        let Json::Obj(fields) = at(doc, path) else {
            panic!("expected an object at {path:?}");
        };
        fields.push((key.to_string(), Json::Str("x".into())));
    }

    /// Every object in the schema is closed: a key outside its properties is
    /// a fault that names the object and the key, at every level.
    #[test]
    fn every_object_refuses_an_unknown_key() {
        let fuse = include_str!("../../../tests/conformance/fixtures/weather-fuse.ir.json");
        let collapse = include_str!("../../../tests/conformance/fixtures/duck-collapse.ir.json");
        let twice =
            include_str!("../../../tests/conformance/fixtures/compose-attenuate-twice.ir.json");
        let grade = ["edges", "0", "grade"];
        let cases: &[(&str, &[&str], &str)] = &[
            (fuse, &[], "document"),
            (fuse, &["nodes", "0"], "nodes/s1"),
            (fuse, &["edges", "0"], "edges/e_fuse"),
            (fuse, &grade, "edges/e_fuse/grade"),
            (
                fuse,
                &["edges", "0", "grade", "fate"],
                "edges/e_fuse/grade/fate",
            ),
            (
                fuse,
                &["edges", "0", "grade", "fate", "record"],
                "edges/e_fuse/grade/fate/record",
            ),
            (
                twice,
                &["edges", "0", "grade", "fate", "quality"],
                "edges/e_att1/grade/fate/quality",
            ),
            (
                collapse,
                &["edges", "0", "grade", "fate", "quality"],
                "edges/e_collapse/grade/fate/quality",
            ),
            (
                collapse,
                &["edges", "0", "grade", "fate", "bearer"],
                "edges/e_collapse/grade/fate/bearer",
            ),
            (
                fuse,
                &["edges", "0", "grade", "bond"],
                "edges/e_fuse/grade/bond",
            ),
            (
                fuse,
                &["edges", "0", "grade", "merge"],
                "edges/e_fuse/grade/merge",
            ),
            (
                twice,
                &["edges", "0", "grade", "merge"],
                "edges/e_att1/grade/merge",
            ),
            (fuse, &["use_model"], "use_model"),
            (fuse, &["use_model", "floor"], "use_model/floor"),
            (
                fuse,
                &["use_model", "floor", "merge"],
                "use_model/floor/merge",
            ),
            (
                twice,
                &["use_model", "floor", "fate"],
                "use_model/floor/fate",
            ),
            (
                twice,
                &["use_model", "floor", "fate", "quality"],
                "use_model/floor/fate/quality",
            ),
        ];
        for (src, path, name) in cases {
            let mut doc = parse_json(src).unwrap();
            assert!(dec_doc(&doc).is_ok(), "{name}: the base document decodes");
            add_key(&mut doc, path, "zzz");
            assert_eq!(
                dec_doc(&doc).err(),
                Some(format!("{name}: unknown key \"zzz\"")),
                "{name}"
            );
        }
        // A floor bond: no positive fixture demands one, so write it here.
        let mut doc = parse_json(fuse).unwrap();
        *at(&mut doc, &["use_model", "floor"]) =
            parse_json(r#"{"bond":{"k":"Intact","zzz":"x"}}"#).unwrap();
        assert_eq!(
            dec_doc(&doc).err(),
            Some("use_model/floor/bond: unknown key \"zzz\"".to_string())
        );
        // The headline case: a misspelt demand beside a good one.
        let mut doc = parse_json(fuse).unwrap();
        *at(&mut doc, &["use_model", "floor"]) =
            parse_json(r#"{"mrege":{"k":"Single"},"fate":{"record":{"k":"Present"}}}"#).unwrap();
        assert_eq!(
            dec_doc(&doc).err(),
            Some("use_model/floor: unknown key \"mrege\"".to_string())
        );
    }

    /// The rule refuses nothing the schema lists: every optional property
    /// still decodes.
    #[test]
    fn every_listed_optional_key_is_accepted() {
        let mut doc = parse_json(include_str!(
            "../../../tests/conformance/fixtures/duck-collapse.ir.json"
        ))
        .unwrap();
        assert!(doc.field("$schema").is_some() && doc.field("$comment").is_some());
        add_key(&mut doc, &["nodes", "0"], "label");
        add_key(&mut doc, &["nodes", "0"], "codomain");
        add_key(&mut doc, &["use_model"], "id");
        add_key(&mut doc, &["use_model"], "label");
        assert!(at(&mut doc, &["edges", "0"]).field("note").is_some());
        assert!(at(&mut doc, &["edges", "0", "grade", "fate", "quality"])
            .field("predicate")
            .is_some());
        assert_eq!(dec_doc(&doc).err(), None);
    }
}
