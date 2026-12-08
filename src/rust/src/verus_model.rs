// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// Verus logical model and laws for the Rust fast core.
//
// Compiled ONLY under `cfg(verus_keep_ghost)`, which Verus itself sets (see the
// top of lib.rs). An ordinary build never sees this file.
//
// This is the Verus counterpart of `creusot_spec.rs`, and it is deliberately a
// transcription of the same statements, so the two verifiers can be read side by
// side. It is NOT a second independent witness: both check the same Rust source
// against models written by the same hand, and both end in an SMT solver
// (PROOF-POLICY §1.2; verification/verus/README.adoc, "What this is not").
//
// Layout:
//   1. The model types. `Delta` and `Fate` carry an `i64`; their model mirrors
//      them over the unbounded `int`, so it can also state the exact
//      specification carrier ℕ ∪ {∞, ⊤}. `Bond` and `Merge` are their own model.
//   2. Transcriptions of the Rust functions (`*_m`). Each program function in
//      SCOPE carries `ensures <model of result> == f_m(<models of arguments>)` in
//      lib.rs, so Verus proves the shipped code equal to the transcription.
//   3. The laws over the transcriptions: L1 associativity under non-negative
//      losses, L4 monotonicity of `dadd`, and saturation (homomorphism,
//      monotonicity, soundness, floor and verdict preservation).
//
// Scope: verification/verus/SCOPE. The laws Creusot carries that are not restated
// here (L2, L3, L5, L6, the order's preorder laws, meet as glb, the Agda
// correspondence) are listed there as NOT ATTEMPTED under Verus.

use super::*;
use vstd::prelude::*;

verus! {

// ───────────────────────────── 1. model types ─────────────────────────────

/// Model of `Delta`: the finite loss is an unbounded integer.
pub enum DeltaM {
    Q(int),
    Inf,
    Top,
}

/// Model of `Fate`.
pub enum FateM {
    Present,
    Atten(DeltaM),
    Predicated,
    Dropped,
    Falsified,
}

/// Model of `Grade`.
pub struct GradeM {
    pub q: FateM,
    pub b: FateM,
    pub c: FateM,
    pub r: FateM,
    pub bond: Bond,
    pub merge: Merge,
}

/// The model of a machine `Delta`.
pub open spec fn delta_m(d: Delta) -> DeltaM {
    match d {
        Delta::Q(n) => DeltaM::Q(n as int),
        Delta::Inf => DeltaM::Inf,
        Delta::Top => DeltaM::Top,
    }
}

/// The model of a machine `Fate`.
pub open spec fn fate_m(f: Fate) -> FateM {
    match f {
        Fate::Present => FateM::Present,
        Fate::Atten(d) => FateM::Atten(delta_m(d)),
        Fate::Predicated => FateM::Predicated,
        Fate::Dropped => FateM::Dropped,
        Fate::Falsified => FateM::Falsified,
    }
}

/// The model of a machine `Grade`.
pub open spec fn grade_m(g: Grade) -> GradeM {
    GradeM {
        q: fate_m(g.q),
        b: fate_m(g.b),
        c: fate_m(g.c),
        r: fate_m(g.r),
        bond: g.bond,
        merge: g.merge,
    }
}

// ───────────────────── derived equality ─────────────────────
// `fate_le`, `bond_le` and `merge_le` compare with `==`, which is the derived
// `PartialEq::eq`. These impls state what that call returns: structural equality.
// Verus checks each derived `eq` body against the spec given here.

impl vstd::std_specs::cmp::PartialEqSpecImpl for Delta {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Delta) -> bool {
        *self == *other
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Fate {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Fate) -> bool {
        *self == *other
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Bond {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Bond) -> bool {
        *self == *other
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Merge {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Merge) -> bool {
        *self == *other
    }
}

// ───────────────────── 2. transcriptions of the Rust code ─────────────────────

/// First component of `dkey`.
pub open spec fn dtag(d: DeltaM) -> int {
    match d {
        DeltaM::Q(_) => 0,
        DeltaM::Inf => 1,
        DeltaM::Top => 2,
    }
}

/// Second component of `dkey`.
pub open spec fn dval(d: DeltaM) -> int {
    match d {
        DeltaM::Q(n) => n,
        DeltaM::Inf => 0,
        DeltaM::Top => 0,
    }
}

/// The Rust delta order used inside `fate_le`: `a` retains at most as much as `b`
/// iff `dkey(a) >= dkey(b)` lexicographically.
pub open spec fn dle_m(a: DeltaM, b: DeltaM) -> bool {
    dtag(a) > dtag(b) || (dtag(a) == dtag(b) && dval(a) >= dval(b))
}

/// A finite loss the machine carrier can hold: an integer in the `i64` range.
pub open spec fn in_i64(n: int) -> bool {
    i64::MIN <= n <= i64::MAX
}

/// `dadd`, as shipped: SATURATING. A finite sum outside the `i64` range is `Inf`.
pub open spec fn dadd_m(a: DeltaM, b: DeltaM) -> DeltaM {
    match a {
        DeltaM::Top => DeltaM::Top,
        DeltaM::Inf => match b {
            DeltaM::Top => DeltaM::Top,
            _ => DeltaM::Inf,
        },
        DeltaM::Q(x) => match b {
            DeltaM::Top => DeltaM::Top,
            DeltaM::Inf => DeltaM::Inf,
            DeltaM::Q(y) => if in_i64(x + y) {
                DeltaM::Q(x + y)
            } else {
                DeltaM::Inf
            },
        },
    }
}

/// EXACT addition on the specification carrier ℕ ∪ {∞, ⊤} (`spec/calculus.adoc`
/// §3, the Idris2 reference `Trope.Fidelity`). No program computes this: it is
/// the reference that the saturation lemmas compare `dadd_m` against.
pub open spec fn dadd_x(a: DeltaM, b: DeltaM) -> DeltaM {
    match a {
        DeltaM::Top => DeltaM::Top,
        DeltaM::Inf => match b {
            DeltaM::Top => DeltaM::Top,
            _ => DeltaM::Inf,
        },
        DeltaM::Q(x) => match b {
            DeltaM::Top => DeltaM::Top,
            DeltaM::Inf => DeltaM::Inf,
            DeltaM::Q(y) => DeltaM::Q(x + y),
        },
    }
}

/// The saturation map from the specification carrier onto the machine carrier:
/// every finite loss outside the `i64` range goes to `Inf`.
pub open spec fn dsat(d: DeltaM) -> DeltaM {
    match d {
        DeltaM::Q(n) => if in_i64(n) {
            DeltaM::Q(n)
        } else {
            DeltaM::Inf
        },
        DeltaM::Inf => DeltaM::Inf,
        DeltaM::Top => DeltaM::Top,
    }
}

/// A non-negative loss (the decoder admits only `n >= 0`).
pub open spec fn nonneg_d(d: DeltaM) -> bool {
    match d {
        DeltaM::Q(n) => n >= 0,
        _ => true,
    }
}

/// A loss the machine carrier holds exactly: `Inf`, `Top`, or a finite loss in range.
pub open spec fn repr_d(d: DeltaM) -> bool {
    match d {
        DeltaM::Q(n) => in_i64(n),
        _ => true,
    }
}

/// `fate_le`, clause by clause.
pub open spec fn fate_le_m(lo: FateM, hi: FateM) -> bool {
    if lo == hi {
        true
    } else if lo == FateM::Falsified || hi == FateM::Falsified {
        false
    } else if hi == FateM::Present {
        true
    } else if lo == FateM::Present {
        false
    } else {
        match lo {
            FateM::Atten(a) => match hi {
                FateM::Atten(b) => dle_m(a, b),
                _ => false,
            },
            FateM::Predicated => match hi {
                FateM::Atten(_) => true,
                _ => false,
            },
            FateM::Dropped => match hi {
                FateM::Atten(_) => true,
                FateM::Predicated => true,
                _ => false,
            },
            _ => false,
        }
    }
}

/// `fate_compose`, clause by clause (A1: the lie survives the drop).
pub open spec fn fate_compose_m(a: FateM, b: FateM) -> FateM {
    match a {
        FateM::Falsified => FateM::Falsified,
        FateM::Present => b,
        FateM::Dropped => match b {
            FateM::Falsified => FateM::Falsified,
            _ => FateM::Dropped,
        },
        FateM::Predicated => match b {
            FateM::Falsified => FateM::Falsified,
            FateM::Dropped => FateM::Dropped,
            _ => FateM::Predicated,
        },
        FateM::Atten(d1) => match b {
            FateM::Falsified => FateM::Falsified,
            FateM::Dropped => FateM::Dropped,
            FateM::Present => FateM::Atten(d1),
            FateM::Atten(d2) => FateM::Atten(dadd_m(d1, d2)),
            FateM::Predicated => FateM::Predicated,
        },
    }
}

/// `fate_meet`: the smaller of two comparable fates, else `Dropped`.
pub open spec fn fate_meet_m(a: FateM, b: FateM) -> FateM {
    if fate_le_m(a, b) {
        a
    } else if fate_le_m(b, a) {
        b
    } else {
        FateM::Dropped
    }
}

/// `bond_rank`.
pub open spec fn brank(b: Bond) -> int {
    match b {
        Bond::Intact => 3,
        Bond::Withheld => 2,
        Bond::Severed => 1,
        Bond::Misbound => 0,
    }
}

/// `bond_le`.
pub open spec fn bond_le_m(lo: Bond, hi: Bond) -> bool {
    if lo == Bond::Misbound || hi == Bond::Misbound {
        lo == hi
    } else {
        brank(lo) <= brank(hi)
    }
}

/// `bond_compose` (and `bond_meet`, which is the same function).
pub open spec fn bond_compose_m(a: Bond, b: Bond) -> Bond {
    if a == Bond::Misbound || b == Bond::Misbound {
        Bond::Misbound
    } else if brank(a) <= brank(b) {
        a
    } else {
        b
    }
}

/// `merge_rank`.
pub open spec fn mrank(m: Merge) -> int {
    match m {
        Merge::Single => 3,
        Merge::Fused => 2,
        Merge::Conflated => 1,
    }
}

/// `merge_le`.
pub open spec fn merge_le_m(lo: Merge, hi: Merge) -> bool {
    if lo == Merge::Conflated || hi == Merge::Conflated {
        lo == hi
    } else {
        mrank(lo) <= mrank(hi)
    }
}

/// `merge_compose` (and `merge_meet`).
pub open spec fn merge_compose_m(a: Merge, b: Merge) -> Merge {
    if a == Merge::Conflated || b == Merge::Conflated {
        Merge::Conflated
    } else if mrank(a) <= mrank(b) {
        a
    } else {
        b
    }
}

/// `epsilon()`.
pub open spec fn eps_m() -> GradeM {
    GradeM {
        q: FateM::Present,
        b: FateM::Present,
        c: FateM::Present,
        r: FateM::Present,
        bond: Bond::Intact,
        merge: Merge::Single,
    }
}

/// `grade_compose`.
pub open spec fn grade_compose_m(a: GradeM, b: GradeM) -> GradeM {
    GradeM {
        q: fate_compose_m(a.q, b.q),
        b: fate_compose_m(a.b, b.b),
        c: fate_compose_m(a.c, b.c),
        r: fate_compose_m(a.r, b.r),
        bond: bond_compose_m(a.bond, b.bond),
        merge: merge_compose_m(a.merge, b.merge),
    }
}

/// `grade_meet`.
pub open spec fn grade_meet_m(a: GradeM, b: GradeM) -> GradeM {
    GradeM {
        q: fate_meet_m(a.q, b.q),
        b: fate_meet_m(a.b, b.b),
        c: fate_meet_m(a.c, b.c),
        r: fate_meet_m(a.r, b.r),
        bond: bond_compose_m(a.bond, b.bond),
        merge: merge_compose_m(a.merge, b.merge),
    }
}

/// `grade_le`: the componentwise product order.
pub open spec fn grade_le_m(lo: GradeM, hi: GradeM) -> bool {
    fate_le_m(lo.q, hi.q) && fate_le_m(lo.b, hi.b) && fate_le_m(lo.c, hi.c) && fate_le_m(lo.r, hi.r)
        && bond_le_m(lo.bond, hi.bond) && merge_le_m(lo.merge, hi.merge)
}

/// One optional floor coordinate: absent imposes nothing.
pub open spec fn opt_fate_le(fl: Option<Fate>, g: FateM) -> bool {
    match fl {
        None => true,
        Some(d) => fate_le_m(fate_m(d), g),
    }
}

/// The floor order checked by `violations`: every coordinate the floor sets is met.
pub open spec fn floor_le_m(fl: Floor, g: GradeM) -> bool {
    opt_fate_le(fl.q, g.q) && opt_fate_le(fl.b, g.b) && opt_fate_le(fl.c, g.c) && opt_fate_le(
        fl.r,
        g.r,
    ) && match fl.bond {
        None => true,
        Some(d) => bond_le_m(d, g.bond),
    } && match fl.merge {
        None => true,
        Some(d) => merge_le_m(d, g.merge),
    }
}

/// Finite losses are non-negative (the decoder admits only `n >= 0`).
pub open spec fn nonneg_f(f: FateM) -> bool {
    match f {
        FateM::Atten(d) => nonneg_d(d),
        _ => true,
    }
}

/// Non-negative losses on every fate coordinate.
pub open spec fn nonneg_g(g: GradeM) -> bool {
    nonneg_f(g.q) && nonneg_f(g.b) && nonneg_f(g.c) && nonneg_f(g.r)
}

// ───────────────────────────────── 3. laws ─────────────────────────────────
// Each lemma is a proof function whose contract is the law. Bodies are empty
// unless a case split is needed to guide the solver.

// L1 associativity, under non-negative losses.
// (Non-negativity is needed once addition saturates: (MAX + 1) + (-1) = Inf, but
// MAX + (1 + (-1)) = MAX. On non-negative losses a partial sum leaves the range
// only if the total does, so both groupings saturate together. Control c09 plants
// the unrestricted law and must be refused.)
pub proof fn l1_dadd_assoc(a: DeltaM, b: DeltaM, c: DeltaM)
    requires
        nonneg_d(a) && nonneg_d(b) && nonneg_d(c),
    ensures
        dadd_m(dadd_m(a, b), c) == dadd_m(a, dadd_m(b, c)),
{
}

pub proof fn l1_fate_assoc(a: FateM, b: FateM, c: FateM)
    requires
        nonneg_f(a) && nonneg_f(b) && nonneg_f(c),
    ensures
        fate_compose_m(fate_compose_m(a, b), c) == fate_compose_m(a, fate_compose_m(b, c)),
{
    match (a, b, c) {
        (FateM::Atten(x), FateM::Atten(y), FateM::Atten(z)) => l1_dadd_assoc(x, y, z),
        _ => (),
    }
}

pub proof fn l1_bond_assoc(a: Bond, b: Bond, c: Bond)
    ensures
        bond_compose_m(bond_compose_m(a, b), c) == bond_compose_m(a, bond_compose_m(b, c)),
{
}

pub proof fn l1_merge_assoc(a: Merge, b: Merge, c: Merge)
    ensures
        merge_compose_m(merge_compose_m(a, b), c) == merge_compose_m(a, merge_compose_m(b, c)),
{
}

pub proof fn l1_grade_assoc(a: GradeM, b: GradeM, c: GradeM)
    requires
        nonneg_g(a) && nonneg_g(b) && nonneg_g(c),
    ensures
        grade_compose_m(grade_compose_m(a, b), c) == grade_compose_m(a, grade_compose_m(b, c)),
{
    l1_fate_assoc(a.q, b.q, c.q);
    l1_fate_assoc(a.b, b.b, c.b);
    l1_fate_assoc(a.c, b.c, c.c);
    l1_fate_assoc(a.r, b.r, c.r);
    l1_bond_assoc(a.bond, b.bond, c.bond);
    l1_merge_assoc(a.merge, b.merge, c.merge);
}

// L4 monotonicity of the shipped (saturating) addition in the retention order,
// on both sides, under non-negative losses. (With negative losses it is false:
// MIN + (-1) saturates to Inf while (MIN + 1) + (-1) = MIN stays finite.)
pub proof fn l4_dadd_mono(a: DeltaM, b: DeltaM, c: DeltaM)
    requires
        nonneg_d(a) && nonneg_d(b) && nonneg_d(c),
        dle_m(a, b),
    ensures
        dle_m(dadd_m(a, c), dadd_m(b, c)),
        dle_m(dadd_m(c, a), dadd_m(c, b)),
{
}

// ───────────────────────────── saturation ─────────────────────────────

/// Saturation is the identity on machine values.
pub proof fn sat_id(d: DeltaM)
    requires
        repr_d(d),
    ensures
        dsat(d) == d,
{
}

/// Saturation is a homomorphism: saturating the exact sum is the shipped sum of
/// the saturated operands.
pub proof fn sat_hom(a: DeltaM, b: DeltaM)
    requires
        nonneg_d(a) && nonneg_d(b),
    ensures
        dsat(dadd_x(a, b)) == dadd_m(dsat(a), dsat(b)),
{
}

/// On machine values the shipped sum is the saturation of the exact sum.
pub proof fn sat_dadd(a: DeltaM, b: DeltaM)
    requires
        nonneg_d(a) && nonneg_d(b) && repr_d(a) && repr_d(b),
    ensures
        dadd_m(a, b) == dsat(dadd_x(a, b)),
{
}

/// Saturation is monotone in the retention order.
pub proof fn sat_mono(a: DeltaM, b: DeltaM)
    requires
        nonneg_d(a) && nonneg_d(b),
        dle_m(a, b),
    ensures
        dle_m(dsat(a), dsat(b)),
{
}

/// Saturation never over-retains: the saturated loss is at least the exact loss.
pub proof fn sat_sound(g: DeltaM)
    requires
        nonneg_d(g),
    ensures
        dle_m(dsat(g), g),
{
}

/// A floor the machine can hold is met by the saturated loss iff it is met by
/// the exact loss.
pub proof fn sat_floor(t: DeltaM, g: DeltaM)
    requires
        nonneg_d(g) && repr_d(t),
    ensures
        dle_m(t, dsat(g)) == dle_m(t, g),
{
}

/// `dsat` lifted to fates.
pub open spec fn fsat(f: FateM) -> FateM {
    match f {
        FateM::Atten(d) => FateM::Atten(dsat(d)),
        FateM::Present => FateM::Present,
        FateM::Predicated => FateM::Predicated,
        FateM::Dropped => FateM::Dropped,
        FateM::Falsified => FateM::Falsified,
    }
}

/// A fate the machine carrier holds exactly.
pub open spec fn repr_f(f: FateM) -> bool {
    match f {
        FateM::Atten(d) => repr_d(d),
        _ => true,
    }
}

/// The specification's `▷` on fates: `fate_compose_m` with EXACT loss addition.
/// The two differ only where two attenuations meet, the one clause that adds.
pub open spec fn fate_compose_x(a: FateM, b: FateM) -> FateM {
    match a {
        FateM::Atten(d1) => match b {
            FateM::Atten(d2) => FateM::Atten(dadd_x(d1, d2)),
            _ => fate_compose_m(a, b),
        },
        _ => fate_compose_m(a, b),
    }
}

/// Composition commutes with saturation.
pub proof fn sat_fate_hom(a: FateM, b: FateM)
    requires
        nonneg_f(a) && nonneg_f(b),
    ensures
        fsat(fate_compose_x(a, b)) == fate_compose_m(fsat(a), fsat(b)),
{
    match (a, b) {
        (FateM::Atten(x), FateM::Atten(y)) => sat_hom(x, y),
        _ => (),
    }
}

/// A floor the machine can hold is met by the saturated fate iff it is met by
/// the exact fate.
pub proof fn sat_fate_floor(t: FateM, g: FateM)
    requires
        nonneg_f(g) && repr_f(t),
    ensures
        fate_le_m(t, fsat(g)) == fate_le_m(t, g),
{
    match (t, g) {
        (FateM::Atten(x), FateM::Atten(y)) => sat_floor(x, y),
        _ => (),
    }
}

/// `fsat` lifted to grades. Bond and merge carry no numbers.
pub open spec fn gsat(g: GradeM) -> GradeM {
    GradeM {
        q: fsat(g.q),
        b: fsat(g.b),
        c: fsat(g.c),
        r: fsat(g.r),
        bond: g.bond,
        merge: g.merge,
    }
}

/// `grade_compose_m` with exact loss addition.
pub open spec fn grade_compose_x(a: GradeM, b: GradeM) -> GradeM {
    GradeM {
        q: fate_compose_x(a.q, b.q),
        b: fate_compose_x(a.b, b.b),
        c: fate_compose_x(a.c, b.c),
        r: fate_compose_x(a.r, b.r),
        bond: bond_compose_m(a.bond, b.bond),
        merge: merge_compose_m(a.merge, b.merge),
    }
}

/// Grade composition commutes with saturation.
pub proof fn sat_grade_hom(a: GradeM, b: GradeM)
    requires
        nonneg_g(a) && nonneg_g(b),
    ensures
        gsat(grade_compose_x(a, b)) == grade_compose_m(gsat(a), gsat(b)),
{
    sat_fate_hom(a.q, b.q);
    sat_fate_hom(a.b, b.b);
    sat_fate_hom(a.c, b.c);
    sat_fate_hom(a.r, b.r);
}

/// Meet commutes with saturation.
pub proof fn sat_fate_meet(a: FateM, b: FateM)
    requires
        nonneg_f(a) && nonneg_f(b),
    ensures
        fsat(fate_meet_m(a, b)) == fate_meet_m(fsat(a), fsat(b)),
{
}

/// Grade meet commutes with saturation.
pub proof fn sat_grade_meet(a: GradeM, b: GradeM)
    requires
        nonneg_g(a) && nonneg_g(b),
    ensures
        gsat(grade_meet_m(a, b)) == grade_meet_m(gsat(a), gsat(b)),
{
    sat_fate_meet(a.q, b.q);
    sat_fate_meet(a.b, b.b);
    sat_fate_meet(a.c, b.c);
    sat_fate_meet(a.r, b.r);
}

/// Every fate coordinate a floor sets is one the machine carrier holds. A floor
/// is a program value, so this is true of every `Floor`; it is stated, and
/// proved in `floor_is_repr`, rather than left to the solver.
pub open spec fn repr_opt(fl: Option<Fate>) -> bool {
    match fl {
        None => true,
        Some(d) => repr_f(fate_m(d)),
    }
}

/// A machine fate is representable: its finite loss is an `i64`.
pub proof fn floor_is_repr(fl: Option<Fate>)
    ensures
        repr_opt(fl),
{
}

/// Verdict preservation: a floor is met by the saturated grade iff it is met by
/// the exact grade.
pub proof fn sat_verdict(fl: Floor, g: GradeM)
    requires
        nonneg_g(g),
    ensures
        floor_le_m(fl, gsat(g)) == floor_le_m(fl, g),
{
    floor_is_repr(fl.q);
    floor_is_repr(fl.b);
    floor_is_repr(fl.c);
    floor_is_repr(fl.r);
    match fl.q {
        Some(d) => sat_fate_floor(fate_m(d), g.q),
        None => (),
    }
    match fl.b {
        Some(d) => sat_fate_floor(fate_m(d), g.b),
        None => (),
    }
    match fl.c {
        Some(d) => sat_fate_floor(fate_m(d), g.c),
        None => (),
    }
    match fl.r {
        Some(d) => sat_fate_floor(fate_m(d), g.r),
        None => (),
    }
}

} // verus!
