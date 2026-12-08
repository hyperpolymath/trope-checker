// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// One test per planted control in ../controls, named by the control's file. Each
// test PASSES on the shipped code exactly when that control's claim is FALSE, by
// running a concrete counterexample. run.sh requires every test here to pass; a
// witness that does not hold makes the Verus gate red.
use tropecheck_rs::{dadd, fate_compose, fate_le, Delta, Fate};

/// c00 claims `ensures false`: false for every input, nothing to run.
#[test]
fn c00_false() {
    let claim = false;
    assert!(!claim);
}

/// c01 claims compose(Dropped, Falsified) = Dropped. A1: it is Falsified.
#[test]
fn c01_pre_a1_drop_absorbs_lie() {
    let r = fate_compose(&Fate::Dropped, &Fate::Falsified);
    assert!(r == Fate::Falsified);
    assert!(r != Fate::Dropped);
}

/// c02 claims dadd is exact on finite losses. Q(i64::MAX) + Q(1) saturates to Inf;
/// it is neither the exact sum (not an i64) nor the wrapped one (i64::MIN).
#[test]
fn c02_dadd_never_saturates() {
    let r = dadd(&Delta::Q(i64::MAX), &Delta::Q(1));
    assert!(r == Delta::Inf);
    assert!(r != Delta::Q(i64::MIN));
}

/// c09 claims L1 for saturating addition on all integers. With a negative loss:
/// (MAX + 1) + (-1) = Inf, but MAX + (1 + (-1)) = MAX.
#[test]
fn c09_l1_dadd_without_nonneg() {
    let (a, b, c) = (Delta::Q(i64::MAX), Delta::Q(1), Delta::Q(-1));
    let left = dadd(&dadd(&a, &b), &c);
    let right = dadd(&a, &dadd(&b, &c));
    assert!(left == Delta::Inf);
    assert!(right == Delta::Q(i64::MAX));
}

/// c10 claims saturating to Top would preserve verdicts. The floor Atten(Inf) is
/// met by the shipped (Inf-saturated) loss, as it is by the true finite sum, and
/// is NOT met by Atten(Top).
#[test]
fn c10_saturate_to_top_preserves_floors() {
    let floor = Fate::Atten(Delta::Inf);
    let shipped = fate_compose(&Fate::Atten(Delta::Q(i64::MAX)), &Fate::Atten(Delta::Q(1)));
    assert!(shipped == Fate::Atten(Delta::Inf));
    assert!(fate_le(&floor, &shipped));
    assert!(!fate_le(&floor, &Fate::Atten(Delta::Top)));
}

/// c11 claims `x + y` on i64 cannot overflow. i64::MAX + 1 has no i64 value:
/// the checked sum is None and the wrapped one changes sign.
#[test]
fn c11_unchecked_add_cannot_overflow() {
    assert!(i64::MAX.checked_add(1).is_none());
    assert!(i64::MAX.wrapping_add(1) == i64::MIN);
}
