// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// PLANTED FALSE CLAIM. "dadd is exact on every pair of finite losses." False
// since dadd saturates: Q(i64::MAX) + Q(1) is Inf, not Q(i64::MAX + 1).
// run.sh requires Verus to refuse this file. See ../README.adoc.
#![allow(dead_code, unused_imports)]
#[path = "../../../src/rust/src/lib.rs"]
mod shipped;
use shipped::verus_model::*;
use shipped::*;
use vstd::prelude::*;

verus! {

pub fn c02(a: &Delta, b: &Delta) -> (r: Delta)
    ensures
        delta_m(r) == dadd_x(delta_m(*a), delta_m(*b)),
{
    dadd(a, b)
}

} // verus!
