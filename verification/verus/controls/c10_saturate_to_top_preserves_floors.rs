// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// PLANTED FALSE CLAIM. "Saturating to Top preserves every verdict." False: a
// finite loss above i64::MAX meets the floor Inf, and Top does not. This is why
// dadd saturates to Inf (verus_model.rs, `sat_floor`).
// run.sh requires Verus to refuse this file. See ../README.adoc.
#![allow(dead_code, unused_imports)]
#[path = "../../../src/rust/src/lib.rs"]
mod shipped;
use shipped::verus_model::*;
use shipped::*;
use vstd::prelude::*;

verus! {

/// Saturation to `Top` instead of `Inf` (the rejected design).
pub open spec fn dsat_top(d: DeltaM) -> DeltaM {
    match d {
        DeltaM::Q(n) => if in_i64(n) {
            DeltaM::Q(n)
        } else {
            DeltaM::Top
        },
        DeltaM::Inf => DeltaM::Inf,
        DeltaM::Top => DeltaM::Top,
    }
}

pub proof fn c10(t: DeltaM, g: DeltaM)
    requires
        nonneg_d(g) && repr_d(t),
    ensures
        dle_m(t, dsat_top(g)) == dle_m(t, g),
{
}

} // verus!
