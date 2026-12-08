// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// PLANTED FALSE CLAIM. L1 for saturating addition with no non-negativity
// precondition. False: (MAX + 1) + (-1) = Inf, but MAX + (1 + (-1)) = MAX.
// run.sh requires Verus to refuse this file. See ../README.adoc.
#![allow(dead_code, unused_imports)]
#[path = "../../../src/rust/src/lib.rs"]
mod shipped;
use shipped::verus_model::*;
use shipped::*;
use vstd::prelude::*;

verus! {

pub proof fn c09(a: DeltaM, b: DeltaM, c: DeltaM)
    ensures
        dadd_m(dadd_m(a, b), c) == dadd_m(a, dadd_m(b, c)),
{
}

} // verus!
