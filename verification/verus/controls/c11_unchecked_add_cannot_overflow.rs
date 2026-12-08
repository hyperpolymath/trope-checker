// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// PLANTED FALSE CLAIM. "Adding two i64 losses with `+` needs no overflow
// argument." False: i64::MAX + 1 overflows. Verus checks every machine `+` for
// overflow, so it must refuse this function. This is the live control for
// "dadd never wraps": the same check is what passes on the shipped `checked_add`.
// run.sh requires Verus to refuse this file. See ../README.adoc.
#![allow(dead_code, unused_imports)]
#[path = "../../../src/rust/src/lib.rs"]
mod shipped;
use shipped::verus_model::*;
use shipped::*;
use vstd::prelude::*;

verus! {

pub fn c11(x: i64, y: i64) -> i64 {
    x + y
}

} // verus!
