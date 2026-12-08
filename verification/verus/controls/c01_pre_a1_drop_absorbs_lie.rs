// SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
// PLANTED FALSE CLAIM. The pre-A1 law "the drop swallows the lie". Ratified A1
// says the lie survives: compose(Dropped, Falsified) = Falsified.
// run.sh requires Verus to refuse this file. See ../README.adoc.
#![allow(dead_code, unused_imports)]
#[path = "../../../src/rust/src/lib.rs"]
mod shipped;
use shipped::verus_model::*;
use shipped::*;
use vstd::prelude::*;

verus! {

pub fn c01() -> (r: Fate)
    ensures
        fate_m(r) == FateM::Dropped,
{
    fate_compose(&Fate::Dropped, &Fate::Falsified)
}

} // verus!
