<!-- berrywiki
id: 0195c2b0-7a3e-8000-8000-000000000030
parent: 0195c2b0-7a3e-8000-8000-000000000001
position: 3
kind: page
tags:
  - developers
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For developers

## Where things are

| Path | Holds |
|---|---|
| `spec/calculus.adoc` | the normative calculus |
| `schemas/trope-ir.schema.json` | the IR schema |
| `src/idris2/` | the reference checker |
| `verification/proofs/idris2/` | the verified Idris2 core |
| `src/rust/src/lib.rs` | the Rust fast core |
| `src/rust/src/creusot_spec.rs`, `verus_model.rs` | the models the Rust code is proved against |
| `tests/conformance/` | fixtures, `cases.json`, `run.sh` |

## Rules for changing the Rust core

- Never add two losses with `+`. Use `dadd`, which calls `checked_add` and returns `Inf` on overflow.
- A contract on a function is only worth what its callers discharge. `acc` and `check` are outside both verifiers, so a precondition on something they call proves nothing about the shipped checker. Prefer total functions.
- If you change a function in the proof scope, change its model in both `creusot_spec.rs` and `verus_model.rs`, and add or re-anchor a mutant for it.

## Rules for changing the Idris2 core

Compare naturals with `lteN` (or `compareNat`), not `Data.Nat.lte`. `lte` runs once per unit and does not finish near 2^63.

## Adding a conformance case

Add the fixture under `tests/conformance/fixtures/`, add the expected verdict and witness to `cases.json`, and run the corpus on both binaries. A document the schema cannot reject but the checkers must (an out-of-range integer) goes in `range-invalid/`.
