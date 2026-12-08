<!-- berrywiki
id: 0195c2b0-7a3e-8000-8000-000000000040
parent: 0195c2b0-7a3e-8000-8000-000000000001
position: 4
kind: page
tags:
  - theorists
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For theorists

The record is `docs/status/PROOF-STATUS.adoc`. This page is a guide to it.

## Which checker proves what

| Subject | Checker |
|---|---|
| Theory (Theorem B, the order, the laws) | Agda, rechecked in Rocq and Lean |
| The executable core | Idris2 |
| The Rust fast core | Creusot (Pearlite contracts) and Verus |

Creusot and Verus are not two independent witnesses. Both check the same source against models written by one hand, and both end in SMT solvers. They are engineering proofs and carry no PWG grade.

## The machine carrier

The calculus works over ℕ ∪ {∞, ⊤}. The Rust core holds finite losses in `i64`. The saturation map σ sends a finite loss above 2^63-1 to ∞ and fixes everything else. On non-negative losses σ is a homomorphism for loss addition and for fate and grade composition and meet. It is monotone. It preserves the comparison with every floor the machine can hold. So the shipped verdict for one operation is the exact verdict.

Saturating to ⊤ is also sound, and it gives a different verdict from exact addition when the floor is `Atten(∞)`. A planted control keeps that counterexample live.

L1 (associativity) holds on non-negative losses only: (MAX + 1) + (-1) = ∞ and MAX + (1 + (-1)) = MAX.

## What is not proved

- That the fold over a producer graph in `acc` computes σ of the exact grade. The lemmas are per operation.
- Anything about `check`, the decoder or the JSON parser. They have no contract under either verifier.
- The Idris2 reference assumes the pinned compiler runs `compareNat` as one integer comparison. This is an assumption about cost, not about the answer.
