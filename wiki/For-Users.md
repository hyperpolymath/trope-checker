<!-- berrywiki
id: 0195c2b0-7a3e-8000-8000-000000000010
parent: 0195c2b0-7a3e-8000-8000-000000000001
position: 1
kind: page
tags:
  - users
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For users

## Running the checker

Give either checker one Trope IR file. It prints the verdict on one line. For an insufficient graph it also prints the witness edge and the coordinate, for example `p-insufficient witness=e_att1 coord=fate.quality`. The exit code is 0 for sufficient, 1 for insufficient and 2 for a document that is not valid IR.

## Numbers in the IR

A loss is a non-negative integer, or `"inf"` (all fidelity lost), or `"top"` (unknown). Integers must fit the signed 64-bit range, so the largest is 9223372036854775807. A larger integer is rejected at parse with exit code 2, by both checkers.

Many JSON tools read numbers as IEEE doubles and cannot tell 2^63 from 2^63-1. Do not rely on a JavaScript schema validator to enforce the bound. The checkers enforce it.

## Very large losses

Losses along a path are added. If a sum passes the 64-bit range, the Rust core treats it as `inf`. This gives the same verdict as exact addition for every floor you can write in the IR. It can never make a graph look better than it is.

Before 8 December 2026 the Rust core wrapped on such a sum and could wrongly answer `p-sufficient`. If you pin an older commit of this checker, move the pin.
