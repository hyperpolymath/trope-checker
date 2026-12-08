<!-- berrywiki
id: 0195c2b0-7a3e-8000-8000-000000000050
parent: 0195c2b0-7a3e-8000-8000-000000000001
position: 5
kind: page
tags:
  - status
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Status and open items

As of 8 December 2026. `docs/status/PROOF-STATUS.adoc` and `docs/status/ROADMAP.adoc` are the record.

- Phase: alpha.
- The Rust core's loss addition saturates and cannot wrap. Checked by Creusot and by Verus on their stated scopes, with CI runs on 8 December 2026.
- Open: `acc`, `check`, the decoder and the parser are outside both verifiers.
- Open: the IR integer bound (2^63-1) is above the I-JSON interoperable range.
- Open problems of the calculus: `spec/calculus.adoc` §10.
- Handover note for the overflow fix: `docs/handover/2026-12-08-dadd-overflow-fix.adoc`.
