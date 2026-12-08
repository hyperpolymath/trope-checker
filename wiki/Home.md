<!-- berrywiki
id: 0195c2b0-7a3e-8000-8000-000000000001
parent: null
position: 0
kind: page
tags:
  - index
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# trope-checker

trope-checker decides whether a producer graph keeps enough of a trope's meaning. It reads a Trope IR document (JSON) and answers `p-sufficient` or `p-insufficient`, naming the edge and coordinate that fall short.

There are two checkers. The Idris2 checker is the reference and reuses the verified core. The Rust fast core is a second, dependency-free checker. Both must give the same verdict and witness on every conformance case.

| Section | Read it if you want to… |
|---|---|
| [[For-Users]] | run the checker and read its answer |
| [[For-Maintainers]] | run the gates, read CI, and release |
| [[For-Developers]] | change the Rust or Idris2 code and add tests |
| [[For-Theorists]] | see what is proved, by which checker, and what is open |

[[Status-And-Open-Items]] serves every section.
