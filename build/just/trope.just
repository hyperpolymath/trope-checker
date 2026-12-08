# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# Trope-particularity verification recipes (Idris2 through-and-through; no Python).
# Imported by the root Justfile via  import? "build/just/trope.just"

# Run everything: typecheck the verified core, build the checker, run conformance.
check: trope-proofs trope-build trope-conformance

# Typecheck the verified core (the proofs) — no axioms — and the ABI seam.
trope-proofs:
    cd verification/proofs/idris2 && idris2 --typecheck trope.ipkg
    idris2 --typecheck abi.ipkg

# Install the verified core as a package, then build the executable checker.
trope-build:
    idris2 --install verification/proofs/idris2/trope.ipkg
    cd src/idris2 && idris2 --build tropecheck.ipkg

# Machine conformance suite: IR -> verdict (+ witness) and schema-invalid rejection.
trope-conformance:
    bash tests/conformance/run.sh

# Convenience: run the checker on one IR document.
tropecheck ir:
    src/idris2/build/exec/tropecheck {{ir}}

# Build the Rust fast-core and validate it against the SAME conformance corpus
# (cross-checks it agrees with the Idris2 reference). Dep-free; builds offline.
trope-rust:
    cd src/rust && cargo fmt --all --check && cargo clippy --locked --all-targets -- -D warnings -D clippy::pedantic && cargo test --locked && cargo build --locked --release
    TROPECHECK_BIN=src/rust/target/release/tropecheck-rs bash tests/conformance/run.sh

# Exit 3 means Creusot is not installed: OPEN, nothing proved. Pins: verification/creusot/PINS.
# Creusot proofs of the Rust fast core, with planted controls and mutants
creusot:
    bash verification/creusot/run.sh

# Exit 3 means Verus is not installed: OPEN, nothing checked. Pins: verification/verus/PINS.
# Verus proofs of the Rust fast core, with planted controls and mutants
verus:
    bash verification/verus/run.sh
