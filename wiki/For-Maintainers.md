<!-- berrywiki
id: 0195c2b0-7a3e-8000-8000-000000000020
parent: 0195c2b0-7a3e-8000-8000-000000000001
position: 2
kind: page
tags:
  - maintainers
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For maintainers

## Gates

| Gate | Command | Workflow |
|---|---|---|
| Verified core, reference build, conformance | `just check` | `trope-check.yml` |
| Rust core against the same corpus | `just trope-rust` | `trope-check.yml` |
| Creusot proofs, planted controls, mutants | `just creusot` | `creusot.yml` |
| Verus proofs, planted controls, mutants | `just verus` | `verus.yml` |
| Agda, Rocq and Lean legs | see `proofs.yml` | `proofs.yml` |

The Creusot and Verus gates need their pinned toolchains. Install them with `verification/creusot/install.sh` and `verification/verus/install.sh`. A missing toolchain is a red gate, never a pass.

## The actions lock file

Every workflow needs an entry in `.github/workflows/actions.lock`. A workflow with no entry ends in `startup_failure` before any job starts, and that run cannot be retried. Regenerate the lock with `gh actions-lock` after adding a workflow or after a dependency bump. On 7 December 2026 the lock lost its `creusot.yml` entry and no pull request was checked by Creusot until it was restored.

## Known CI fault

The Hypatia scanner in `fork-governance.yml` has ended in a segmentation fault since the Verus files were added (8 December 2026). It reports no result. The fault is in the scanner.

## Downstream

vocarium and hermeneia pin this checker by commit. After a soundness fix lands, move their pins.
