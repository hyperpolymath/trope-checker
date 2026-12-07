#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# RSR Standard Aspect Test Template
#
# Aspect tests validate cross-cutting architectural invariants that span
# the entire codebase. These are NOT functional tests — they verify that
# coding standards, safety rules, and structural contracts hold.
#
# Usage:
#   bash tests/aspect_tests.sh
#   just aspect
#
# Standard aspects (enable what applies to your project):
#   1. SPDX compliance — all source files have license headers
#   2. Dangerous patterns — no believe_me, assert_total, sorry, unsafeCoerce, etc.
#   3. ABI/FFI contract — declarations match exports
#   4. Thread safety — mutex in FFI modules
#   5. Error handling — no panic/unreachable in production paths

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$PROJECT_DIR"

PASS=0
FAIL=0
WARN=0

green() { printf '\033[32m%s\033[0m\n' "$*"; }
red()   { printf '\033[31m%s\033[0m\n' "$*"; }
yellow(){ printf '\033[33m%s\033[0m\n' "$*"; }
bold()  { printf '\033[1m%s\033[0m\n' "$*"; }

pass() { green "  PASS: $1"; PASS=$((PASS + 1)); }
fail() { red "  FAIL: $1"; FAIL=$((FAIL + 1)); }
warn() { yellow "  WARN: $1"; WARN=$((WARN + 1)); }

echo "═══════════════════════════════════════════════════════════════"
echo "  TROPE_CHECKER — Aspect Tests (Cross-Cutting Concerns)"
echo "═══════════════════════════════════════════════════════════════"
echo ""

# ═══════════════════════════════════════════════════════════════════════
# Aspect 1: SPDX License Headers
# ═══════════════════════════════════════════════════════════════════════
bold "Aspect 1: SPDX license headers"

MISSING_SPDX=0
while IFS= read -r -d '' f; do
    if ! head -5 "$f" | grep -q "SPDX-License-Identifier"; then
        warn "Missing SPDX header: $f"
        MISSING_SPDX=$((MISSING_SPDX + 1))
    fi
done < <(find src/ -type f \( -name "*.rs" -o -name "*.zig" -o -name "*.res" -o -name "*.ex" -o -name "*.exs" -o -name "*.gleam" -o -name "*.idr" -o -name "*.sh" \) -print0 2>/dev/null)

if [ "$MISSING_SPDX" -eq 0 ]; then
    pass "All source files have SPDX headers"
else
    fail "$MISSING_SPDX files missing SPDX headers"
fi

# ═══════════════════════════════════════════════════════════════════════
# Aspect 2: Dangerous Patterns (BANNED)
# ═══════════════════════════════════════════════════════════════════════
bold "Aspect 2: Dangerous patterns"

# Idris2 dangerous patterns
#
# Every Idris2 source under src/ and verification/, with comments stripped.
# The previous form scanned src/interface/Abi/ only (3 of the 16 files) and
# piped the matches through `grep -v "test"`, which dropped any hit whose PATH
# or text contained "test". Both made the scan pass on code it never read.
# A scan that finds no Idris2 file at all fails: nothing read, nothing passes.
IDRIS_STRIP_LOG="${TMPDIR:-/tmp}/aspect-idris-strip-failed.$$"
IDRIS_COUNT_LOG="${TMPDIR:-/tmp}/aspect-idris-count.$$"
: > "$IDRIS_COUNT_LOG"
DANGEROUS_IDRIS=$(
  while IFS= read -r f; do
    printf '%s\n' "$f" >> "$IDRIS_COUNT_LOG"
    if ! stripped=$(awk -v lang=idris -f tests/lib/strip-proof-comments.awk "$f"); then
      printf '%s\n' "$f" >> "$IDRIS_STRIP_LOG"
      continue
    fi
    printf '%s\n' "$stripped" \
      | grep -nE '\b(believe_me|really_believe_me|assert_total|assert_smaller|unsafePerformIO|idris_crash)\b|^[[:space:]]*postulate\b' \
      | sed "s|^|$f:|" || true
  done < <(find src verification -type f -name '*.idr' 2>/dev/null | sort || true)
)
IDRIS_FILES=$(wc -l < "$IDRIS_COUNT_LOG" | tr -d ' ')
rm -f "$IDRIS_COUNT_LOG"
if [ -f "$IDRIS_STRIP_LOG" ]; then
  fail "Comment stripper could not scan these Idris2 files (truncated input, not a clean scan):"
  head -5 "$IDRIS_STRIP_LOG"
  rm -f "$IDRIS_STRIP_LOG"
fi
if [ "$IDRIS_FILES" -eq 0 ]; then
    fail "No Idris2 source found under src/ or verification/: nothing was scanned"
elif [ -n "$DANGEROUS_IDRIS" ]; then
    fail "Dangerous Idris2 patterns found:"
    echo "$DANGEROUS_IDRIS" | head -5
else
    pass "No dangerous Idris2 patterns in $IDRIS_FILES file(s) (believe_me, assert_total, assert_smaller, unsafePerformIO, idris_crash, postulate)"
fi

# Coq/Lean dangerous patterns
# Scan PROOF SOURCE ONLY, and ignore comment lines.
#
# The previous form grepped all of src/ and verification/ and excluded only
# paths containing "test" or "comment". That flagged (measured 2026-07-29):
#   * verification/proofs/INTEGRATION-REPORT.adoc -- PROSE describing the
#     convention: 'no `believe_me`', 'NO `Admitted`', 'keeps catching genuine
#     postulate/sorry/Admitted constructs'
#   * .lean and .agda files whose only match is the phrase "sorry-free", in a
#     comment, ASSERTING THE OPPOSITE of what this check looks for.
#
# So it failed the repo for documenting that it is clean. Now: proof source
# extensions only, comment lines stripped, and `sorry` must not be part of
# `sorry-free`.
# This block used to end with one `|| true` covering the WHOLE substitution, which
# masked three different non-zero statuses at once. Each now gets what it deserves:
#   - the `find`: an absent directory is not a finding          -> || true
#   - the `grep`: no match is the GOOD case, not a failure      -> || true
#   - the `awk`:  a non-zero stripper means it scanned a TRUNCATED file, so a
#     clean grep over its output proves nothing. That must NOT be masked; it is
#     recorded per file and raised as a hard failure below. Swallowing it would
#     reproduce the exact fail-open this scan exists to prevent.
# `set -euo pipefail` is in force, so the grep's no-match status would otherwise
# abort the script through the assignment.
STRIP_FAILED=""
STRIP_FAIL_LOG="${TMPDIR:-/tmp}/aspect-strip-failed.$$"
DANGEROUS_PROOF=$(
  while IFS= read -r f; do
    case "$f" in *.rs|*.zig) mode=rust ;; *) mode= ;; esac
    if ! stripped=$(awk -v lang="$mode" -f tests/lib/strip-proof-comments.awk "$f"); then
      printf '%s\n' "$f" >> "$STRIP_FAIL_LOG"
      continue
    fi
    printf '%s\n' "$stripped" \
      | grep -nE '\bAdmitted\b|\bsorry\b|\bunsafeCoerce\b|\bObj\.magic\b' \
      | sed "s|^|$f:|" || true
  done < <(find src verification -type f \
               \( -name '*.v' -o -name '*.lean' -o -name '*.agda' \
                  -o -name '*.idr' -o -name '*.thy' -o -name '*.rs' -o -name '*.zig' \) \
               -not -path '*/.lake/*' 2>/dev/null || true)
)
if [ -f "$STRIP_FAIL_LOG" ]; then
  STRIP_FAILED=$(cat "$STRIP_FAIL_LOG")
  rm -f "$STRIP_FAIL_LOG"
fi
if [ -n "$STRIP_FAILED" ]; then
  fail "Comment stripper could not scan these files (truncated input, not a clean scan):"
  printf '%s\n' "$STRIP_FAILED" | head -5
fi
if [ -n "$DANGEROUS_PROOF" ]; then
    fail "Dangerous proof patterns found:"
    echo "$DANGEROUS_PROOF" | head -5
else
    pass "No dangerous proof patterns (Admitted, sorry, unsafeCoerce)"
fi

# ═══════════════════════════════════════════════════════════════════════
# Aspect 3: ABI/FFI Contract (if applicable)
# ═══════════════════════════════════════════════════════════════════════
# Uncomment if your project has Idris2 ABI + Zig FFI:

# bold "Aspect 3: ABI/FFI contract"
# if [ -d "src/interface/Abi" ] && [ -d "ffi/zig" ]; then
#     # Check that every exported function in Idris2 ABI has a Zig FFI implementation
#     ABI_EXPORTS=$(grep -h 'export' src/interface/Abi/*.idr 2>/dev/null | wc -l)
#     FFI_EXPORTS=$(grep -h 'pub export fn' ffi/zig/src/*.zig 2>/dev/null | wc -l)
#     if [ "$ABI_EXPORTS" -gt 0 ] && [ "$FFI_EXPORTS" -gt 0 ]; then
#         pass "ABI ($ABI_EXPORTS exports) and FFI ($FFI_EXPORTS exports) both present"
#     else
#         fail "ABI/FFI mismatch: $ABI_EXPORTS ABI exports, $FFI_EXPORTS FFI exports"
#     fi
# else
#     pass "ABI/FFI not applicable (no src/interface/Abi or ffi/zig)"
# fi

# ═══════════════════════════════════════════════════════════════════════
# Aspect 4: Error Handling (no raw panic in production code)
# ═══════════════════════════════════════════════════════════════════════
# Uncomment for Rust projects:

# bold "Aspect 4: Error handling"
# UNWRAP_COUNT=$(grep -rn '\.unwrap()' src/ 2>/dev/null | grep -v "test" | grep -v "example" | wc -l)
# if [ "$UNWRAP_COUNT" -gt 20 ]; then
#     warn "$UNWRAP_COUNT .unwrap() calls in src/ — consider replacing with ? or expect()"
# else
#     pass "Acceptable unwrap count: $UNWRAP_COUNT"
# fi

# ═══════════════════════════════════════════════════════════════════════
# Summary
# ═══════════════════════════════════════════════════════════════════════
echo ""
echo "═══════════════════════════════════════════════════════════════"
printf "  Results: "
green "PASS=$PASS" | tr -d '\n'
echo -n "  "
if [ "$FAIL" -gt 0 ]; then red "FAIL=$FAIL" | tr -d '\n'; else echo -n "FAIL=0"; fi
echo -n "  "
if [ "$WARN" -gt 0 ]; then yellow "WARN=$WARN"; else echo "WARN=0"; fi
echo ""
echo "═══════════════════════════════════════════════════════════════"

exit "$FAIL"
