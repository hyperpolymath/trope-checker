#!/usr/bin/env bash
# SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
# SPDX-License-Identifier: MPL-2.0
#
# Verus gate for the Rust fast core. Fails loudly:
#   0. `verus` must be installed, and it and its Z3 must be the commits in PINS.
#      A missing tool is exit 3 (OPEN), never 0. A wrong version is RED.
#   1. tropecheck-rs must still build with plain rustc and no dependency.
#   2. The positive proof: Verus verifies src/rust/src/lib.rs with 0 errors, and
#      the set of functions it reports as verified EQUALS verification/verus/SCOPE.
#      Functions in lib.rs outside SCOPE are listed as OPEN.
#   3. Every planted control (controls/*.rs) must be REFUSED: exactly one failing
#      function, the control itself, with everything else still verified.
#   4. Every mutant (mutants/MUTANTS) must compile with plain rustc and then be
#      REFUSED: exactly one failing function, the one the mutant names.
# A refusal counts only on Verus's own verdict: its JSON report names the failing
# function, and its diagnostics carry a verification error and no resource-limit
# message (see verus_refused). Anything else, a compile error included, fails the
# gate. Every control and mutant also has an executable witness (witness/): a
# concrete counterexample run with plain cargo test, so no refusal rests on the
# solver alone.
# Exit codes: 0 all good; 1 red; 3 Verus not installed (OPEN).
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
# shellcheck source=/dev/null
source "$here/PINS"
crate=tropecheck_rs

# ── 0. the tool, at the pinned commits ──
verus="${VERUS_BIN:-}"
[[ -n "$verus" ]] || verus="$(command -v verus || true)"
[[ -n "$verus" ]] || verus="${VERUS_SRC:-$HOME/.cache/verus-src}/source/target-verus/release/verus"
if [[ ! -x "$verus" ]]; then
  echo "OPEN: verus is not installed (pinned $VERUS_TAG @ $VERUS_SHA)." >&2
  echo "OPEN: nothing about the Rust core is checked by Verus in this run." >&2
  exit 3
fi
command -v jq >/dev/null 2>&1 || { echo "FAIL: jq is needed to read Verus's JSON report"; exit 1; }
got="$("$verus" --version --output-json | jq -r '.verus.commit')"
if [[ "$got" != "$VERUS_SHA" ]]; then
  echo "FAIL: $verus is commit '$got'; PINS says $VERUS_SHA"
  exit 1
fi
z3="${VERUS_Z3_PATH:-$(dirname "$(readlink -f "$verus")")/z3}"
z3_says="$("$z3" --version 2>/dev/null || true)"
if [[ "$z3_says" != "Z3 version $Z3 - 64 bit - build hashcode $Z3_SHA" ]]; then
  echo "FAIL: $z3 reports '$z3_says'; PINS says Z3 $Z3 @ $Z3_SHA"
  exit 1
fi
export VERUS_Z3_PATH="$z3"
echo "verus $VERUS_TAG ($got), $z3_says"

fail=0
log="${VERUS_LOG_DIR:-$(mktemp -d)}"
mkdir -p "$log"
echo "logs: $log"
mapfile -t scope < <(grep -v '^#' "$here/SCOPE" | sed '/^[[:space:]]*$/d' | sort)
[[ "${#scope[@]}" -gt 0 ]] || { echo "FAIL: SCOPE is empty"; exit 1; }

# run_verus NAME CRATE_NAME FILE: verify FILE; JSON report in $log/NAME.json,
# diagnostics in $log/NAME.log. Returns Verus's exit status.
run_verus() {
  local name="$1" cname="$2" file="$3"
  "$verus" --crate-type=lib --crate-name "$cname" "$file" --time-expanded --output-json \
    >"$log/$name.json" 2>"$log/$name.log"
}

# The functions Verus ran, by outcome, from its JSON report.
fns_with() { # fns_with JSON true|false
  local json="$1" ok="$2"
  jq -r --argjson ok "$ok" \
    '.["times-ms"].smt["smt-run-module-times"][]["function-breakdown"][] | select(.success == $ok) | .function' \
    "$json" 2>/dev/null | sort
}
result_of() { # result_of JSON KEY
  local json="$1" key="$2"
  jq -r --arg key "$key" '.["verification-results"][$key]' "$json" 2>/dev/null
}

# indent: quote a log excerpt into the gate's own output.
indent() { sed 's/^/    | /'; }

# show_log NAME: print the diagnostics of an unrecognised outcome into the CI log.
show_log() {
  local name="$1"
  sed 's/\x1b\[[0-9;]*m//g' "$log/$name.log" | tail -40 | indent
}

# verus_refused NAME FN VERIFIED: true only if Verus itself refused exactly FN.
#   - the report exists and says: not success, no VIR (front-end) error,
#     exactly 1 error, exactly VERIFIED functions verified;
#   - the only function reported as failing is FN;
#   - the diagnostics hold a verification error, and none of them is a resource
#     limit: an rlimit hit means "gave up", which is not a refusal.
verus_refused() {
  local name="$1" fn="$2" want="$3" plain failed
  [[ -s "$log/$name.json" ]] || return 1
  [[ "$(result_of "$log/$name.json" success)" == "false" ]] || return 1
  [[ "$(result_of "$log/$name.json" encountered-vir-error)" == "false" ]] || return 1
  [[ "$(result_of "$log/$name.json" errors)" == "1" ]] || return 1
  [[ "$(result_of "$log/$name.json" verified)" == "$want" ]] || return 1
  failed="$(fns_with "$log/$name.json" false)"
  [[ "$failed" == "$fn" ]] || return 1
  plain="$(sed 's/\x1b\[[0-9;]*m//g' "$log/$name.log")"
  grep -qE '^error: (postcondition not satisfied|possible arithmetic underflow/overflow|assertion failed|precondition not satisfied)' <<<"$plain" || return 1
  ! grep -qiE 'rlimit|resource limit|timed? ?out' <<<"$plain"
}

# ── 1. plain rustc, no dependency ──
echo "== plain rustc: tropecheck-rs builds with no dependency and no Verus"
npkg="$(grep -c '^\[\[package\]\]' "$root/src/rust/Cargo.lock")"
if [[ "$npkg" != "1" ]]; then
  echo "FAIL: src/rust/Cargo.lock lists $npkg packages; tropecheck-rs must have no dependency"
  fail=1
fi
if (cd "$root/src/rust" && cargo check --offline --locked -q) >"$log/plain-rustc.log" 2>&1; then
  echo "builds (good): cargo check --offline --locked, 1 package in Cargo.lock"
else
  echo "FAIL: tropecheck-rs does not build with plain rustc (see $log/plain-rustc.log)"
  tail -20 "$log/plain-rustc.log"
  fail=1
fi

# ── 2. the positive proof, and SCOPE ──
echo "== prove: src/rust/src/lib.rs + verus_model.rs"
if ! run_verus prove "$crate" "$root/src/rust/src/lib.rs"; then
  echo "FAIL: Verus did not verify the crate (see $log/prove.log)"
  show_log prove
  echo "VERUS GATE: RED"
  exit 1
fi
base="$(result_of "$log/prove.json" verified)"
if [[ "$(result_of "$log/prove.json" success)" != "true" || "$(result_of "$log/prove.json" errors)" != "0" \
      || "$(result_of "$log/prove.json" is-verifying-entire-crate)" != "true" ]]; then
  echo "FAIL: Verus exited 0 without a clean whole-crate result (see $log/prove.json)"
  fail=1
fi
fns_with "$log/prove.json" true >"$log/verified.txt"
printf '%s\n' "${scope[@]}" >"$log/scope.txt"
if ! diff "$log/scope.txt" "$log/verified.txt" >"$log/scope.diff"; then
  echo "FAIL: the verified set is not SCOPE ('<' in SCOPE and not verified; '>' verified and not in SCOPE):"
  sed 's/^/    /' "$log/scope.diff"
  fail=1
elif [[ "$base" != "${#scope[@]}" ]]; then
  echo "FAIL: Verus counts $base verified, SCOPE lists ${#scope[@]}"
  fail=1
else
  echo "PROVED: $base verified, 0 errors; the verified set equals SCOPE (${#scope[@]} functions)"
fi
echo "OPEN (in lib.rs, external to Verus, not checked):"
grep -oE '^( {4})?pub fn [a-z_0-9]+' "$root/src/rust/src/lib.rs" | awk '{print $NF}' | sort -u \
  | while IFS= read -r f; do
      grep -qxE "$crate::([A-Za-z]+::)?$f" "$log/scope.txt" || echo "$f"
    done | tr '\n' ' ' | fold -s -w 96 | sed 's/^/  /'
echo

# ── 2b. executable falsity witnesses on the shipped code ──
wit="$here/witness"
if (cd "$wit" && cargo test --offline --locked -q) >"$log/witness.log" 2>&1; then
  echo "witnesses (good): every control and mutant witness holds on the shipped code"
else
  echo "FAIL: a witness does not hold on the shipped code (see $log/witness.log)"
  tail -40 "$log/witness.log" | indent
  fail=1
fi

# ── 3. the planted controls ──
mapfile -t controls < <(find "$here/controls" -maxdepth 1 -name 'c[0-9][0-9]_*.rs' | sort)
[[ "${#controls[@]}" -gt 0 ]] || { echo "FAIL: no controls found"; exit 1; }
for file in "${controls[@]}"; do
  c="$(basename "$file" .rs)"
  fn="${c%%_*}"   # c02_dadd_... -> c02, the control's function name
  grep -q "^fn ${c}()" "$wit/tests/controls.rs" \
    || { echo "FAIL: control $c has no witness in witness/tests/controls.rs"; fail=1; }
  if run_verus "control-$c" control "$file"; then
    echo "FAIL: control $c was VERIFIED. A false claim went through."
    fail=1
  elif ! verus_refused "control-$c" "control::$fn" "$base"; then
    echo "FAIL: control $c: not a clean refusal of $fn alone (see $log/control-$c.log)"
    show_log "control-$c"
    fail=1
  else
    echo "refused (good): control $c"
    sed 's/\x1b\[[0-9;]*m//g' "$log/control-$c.log" | grep -E '^error: ' | head -1 | indent
  fi
done

# ── 4. the mutants ──
nmut=0
while IFS=$'\t' read -r id fn old new; do
  [[ -z "${id}" || "${id}" == \#* ]] && continue
  nmut=$((nmut + 1))
  grep -q "^fn ${id}()" "$wit/tests/mutants.rs" \
    || { echo "FAIL: mutant $id has no witness in witness/tests/mutants.rs"; fail=1; }
  work="$(mktemp -d)"
  mkdir -p "$work/src/rust" "$work/verification/verus/witness"
  cp -r "$root/src/rust/src" "$work/src/rust/src"
  cp "$root/src/rust/Cargo.toml" "$root/src/rust/Cargo.lock" "$work/src/rust/"
  cp -r "$wit/tests" "$wit/Cargo.toml" "$wit/Cargo.lock" "$work/verification/verus/witness/"
  n="$(grep -cF -- "$old" "$work/src/rust/src/lib.rs" || true)"
  if [[ "$n" != "1" ]]; then
    echo "FAIL: mutant $id ($fn): original text found $n times, expected 1"
    fail=1; rm -rf "$work"; continue
  fi
  # Literal (not glob) single replacement in pure bash.
  src="$(<"$work/src/rust/src/lib.rs")"
  printf '%s\n' "${src/"$old"/"$new"}" >"$work/src/rust/src/lib.rs"
  if ! (cd "$work/src/rust" && cargo check --offline --locked -q) >"$log/mutant-$id-rustc.log" 2>&1; then
    echo "FAIL: mutant $id does not compile with plain rustc; it would be refused for the wrong reason"
    fail=1; rm -rf "$work"; continue
  fi
  # The witness for this mutant must FAIL on the mutated source: a concrete input
  # on which the mutant breaks its contract, independent of the solver.
  if (cd "$work/verification/verus/witness" && cargo test --offline --locked -q --test mutants -- --exact "$id") \
       >"$log/mutant-$id-witness.log" 2>&1; then
    echo "FAIL: mutant $id: its witness still passes on the mutated code; no concrete contract break"
    fail=1
  elif ! grep -q 'test result: FAILED. 0 passed; 1 failed' "$log/mutant-$id-witness.log"; then
    echo "FAIL: mutant $id: the witness did not run exactly one failing test (see $log/mutant-$id-witness.log)"
    tail -20 "$log/mutant-$id-witness.log" | indent
    fail=1
  else
    echo "witness breaks (good): mutant $id"
  fi
  if run_verus "mutant-$id" "$crate" "$work/src/rust/src/lib.rs"; then
    echo "FAIL: mutant $id ($fn) was VERIFIED. The contracts do not pin the code."
    fail=1
  elif ! verus_refused "mutant-$id" "$crate::$fn" "$((base - 1))"; then
    echo "FAIL: mutant $id: not a clean refusal of $fn alone (see $log/mutant-$id.log)"
    show_log "mutant-$id"
    fail=1
  else
    echo "refused (good): mutant $id ($fn)"
    sed 's/\x1b\[[0-9;]*m//g' "$log/mutant-$id.log" | grep -E '^error: ' | head -1 | indent
  fi
  rm -rf "$work"
done < "$here/mutants/MUTANTS"
[[ "$nmut" -gt 0 ]] || { echo "FAIL: no mutants found"; fail=1; }

if [[ "$fail" -ne 0 ]]; then
  echo "VERUS GATE: RED"
  exit 1
fi
echo "VERUS GATE: GREEN ($base verified = SCOPE; ${#controls[@]} controls and $nmut mutants refused)"
