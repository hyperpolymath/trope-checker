#!/usr/bin/env bash
# SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
# SPDX-License-Identifier: MPL-2.0
#
# Build the pinned Verus toolchain (verification/verus/PINS) from source. Used by
# .github/workflows/verus.yml and by hand. Any failure exits non-zero: the gate
# is then RED, never silently green.
#
# Needs: git, rustup, cmake, a C++ toolchain, and python3 (Z3's own build scripts
# run it; nothing in this repository does). Downloads: the Verus repo and the Z3
# repo at the pinned commits, the pinned Rust toolchain, and the crates in
# Verus's Cargo.lock. No prebuilt Verus or Z3 binary is fetched.
#
# Result: a Verus root at $VERUS_SRC/source/target-verus/release holding verus,
# rust_verify, vstd (verified here by the pinned Z3) and z3. run.sh finds it
# there, or through VERUS_BIN, or on PATH.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=/dev/null
source "$here/PINS"
vdest="${VERUS_SRC:-$HOME/.cache/verus-src}"
zdest="${Z3_SRC:-$HOME/.cache/z3-src}"

# clone_pinned REPO TAG SHA DEST: shallow clone of TAG, which must resolve to SHA.
clone_pinned() {
  local repo="$1" tag="$2" sha="$3" dest="$4" got
  if [[ ! -d "$dest/.git" ]]; then
    git clone --quiet --depth 1 --branch "$tag" "$repo" "$dest"
  fi
  got="$(git -C "$dest" rev-parse HEAD)"
  if [[ "$got" != "$sha" ]]; then
    echo "FAIL: $dest is at $got; $tag is pinned to $sha" >&2
    exit 1
  fi
}

clone_pinned "$VERUS_REPO" "$VERUS_TAG" "$VERUS_SHA" "$vdest"
clone_pinned "$Z3_REPO" "$Z3_TAG" "$Z3_SHA" "$zdest"

# The pins PINS records must still be the ones Verus asks for at that commit.
want_rust="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$vdest/rust-toolchain.toml")"
if [[ "$want_rust" != "$RUST_TOOLCHAIN" ]]; then
  echo "FAIL: verus wants Rust $want_rust, PINS says $RUST_TOOLCHAIN" >&2
  exit 1
fi
want_z3="$(sed -n 's/^z3_version="\(.*\)"$/\1/p' "$vdest/source/tools/get-z3.sh")"
if [[ "$want_z3" != "$Z3" ]]; then
  echo "FAIL: verus wants Z3 $want_z3, PINS says $Z3" >&2
  exit 1
fi

# Z3, static, release. Only the z3 executable is built.
gen=()
if command -v ninja >/dev/null 2>&1; then gen=(-G Ninja); fi
cmake -S "$zdest" -B "$zdest/build" "${gen[@]}" \
  -DCMAKE_BUILD_TYPE=Release -DZ3_BUILD_LIBZ3_SHARED=OFF >"$zdest/cmake.log" 2>&1 \
  || { tail -40 "$zdest/cmake.log" >&2; echo "FAIL: Z3 configure" >&2; exit 1; }
cmake --build "$zdest/build" --target z3 --parallel "$(nproc)" >"$zdest/build.log" 2>&1 \
  || { tail -40 "$zdest/build.log" >&2; echo "FAIL: Z3 build" >&2; exit 1; }
z3_says="$("$zdest/build/z3" --version)"
if [[ "$z3_says" != "Z3 version $Z3 - 64 bit - build hashcode $Z3_SHA" ]]; then
  echo "FAIL: built z3 reports '$z3_says'" >&2
  exit 1
fi

# Verus, then vstd. Verus's cargo config looks for ./z3 in source/ while it
# verifies vstd, so the pinned Z3 checks vstd's own proofs here.
cd "$vdest/source"
cp "$zdest/build/z3" ./z3
rustup toolchain install   # reads ../rust-toolchain.toml: channel and components
cargo build --release
out="$vdest/source/target-verus/release"
PATH="$out:$PATH" cargo-verus build --release --manifest-path vstd/Cargo.toml 2>&1 | tee "$vdest/vstd.log" | tail -3
# A fresh build prints vstd's verification result; it must be clean. A rebuild of
# an already-built tree prints none and re-verifies nothing: said, not hidden.
if grep -q '^verification results::' "$vdest/vstd.log"; then
  grep -qE '^verification results:: [1-9][0-9]* verified, 0 errors$' "$vdest/vstd.log" \
    || { echo "FAIL: vstd did not verify under the pinned Z3 (see $vdest/vstd.log)" >&2; exit 1; }
  echo "vstd verified by the pinned Z3: $(grep '^verification results::' "$vdest/vstd.log")"
else
  echo "note: vstd was already built in $out; it was not re-verified in this run"
fi
for f in vstd.vir libvstd.rlib libverus_builtin.rlib; do
  [[ -f "$out/$f" ]] || { echo "FAIL: $out/$f missing after the vstd build" >&2; exit 1; }
done
cp "$zdest/build/z3" "$out/z3"

got="$("$out/verus" --version --output-json | sed -n 's/^ *"commit": "\(.*\)"$/\1/p')"
if [[ "$got" != "$VERUS_SHA" ]]; then
  echo "FAIL: built verus reports commit '$got', pinned $VERUS_SHA" >&2
  exit 1
fi
echo "verus $VERUS_TAG and z3 $Z3 installed in $out"
