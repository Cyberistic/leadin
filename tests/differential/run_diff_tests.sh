#!/usr/bin/env bash
# Stage 9 differential harness: native Odin (-o:none and -o:speed) vs the
# Lean differential driver (shallow Captured semantics, with deep OdinIR
# agreement checked internally for splitmix64 / hash_i64_key /
# like_static_prefix / f64_ieee_eq). All three executables must print
# byte-identical CASE streams.
set -euo pipefail

cd "$(dirname "$0")/../.."

TMP=/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/leadin-diff-$$
mkdir -p "$TMP/f64tp/f64_order"
# examples/tinyquery/ holds three packages in one directory, so Odin cannot
# import it directly; stage the real f64_order.odin (byte-for-byte copy)
# into its own package directory inside the temp collection.
cp examples/tinyquery/f64_order.odin "$TMP/f64tp/f64_order/f64_order.odin"

cleanup() { rm -rf "$TMP"; }
trap cleanup EXIT

ODIN_FLAGS=(-collection:tq=/Users/cyberistic/Documents/tinyquery/tinyquery -collection:f64tp="$TMP/f64tp")

odin build tests/differential/odin_diff_runner.odin -file "${ODIN_FLAGS[@]}" -out:"$TMP/odin_none" -o:none
odin build tests/differential/odin_diff_runner.odin -file "${ODIN_FLAGS[@]}" -out:"$TMP/odin_speed" -o:speed

lake build leadin-diff

"$TMP/odin_none" > "$TMP/out_none.txt"
"$TMP/odin_speed" > "$TMP/out_speed.txt"
.lake/build/bin/leadin-diff > "$TMP/out_lean.txt"

diff -u "$TMP/out_none.txt" "$TMP/out_speed.txt"
diff -u "$TMP/out_none.txt" "$TMP/out_lean.txt"

N=$(grep -c '^CASE ' "$TMP/out_none.txt")
echo "DIFFERENTIAL OK: $N cases matched bit-for-bit across odin -o:none, odin -o:speed, LeadinTrusted Captured, and OdinIR!"
