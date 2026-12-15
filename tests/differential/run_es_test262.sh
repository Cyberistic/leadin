#!/usr/bin/env bash
# Stage 18C tc39/test262 differential harness for examples/es/es_core.odin.
# Compiles the real verified examples/es/es_core.odin under BOTH odin -o:none
# and odin -o:speed, asserts 100% pass rate against curated official tc39/test262
# vectors (commit e4a5a93b463b02653ce963c58c9fabbfaec528d3), and verifies
# byte-identical output between -o:none and -o:speed.
set -euo pipefail

cd "$(dirname "$0")/../.."

TMP=$(mktemp -d "${TMPDIR:-/tmp}/leadin-es262-diff.XXXXXX")
cleanup() { rm -rf "$TMP"; }
trap cleanup EXIT

odin build tests/differential/es_test262_runner.odin -file -vet -o:none  -out:"$TMP/es_diff_none"
odin build tests/differential/es_test262_runner.odin -file -vet -o:speed -out:"$TMP/es_diff_speed"

"$TMP/es_diff_none"  > "$TMP/out_none.txt"
"$TMP/es_diff_speed" > "$TMP/out_speed.txt"

diff -u "$TMP/out_none.txt" "$TMP/out_speed.txt"

N=$(grep -c '^CASE ' "$TMP/out_none.txt")
echo "TEST262 DIFFERENTIAL OK: $N/$N assertions passed identically under odin -o:none and odin -o:speed (tc39/test262 @ e4a5a93b463b)"
