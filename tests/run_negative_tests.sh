#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

LEADIN="$ROOT/build/leadin"
if [ ! -x "$LEADIN" ]; then
  echo "missing $LEADIN — build it first" >&2
  exit 1
fi

expect_reject() {
  local name="$1"
  local pattern="$2"
  shift 2
  local out
  if out=$("$@" 2>&1); then
    echo "FAIL [$name]: expected rejection, but command succeeded!" >&2
    echo "$out" >&2
    exit 1
  fi
  if ! printf '%s\n' "$out" | grep -qF "$pattern"; then
    echo "FAIL [$name]: rejected, but missing expected diagnostic '$pattern'" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "PASS [$name]: rejected as expected ($pattern)"
}

expect_reject "neg_sorry" "sorryAx" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.SorryProof \
    --theorems=LeadinNeg.SorryProof.id_sorry

expect_reject "neg_axiom" "fake_axiom" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.AxiomProof \
    --theorems=LeadinNeg.AxiomProof.id_via_fake_axiom

expect_reject "neg_theory_tamper" "disallowed module 'LeadinTheory" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.TamperedProof \
    --theorems=LeadinNeg.TamperedProof.id_tampered_type

expect_reject "neg_spec_smuggle" "disallowed module 'LeadinTheory" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --spec-mod=LeadinNeg.BadSpec \
    --proof-mod=LeadinNeg.SpecSmuggleProof \
    --theorems=LeadinNeg.SpecSmuggleProof.id_smuggled_via_spec

expect_reject "neg_div_zero" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=bad_div \
    --captured-out=tests/negative/LeadinNeg/DivCaptured.lean \
    --captured-mod=LeadinNeg.DivCaptured \
    --proof-mod=LeadinNeg.DivZeroProof \
    --theorems=LeadinNeg.DivZeroProof.bad_div_no_ub

expect_reject "neg_unsupported" "unsupported" \
  "$LEADIN" verify \
    --source=tests/negative/neg_unsupported.odin \
    --procs=bad_ptr \
    --captured-out=tests/negative/LeadinNeg/PtrCaptured.lean \
    --captured-mod=LeadinNeg.PtrCaptured \
    --proof-mod=LeadinNeg.PtrProof \
    --theorems=LeadinNeg.PtrProof.bad

echo "ALL NEGATIVE TESTS PASSED (REJECTED AS EXPECTED)."
