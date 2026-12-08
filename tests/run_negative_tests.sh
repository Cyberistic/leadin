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

expect_reject "neg_sorry" "VERIFY FAILED (preflight)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.SorryProof \
    --theorems=LeadinNeg.SorryProof.id_sorry

expect_reject "neg_axiom" "VERIFY FAILED (preflight)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.AxiomProof \
    --theorems=LeadinNeg.AxiomProof.id_via_fake_axiom

expect_reject "neg_preflight_elab" "VERIFY FAILED (preflight)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.ElabSmuggleProof \
    --theorems=LeadinNeg.ElabSmuggleProof.id_elab

expect_reject "neg_preflight_native_decide" "VERIFY FAILED (preflight)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.NativeDecideProof \
    --theorems=LeadinNeg.NativeDecideProof.id_native

expect_reject "neg_preflight_implemented_by" "VERIFY FAILED (preflight)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_valid.odin \
    --procs=id_i64 \
    --captured-out=tests/negative/LeadinNeg/Captured.lean \
    --captured-mod=LeadinNeg.Captured \
    --proof-mod=LeadinNeg.ImplementedByProof \
    --theorems=LeadinNeg.ImplementedByProof.id_impl

lake build LeadinNeg.SorryProof LeadinNeg.AxiomProof >/dev/null 2>&1

expect_reject "neg_audit_sorry_defense" "sorryAx" \
  lake env .lake/build/bin/leadin-audit \
    --proof-mod=LeadinNeg.SorryProof \
    --captured-mod=LeadinNeg.Captured \
    --theorems=LeadinNeg.SorryProof.id_sorry

expect_reject "neg_audit_axiom_defense" "fake_axiom" \
  lake env .lake/build/bin/leadin-audit \
    --proof-mod=LeadinNeg.AxiomProof \
    --captured-mod=LeadinNeg.Captured \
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

expect_reject "neg_oob_no_bounds_check" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_oob.odin \
    --procs=bad_oob \
    --captured-out=tests/negative/LeadinNeg/OobCaptured.lean \
    --captured-mod=LeadinNeg.OobCaptured \
    --proof-mod=LeadinNeg.OobProof \
    --theorems=LeadinNeg.OobProof.bad_oob_no_ub

expect_reject "neg_rawptr_at" "unsupported" \
  "$LEADIN" verify \
    --source=/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/relational.odin \
    --procs=at \
    --captured-out=tests/negative/LeadinNeg/AtCaptured.lean \
    --captured-mod=LeadinNeg.AtCaptured \
    --proof-mod=LeadinNeg.AtProof \
    --theorems=LeadinNeg.AtProof.bad

expect_reject "neg_nil_deref" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_ptr.odin \
    --procs=bad_nil \
    --captured-out=tests/negative/LeadinNeg/NilPtrCaptured.lean \
    --captured-mod=LeadinNeg.NilPtrCaptured \
    --proof-mod=LeadinNeg.NilDerefProof \
    --theorems=LeadinNeg.NilDerefProof.bad_nil_no_ub

expect_reject "neg_multi_mut_ptr" "aliasing" \
  "$LEADIN" verify \
    --source=tests/negative/neg_ptr.odin \
    --procs=bad_alias \
    --captured-out=tests/negative/LeadinNeg/AliasCaptured.lean \
    --captured-mod=LeadinNeg.AliasCaptured \
    --proof-mod=LeadinNeg.AliasProof \
    --theorems=LeadinNeg.AliasProof.bad

echo "ALL NEGATIVE TESTS PASSED (REJECTED AS EXPECTED)."
