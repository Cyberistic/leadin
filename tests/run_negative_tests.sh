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

expect_reject "neg_subslice_oob" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_slice.odin \
    --procs=bad_subslice \
    --captured-out=tests/negative/LeadinNeg/SubsliceOobCaptured.lean \
    --captured-mod=LeadinNeg.SubsliceOobCaptured \
    --proof-mod=LeadinNeg.SubsliceOobProof \
    --theorems=LeadinNeg.SubsliceOobProof.bad_subslice_no_ub

expect_reject "neg_copy_oob" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --source=tests/negative/neg_slice.odin \
    --procs=bad_copy \
    --captured-out=tests/negative/LeadinNeg/CopyOobCaptured.lean \
    --captured-mod=LeadinNeg.CopyOobCaptured \
    --proof-mod=LeadinNeg.CopyOobProof \
    --theorems=LeadinNeg.CopyOobProof.bad_copy_no_ub

expect_reject "neg_multi_mut_slice" "aliasing" \
  "$LEADIN" verify \
    --source=tests/negative/neg_slice.odin \
    --procs=bad_multi_slice \
    --captured-out=tests/negative/LeadinNeg/MultiSliceCaptured.lean \
    --captured-mod=LeadinNeg.MultiSliceCaptured \
    --proof-mod=LeadinNeg.MultiSliceProof \
    --theorems=LeadinNeg.MultiSliceProof.bad

expect_reject "neg_mut_ptr_and_slice" "aliasing" \
  "$LEADIN" verify \
    --source=tests/negative/neg_slice.odin \
    --procs=bad_ptr_and_slice \
    --captured-out=tests/negative/LeadinNeg/PtrSliceCaptured.lean \
    --captured-mod=LeadinNeg.PtrSliceCaptured \
    --proof-mod=LeadinNeg.PtrSliceProof \
    --theorems=LeadinNeg.PtrSliceProof.bad

TAMPERED_RECEIPT="/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/tampered_receipt.json"
python3 -c '
import json, sys
with open("examples/tinyquery/stage0_receipt.json") as f:
    receipt = json.load(f)
receipt["spec_files"][0]["sha256"] = "0" * 64
with open(sys.argv[1], "w") as f:
    json.dump(receipt, f)
' "$TAMPERED_RECEIPT"

expect_reject "neg_audit_tampered_spec" "hash mismatch" \
  "$LEADIN" audit --receipts="$TAMPERED_RECEIPT"
rm -f "$TAMPERED_RECEIPT"

expect_reject "neg_sep_dangling" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --profile=sep-heap \
    --source=/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/snappy.odin \
    --procs=load64 \
    --captured-out=tests/negative/LeadinNeg/SepDanglingCaptured.lean \
    --captured-mod=LeadinNeg.SepDanglingCaptured \
    --proof-mod=LeadinNeg.SepDanglingProof \
    --theorems=LeadinNeg.SepDanglingProof.load64_dangling_no_ub

expect_reject "neg_sep_oob" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --profile=sep-heap \
    --source=/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/snappy.odin \
    --procs=load64 \
    --captured-out=tests/negative/LeadinNeg/SepOobCaptured.lean \
    --captured-mod=LeadinNeg.SepOobCaptured \
    --proof-mod=LeadinNeg.SepOobProof \
    --theorems=LeadinNeg.SepOobProof.load64_oob_no_ub

UNSANDBOXED_RECEIPT="/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/unsandboxed_receipt.json"
python3 -c '
import json, sys
with open("examples/tinyquery/stage0_receipt.json") as f:
    d = json.load(f)
d["taint"]["sandbox"] = "none"
with open(sys.argv[1], "w") as f:
    json.dump(d, f)
' "$UNSANDBOXED_RECEIPT"

expect_reject "neg_audit_unsandboxed" "taint.sandbox" \
  "$LEADIN" audit --receipts="$UNSANDBOXED_RECEIPT"
rm -f "$UNSANDBOXED_RECEIPT"

NO_TAINT_RECEIPT="/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/no_taint_receipt.json"
python3 -c '
import json, sys
with open("examples/tinyquery/stage0_receipt.json") as f:
    d = json.load(f)
del d["taint"]
with open(sys.argv[1], "w") as f:
    json.dump(d, f)
' "$NO_TAINT_RECEIPT"

expect_reject "neg_audit_missing_taint" "missing taint object" \
  "$LEADIN" audit --receipts="$NO_TAINT_RECEIPT"
rm -f "$NO_TAINT_RECEIPT"

expect_reject "neg_ir_mismatch" "VERIFY FAILED (lake build)" \
  "$LEADIN" verify \
    --profile=sep-heap \
    --certify-ir \
    --source=/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/snappy.odin \
    --procs=ptr_at \
    --captured-out=tests/negative/LeadinNeg/IRMismatchCaptured.lean \
    --captured-mod=LeadinNeg.IRMismatchCaptured \
    --proof-mod=LeadinNeg.IRMismatchProof \
    --theorems=LeadinNeg.IRMismatchProof.ptr_at_ir_wrong

expect_reject "neg_certify_ir_unsupported" "certify-ir: unsupported" \
  "$LEADIN" verify \
    --profile=sep-heap \
    --certify-ir \
    --source=/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/snappy.odin \
    --procs=copy_literal \
    --captured-out=tests/negative/LeadinNeg/IRCopyLiteralCaptured.lean \
    --captured-mod=LeadinNeg.IRCopyLiteralCaptured \
    --proof-mod=LeadinNeg.IRCopyLiteralProof \
    --theorems=LeadinNeg.IRCopyLiteralProof.bad

NO_IR_CERT_RECEIPT="/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/no_ir_cert_receipt.json"
python3 -c '
import json, sys
with open("examples/tinyquery/stage0_receipt.json") as f:
    d = json.load(f)
del d["taint"]["ir_certified_procs"]
with open(sys.argv[1], "w") as f:
    json.dump(d, f)
' "$NO_IR_CERT_RECEIPT"

expect_reject "neg_audit_missing_ir_cert" "ir_certified_procs" \
  "$LEADIN" audit --receipts="$NO_IR_CERT_RECEIPT"
rm -f "$NO_IR_CERT_RECEIPT"

expect_reject "neg_generic_no_mono" "generic" \
  "$LEADIN" capture /Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/topn.odin \
    --procs=fast_sift_down \
    --module=LeadinNeg.TopNCaptured \
    --out=tests/negative/LeadinNeg/TopNCaptured.lean

expect_reject "neg_inline_spec_forbidden" "forbidden" \
  "$LEADIN" capture tests/negative/neg_inline.odin \
    --procs=bad_inline \
    --module=LeadinNeg.BadInlineCaptured \
    --out=tests/negative/LeadinNeg/BadInlineCaptured.lean

NO_INLINE_SPECS_RECEIPT="/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/no_inline_specs_receipt.json"
python3 -c '
import json, sys
with open("examples/tinyquery/stage0_receipt.json") as f:
    d = json.load(f)
del d["taint"]["inline_specs"]
with open(sys.argv[1], "w") as f:
    json.dump(d, f)
' "$NO_INLINE_SPECS_RECEIPT"

expect_reject "neg_audit_missing_inline_specs" "inline_specs" \
  "$LEADIN" audit --receipts="$NO_INLINE_SPECS_RECEIPT"
rm -f "$NO_INLINE_SPECS_RECEIPT"

python3 -c '
import json, sys
with open("examples/tinyquery/stage6_scalarir_receipt.json") as f:
    d = json.load(f)
d["audit"]["theorems"] = [
    t for t in d["audit"]["theorems"]
    if not t["name"].endswith("splitmix64_ir_correspondence")
]
with open(sys.argv[1], "w") as f:
    json.dump(d, f)
' /private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/unproved_ir_receipt.json

expect_reject "neg_audit_unproved_ir_cert" "missing kernel-checked" \
  "$LEADIN" audit --receipts=/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/unproved_ir_receipt.json
rm -f /private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode/unproved_ir_receipt.json

FORGED_EXPORT="$(mktemp "${TMPDIR:-/tmp}/bb5_forged.XXXXXX")"
lake env .lake/build/bin/leadin-export \
  --proof-mod=BB5Verified.ChampionProof \
  --theorems=BB5Verified.ChampionProof.bb5_trans_no_ub \
  --format=text \
  --out="$FORGED_EXPORT" >/dev/null
python3 -c '
import sys
path = sys.argv[1]
lines = open(path).read().splitlines()
for i in range(len(lines) - 1, -1, -1):
    toks = lines[i].split()
    if toks and toks[0] == "#THM":
        toks[2], toks[3] = toks[3], toks[2]
        lines[i] = " ".join(toks)
        break
open(path, "w").write("\n".join(lines) + "\n")
' "$FORGED_EXPORT"

expect_reject "neg_odin_kernel_forged_export" "ODIN-KERNEL REJECTED" \
  "$ROOT/build/odin-kernel" "$FORGED_EXPORT" --check-thm=BB5Verified.ChampionProof.bb5_trans_no_ub
rm -f "$FORGED_EXPORT"

FORGED_LDX="$(mktemp "${TMPDIR:-/tmp}/bb5_forged_ldx.XXXXXX")"
lake env .lake/build/bin/leadin-export \
  --proof-mod=BB5Verified.ChampionProof \
  --theorems=BB5Verified.ChampionProof.bb5_trans_no_ub \
  --format=bin \
  --out="$FORGED_LDX" >/dev/null
python3 -c '
import sys
path = sys.argv[1]
data = bytearray(open(path, "rb").read())
# Corrupt the final #THM type/value u32 fields near the end of the file (last decl has 0 ups: tag(1)+nid(4)+tid(4)+vid(4)+nups(2) = 15 bytes).
data[-10:-6], data[-6:-2] = data[-6:-2], data[-10:-6]
open(path, "wb").write(data)
' "$FORGED_LDX"

expect_reject "neg_odin_kernel_forged_ldx" "ODIN-KERNEL REJECTED" \
  "$ROOT/build/odin-kernel" "$FORGED_LDX" --check-thm=BB5Verified.ChampionProof.bb5_trans_no_ub
rm -f "$FORGED_LDX"

NO_DK_RECEIPT="$(mktemp "${TMPDIR:-/tmp}/no_dual_kernel_receipt.XXXXXX")"
python3 -c '
import json, sys
with open("examples/tinyquery/stage0_receipt.json") as f:
    d = json.load(f)
d.pop("dual_kernel", None)
with open(sys.argv[1], "w") as f:
    json.dump(d, f)
' "$NO_DK_RECEIPT"

expect_reject "neg_audit_missing_dual_kernel" "dual_kernel" \
  "$LEADIN" audit --receipts="$NO_DK_RECEIPT"
rm -f "$NO_DK_RECEIPT"

FORGED_PROPEXT="$(mktemp "${TMPDIR:-/tmp}/forged_propext.XXXXXX")"
cat >"$FORGED_PROPEXT" <<'EOF'
1 #NS 0 False
2 #NS 0 propext
1 #EC 1
#AX 2 1
EOF
expect_reject "neg_odin_kernel_forged_propext" "ODIN-KERNEL REJECTED" \
  "$ROOT/build/odin-kernel" "$FORGED_PROPEXT"
rm -f "$FORGED_PROPEXT"

CYCLIC_THM="$(mktemp "${TMPDIR:-/tmp}/cyclic_thm.XXXXXX")"
cat >"$CYCLIC_THM" <<'EOF'
1 #NS 0 False
2 #NS 0 test
3 #NS 2 bad
1 #EC 1
2 #EC 3
#THM 3 1 2
EOF
expect_reject "neg_odin_kernel_cyclic_thm" "ODIN-KERNEL REJECTED" \
  "$ROOT/build/odin-kernel" "$CYCLIC_THM"
rm -f "$CYCLIC_THM"

echo "ALL NEGATIVE TESTS PASSED (REJECTED AS EXPECTED)."
