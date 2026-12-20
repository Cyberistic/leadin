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

# --- Stage 18-25 TCB soundness guard regressions ---
GUARD_OUT="$(mktemp "${TMPDIR:-/tmp}/leadin_neg_guard.XXXXXX.lean")"
trap 'rm -f "$GUARD_OUT"' EXIT

expect_capture_reject() {
  local name="$1"
  local proc="$2"
  local pattern="$3"
  shift 3
  expect_reject "$name" "$pattern" \
    "$LEADIN" capture tests/negative/neg_guards.odin \
      "$@" \
      --procs="$proc" \
      --module=LeadinNeg.GuardTmp \
      --out="$GUARD_OUT"
}

# 1. resolve_ro_struct: out-of-order / mismatched named fields
expect_capture_reject "neg_ro_struct_out_of_order" "bad_ro_struct_out_of_order" \
  "rodata struct 'RO_OOR' field mismatch: expected 'a'" --profile=sep-heap
expect_capture_reject "neg_ro_struct_mismatched_field" "bad_ro_struct_mismatched_field" \
  "rodata struct 'RO_MISMATCH' field mismatch: expected 'a'" --profile=sep-heap

# 2. Non-top-level defer (inside if / for)
expect_capture_reject "neg_defer_in_if" "bad_defer_in_if" \
  "defer is only supported at top-level procedure scope"
expect_capture_reject "neg_defer_in_for" "bad_defer_in_for" \
  "defer is only supported at top-level procedure scope"

# 3. Short-circuit && / || with mutating RHS
expect_capture_reject "neg_short_circuit_and_mut" "bad_short_circuit_and" \
  "short-circuit '&&' with mutating RHS call is unsupported"
expect_capture_reject "neg_short_circuit_or_mut" "bad_short_circuit_or" \
  "short-circuit '||' with mutating RHS call is unsupported"

# 4. endian.unchecked_put_u32le narrow / wide sub-slice
expect_capture_reject "neg_put_u32le_narrow" "bad_put_u32le_narrow" \
  "unsupported or out-of-bounds slice high bound in endian.unchecked_put_u32le"
expect_capture_reject "neg_put_u32le_wide" "bad_put_u32le_wide" \
  "unsupported or out-of-bounds slice high bound in endian.unchecked_put_u32le"

# 5. mut_slice_off_var re-sliced dst passed to len(dst), dst[i], copy(dst, ...), or callee
expect_capture_reject "neg_reslice_len" "bad_reslice_len" \
  "unsupported use of re-sliced mutable slice 'dst' in declaration"
expect_capture_reject "neg_reslice_index" "bad_reslice_index" \
  "unsupported assignment target using re-sliced mutable slice 'dst'"
expect_capture_reject "neg_reslice_copy" "bad_reslice_copy" \
  "unsupported use of re-sliced mutable slice 'dst' in statement"
expect_capture_reject "neg_reslice_callee" "bad_reslice_callee" \
  "unsupported use of re-sliced mutable slice 'dst' in declaration"

# 6. .OPAQUE unread map / [dynamic] / scalar ^T field: read, write, == comparison, non-zero init
expect_capture_reject "neg_opaque_read_map" "bad_opaque_read_map" \
  "cannot read opaque field 'OpaqueBox.m'"
expect_capture_reject "neg_opaque_read_dyn" "bad_opaque_read_dyn" \
  "cannot read opaque field 'OpaqueBox.dynm'"
expect_capture_reject "neg_opaque_read_ptr" "bad_opaque_read_ptr" \
  "cannot read opaque field 'OpaqueBox.ptr'"
expect_capture_reject "neg_opaque_write_map" "bad_opaque_write_map" \
  "nil literal without pointer type context"
expect_capture_reject "neg_opaque_write_ro_dyn" "bad_opaque_write_ro_dyn" \
  "cannot mutate read-only [dynamic] field 'OpaqueBox.ro_dyn'"
expect_capture_reject "neg_opaque_write_ptr" "bad_opaque_write_ptr" \
  "nil literal without pointer type context"
expect_capture_reject "neg_opaque_eq" "bad_opaque_eq" \
  "comparison on type containing opaque map/dynamic-array field is unsupported"
expect_capture_reject "neg_opaque_init_named" "bad_opaque_init_named" \
  "cannot initialize opaque field 'OpaqueBox.ptr'"
expect_capture_reject "neg_opaque_init_map" "bad_opaque_init_map" \
  "cannot initialize opaque field 'OpaqueBox.m'"
expect_capture_reject "neg_opaque_init_dyn" "bad_opaque_init_dyn" \
  "cannot initialize opaque field 'OpaqueBox.dynm'"

# 7. hoist_mut_expr unsupported transmute(...) (must fail closed, never lower to numeric cast)
expect_capture_reject "neg_hoist_mut_transmute_i64" "bad_hoist_mut_transmute_i64" \
  "unsupported transmute to I64"
expect_capture_reject "neg_hoist_mut_transmute_f64" "bad_hoist_mut_transmute_f64" \
  "call to mutating procedure 'mut_u64' is only supported as a statement or declaration RHS"

# 8. for &w, i in p^: outer-local index shadow, body-decl index shadow, base-array alias, &w, return/break
expect_capture_reject "neg_byref_outer_idx_shadow" "bad_byref_outer_idx_shadow" \
  "by-ref range index variable shadows existing local"
expect_capture_reject "neg_byref_body_idx_shadow" "bad_byref_body_idx_shadow" \
  "by-ref range loop body contains unsupported control flow, base-array aliasing, or address-of element"
expect_capture_reject "neg_byref_base_alias" "bad_byref_base_alias" \
  "by-ref range loop body contains unsupported control flow, base-array aliasing, or address-of element"
expect_capture_reject "neg_byref_addr_elem" "bad_byref_addr_elem" \
  "by-ref range loop body contains unsupported control flow, base-array aliasing, or address-of element"
expect_capture_reject "neg_byref_return" "bad_byref_return" \
  "by-ref range loop body contains unsupported control flow, base-array aliasing, or address-of element"
expect_capture_reject "neg_byref_break" "bad_byref_break" \
  "by-ref range loop body contains unsupported control flow, base-array aliasing, or address-of element"

# 9. strings.fields_iterator(&s): strictly 2-LHS decl/assign only
expect_capture_reject "neg_fields_iter_1lhs_decl" "bad_fields_iter_1lhs_decl" \
  "requested procedure 'fields_iterator' not found"
expect_capture_reject "neg_fields_iter_expr" "bad_fields_iter_expr" \
  "requested procedure 'fields_iterator' not found"
expect_capture_reject "neg_fields_iter_return" "bad_fields_iter_return" \
  "requested procedure 'fields_iterator' not found"

# 10. Nested-block non-deferred delete(dyn) (if / switch) + use-after-delete
expect_capture_reject "neg_delete_dyn_in_if" "bad_delete_dyn_in_if" \
  "unsupported expression statement call"
expect_capture_reject "neg_delete_dyn_in_switch" "bad_delete_dyn_in_switch" \
  "unsupported expression statement call"
expect_capture_reject "neg_delete_dyn_use_after" "bad_delete_dyn_use_after" \
  "delete of dynamic array followed by subsequent use is unsupported (fail-closed)"

# 11. ^[dynamic]T aliasing, by-value [dynamic]T param, 3-arg ..slice spread, nullable slice spread
expect_capture_reject "neg_dyn_two_mut_ptrs" "bad_dyn_two_mut_ptrs" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_dyn_by_value_param" "bad_dyn_by_value_param" \
  "by-value dynamic array parameter is unsupported (fail-closed)"
expect_capture_reject "neg_dyn_spread_3arg" "bad_dyn_spread_3arg" \
  "append spread '..slice' only supports 2-argument form (fail-closed)"
expect_capture_reject "neg_dyn_spread_nullable" "bad_dyn_spread_nullable" \
  "append spread '..slice' requires a non-nullable slice with matching element type (fail-closed)"

# 12. size_of(...) non-scalar: struct, []u8, expr, multi-arg
expect_capture_reject "neg_sizeof_struct" "bad_sizeof_struct" \
  "local constant declarations inside procs are unsupported"
expect_capture_reject "neg_sizeof_slice" "bad_sizeof_slice" \
  "local constant declarations inside procs are unsupported"
expect_capture_reject "neg_sizeof_expr" "bad_sizeof_expr" \
  "local constant declarations inside procs are unsupported"
expect_capture_reject "neg_sizeof_multi_arg" "bad_sizeof_multi_arg" \
  "local constant declarations inside procs are unsupported"

# 13. fmt.tprintf hostile formats
expect_capture_reject "neg_tprintf_percent" "bad_tprintf_percent" \
  "fmt.tprintf '%' format verbs are unsupported (fail-closed)"
expect_capture_reject "neg_tprintf_bad_hex" "bad_tprintf_bad_hex" \
  "fmt.tprintf only supports plain positional {0}..{k} or {k:016x} placeholders"
expect_capture_reject "neg_tprintf_non_literal" "bad_tprintf_non_literal" \
  "fmt.tprintf format must be a compile-time constant string"
expect_capture_reject "neg_tprintf_repeated_call" "bad_tprintf_repeated_call" \
  "fmt.tprintf repeated/reordered placeholders only support pure ident/literal/const arguments (fail-closed)"

# 14. cur_loop_post labeled continue (fail-closed) + positive for init; cond; post { continue }
expect_capture_reject "neg_labeled_continue" "bad_labeled_continue" \
  "labeled continue/fallthrough is unsupported"

if ! "$LEADIN" capture tests/negative/neg_guards.odin \
    --procs=good_for_post_continue \
    --module=LeadinNeg.GuardTmp \
    --out="$GUARD_OUT" >/dev/null 2>&1; then
  echo "FAIL [pos_for_post_continue]: expected clean capture, but capture failed!" >&2
  exit 1
fi
if ! awk '
  /if \(i == \(2 : I64\)\) then do/ { in_if = 1; next }
  in_if && /i := / { saw_post = 1; next }
  in_if && /return LoopStep\.cont/ { if (saw_post) { ok = 1 }; exit }
  END { exit (ok ? 0 : 1) }
' "$GUARD_OUT"; then
  echo "FAIL [pos_for_post_continue]: missing loop post-statement before LoopStep.cont in continue branch" >&2
  cat "$GUARD_OUT" >&2
  exit 1
fi
echo "PASS [pos_for_post_continue]: captured cleanly with post-update before LoopStep.cont"

# 15. Stage 28 guards: make([]T, n), delete(local_slice), Proc_Group, fixed-array arr[:] mut writeback
expect_capture_reject "neg_make_dyn" "bad_make_dyn" \
  "make() only supports plain slice []T or [dynamic]T types (fail-closed)"
expect_capture_reject "neg_make_bad_alloc" "bad_make_bad_alloc" \
  "make() allocator argument must be context.allocator, context.temp_allocator, or an erased allocator parameter (fail-closed)"
expect_capture_reject "neg_make_opaque_elem" "bad_make_opaque_elem" \
  "unsupported element type in make([]T, n) (fail-closed)"
expect_capture_reject "neg_delete_slice_in_if" "bad_delete_slice_in_if" \
  "delete of local slice is only supported immediately before a non-aliasing return (fail-closed)"
expect_capture_reject "neg_delete_slice_use_after" "bad_delete_slice_use_after" \
  "delete of local slice is only supported immediately before a non-aliasing return (fail-closed)"
expect_capture_reject "neg_delete_slice_alias_return" "bad_delete_slice_alias_return" \
  "delete of local slice is only supported immediately before a non-aliasing return (fail-closed)"
expect_capture_reject "neg_delete_param_slice" "bad_delete_param_slice" \
  "unsupported expression statement call"
expect_capture_reject "neg_proc_group_ambig" "bad_proc_group_ambig" \
  "ambiguous overload in proc group 'pg_ambig' (fail-closed)"
expect_capture_reject "neg_proc_group_nomatch" "bad_proc_group_nomatch" \
  "no matching overload in proc group 'pg_ambig' (fail-closed)"
expect_capture_reject "neg_mut_fixed_partial_slice" "bad_mut_fixed_partial_slice" \
  "argument to mutating procedure 'mut_write_u8_slice' must be a mutable local variable or full local fixed-array slice arr[:]"
expect_capture_reject "neg_mut_fixed_alias" "bad_mut_fixed_alias" \
  "aliasing fixed-array slice 'arr[:]' in mutating call to 'mut_write_u8_slice' is unsupported (fail-closed)"

# 16. Stage 28 fmt.aprintf %02d/%04d/%c fail-closed guards
expect_capture_reject "neg_aprintf_percent_d" "bad_aprintf_percent_d" \
  "fmt.tprintf '%' format verbs are unsupported (fail-closed)"
expect_capture_reject "neg_aprintf_percent_03d" "bad_aprintf_percent_03d" \
  "fmt.tprintf '%' format verbs are unsupported (fail-closed)"
expect_capture_reject "neg_aprintf_mixed" "bad_aprintf_mixed" \
  "fmt.tprintf '%' format verbs are unsupported (fail-closed)"
expect_capture_reject "neg_aprintf_bad_char_type" "bad_aprintf_bad_char_type" \
  "fmt.tprintf '%c' requires a u8/byte argument (fail-closed)"
expect_capture_reject "neg_aprintf_bad_pad_type" "bad_aprintf_bad_pad_type" \
  "fmt.tprintf '%02d' requires an i64/i8 argument (fail-closed)"
expect_capture_reject "neg_aprintf_bad_named_arg" "bad_aprintf_bad_named_arg" \
  "fmt.tprintf has unreferenced arguments (fail-closed)"
expect_capture_reject "neg_aprintf_pos_alloc" "bad_aprintf_pos_alloc" \
  "fmt.tprintf has unreferenced arguments (fail-closed)"
expect_capture_reject "neg_aprintf_char_int_lit" "bad_aprintf_char_int_lit" \
  "fmt.tprintf '%c' requires a u8/byte argument (fail-closed)"

# 17. Stage 28 Track 3 fail-closed guards: endian .Big, f32 ops, union #no_nil, slice.reinterpret
expect_capture_reject "neg_endian_put_big" "bad_endian_put_big" \
  "endian.put_i32 only supports .Little byte order (fail-closed)"
expect_capture_reject "neg_endian_get_big" "bad_endian_get_big" \
  "endian.get_i32 only supports .Little byte order (fail-closed)"
expect_capture_reject "neg_f32_arith" "bad_f32_arith" \
  "arithmetic/bitwise ops on f32 are unsupported (fail-closed)"
expect_capture_reject "neg_f32_cmp" "bad_f32_cmp" \
  "comparison on F32 is unsupported (fail-closed)"
expect_capture_reject "neg_union_no_nil" "bad_union_no_nil" \
  "union 'NoNilUnion' with #no_nil tag is unsupported (fail-closed)"
expect_capture_reject "neg_reinterpret_u16" "bad_reinterpret_u16" \
  "slice.reinterpret only supports []byte/[]u8 destination type (fail-closed)"

# 18. Stage 28 Track 4 guards: contains_rune, opaque rawptr/proc, expr size_of, recursive struct/proc, transmute(u64)
expect_capture_reject "neg_contains_rune_dynamic" "bad_contains_rune_dynamic" \
  "strings.contains_rune only supports ASCII rune literals (fail-closed)"
expect_capture_reject "neg_contains_rune_non_ascii" "bad_contains_rune_non_ascii" \
  "strings.contains_rune only supports ASCII rune literals"
expect_capture_reject "neg_read_opaque_rawptr" "bad_read_opaque_rawptr" \
  "cannot read opaque field 'HasOpaqueHandles.ptr'"
expect_capture_reject "neg_read_opaque_proc" "bad_read_opaque_proc" \
  "cannot read opaque field 'HasOpaqueHandles.cb'"
expect_capture_reject "neg_expr_sizeof_packed" "bad_expr_sizeof_packed" \
  "size_of unsupported type 'PackedPair' (fail-closed)"
expect_capture_reject "neg_expr_sizeof_opaque" "bad_expr_sizeof_opaque" \
  "size_of on opaque/recursive/heap struct 'HasOpaqueHandles' is unsupported (fail-closed)"
expect_capture_reject "neg_expr_sizeof_slice" "bad_expr_sizeof_slice" \
  "size_of only supports scalar, string, enum, and plain struct type names (fail-closed)"
expect_capture_reject "neg_mut_recursive_struct" "bad_mut_recursive_struct" \
  "cannot assign to immutable"
expect_capture_reject "neg_construct_recursive_struct" "bad_construct_recursive_struct" \
  "constructing recursive struct 'RecNode' literal is unsupported (fail-closed)"
expect_capture_reject "neg_mut_self_recursive" "bad_mut_self_recursive" \
  "recursive procedure 'bad_mut_self_recursive' with mutable/heap/void signature is unsupported (fail-closed)"
expect_capture_reject "neg_transmute_i64_to_u64" "bad_transmute_i64_to_u64" \
  "unsupported transmute from I64 to u64"
expect_capture_reject "neg_multi_self_ref_struct" "bad_multi_self_ref_struct" \
  "self-recursive struct 'BinRecNode' with >1 read self-pointer fields is unsupported (fail-closed)"
expect_capture_reject "neg_sizeof_shadowed" "bad_sizeof_shadowed" \
  "size_of on shadowed local/parameter 'byte' is unsupported (fail-closed)"
expect_capture_reject "neg_sizeof_callee_shadowed" "bad_sizeof_callee_shadowed" \
  "shadowed size_of identifier is unsupported (fail-closed)"
expect_capture_reject "neg_rec_ptr_mut_alias" "bad_rec_ptr_mut_alias" \
  "recursive struct pointer parameter with mutable pointer/slice parameter is unsupported (aliasing fail-closed)"

# 19. Stage 30 Track 1 guards: acyclic read-only ^OtherStruct fields & local x := &e
expect_capture_reject "neg_ro_ptr_cycle" "bad_ro_ptr_cycle" \
  "recursive struct 'CycA' is unsupported"
expect_capture_reject "neg_ro_ptr_to_rec" "bad_ro_ptr_to_rec" \
  "read-only pointer field 'HasRecPtrField.rec' to self-recursive struct 'RecNode' is unsupported (fail-closed)"
expect_capture_reject "neg_ro_ptr_mut_alias" "bad_ro_ptr_mut_alias" \
  "read-only pointer struct parameter with mutable pointer/slice parameter is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_ro_ptr_mut_field" "bad_ro_ptr_mut_field" \
  "mutation of read-only pointer struct is unsupported (fail-closed)"
expect_capture_reject "neg_ro_ptr_ptr_eq" "bad_ro_ptr_ptr_eq" \
  "pointer equality only supports nil checks"
expect_capture_reject "neg_ro_ptr_struct_eq" "bad_ro_ptr_struct_eq" \
  "comparison on type containing read-only pointer field is unsupported (fail-closed)"
expect_capture_reject "neg_ro_ptr_construct" "bad_ro_ptr_construct" \
  "constructing literal with read-only pointer fields is unsupported (fail-closed)"
expect_capture_reject "neg_ro_ptr_sizeof" "bad_ro_ptr_sizeof" \
  "size_of on opaque/recursive/heap struct 'OuterRo' is unsupported (fail-closed)"
expect_capture_reject "neg_ro_ptr_return" "bad_ro_ptr_return" \
  "returning read-only pointer struct type is unsupported (fail-closed)"
expect_capture_reject "neg_ro_addr_non_decl" "bad_ro_addr_non_decl" \
  "unsupported unary operator '&'"
expect_capture_reject "neg_ro_addr_mut_container" "bad_ro_addr_mut_container" \
  "cannot take read-only address of mutated container 'arr' (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_slice_alias_mut" "bad_ro_addr_slice_alias_mut" \
  "cannot take read-only address of mutated container 'w' (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_mut_elem" "bad_ro_addr_mut_elem" \
  "cannot take read-only address of mutated container 'items' (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_escape_copy" "bad_ro_addr_escape_copy" \
  "cannot copy local read-only address-of binding (fail-closed)"
expect_capture_reject "neg_ro_addr_escape_call" "bad_ro_addr_escape_call" \
  "cannot take read-only address of mutated container 'items' (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_escape_ret" "bad_ro_addr_escape_ret" \
  "cannot return local read-only address-of binding (fail-closed)"
expect_capture_reject "neg_ro_addr_ptr_eq" "bad_ro_addr_ptr_eq" \
  "pointer equality only supports nil checks"
expect_capture_reject "neg_ro_addr_in_mut_proc" "bad_ro_addr_in_mut_proc" \
  "read-only local address-of binding is unsupported in mutating procedure (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_ternary_alias_mut" "bad_ro_addr_ternary_alias_mut" \
  "cannot take read-only address of mutated container 'w' (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_assign_alias_mut" "bad_ro_addr_assign_alias_mut" \
  "cannot take read-only address of mutated container 'w' (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_complit_alias_mut" "bad_ro_addr_complit_alias_mut" \
  "cannot take read-only address of mutated container 'w' (aliasing fail-closed)"
expect_capture_reject "neg_ro_addr_range_alias_mut" "bad_ro_addr_range_alias_mut" \
  "cannot take read-only address of mutated container 'w' (aliasing fail-closed)"
expect_capture_reject "neg_ro_ptr_single_slice_alias_mut" "bad_ro_ptr_single_slice_alias_mut" \
  "mutation of read-only pointer struct is unsupported (fail-closed)"
expect_capture_reject "neg_ro_ptr_dual_slice_alias_mut" "bad_ro_ptr_dual_slice_alias_mut" \
  "mutation of read-only pointer struct is unsupported (fail-closed)"
expect_capture_reject "neg_ro_ptr_call_mut_slice" "bad_ro_ptr_call_mut_slice" \
  "mutation of read-only pointer struct is unsupported (fail-closed)"

# 20. Stage 30 Track 2 guards: make([dynamic]T), clear(&dyn), [dynamic]T return, ^[dynamic]T[:], ro multi-ptr
expect_capture_reject "neg_make_dyn_opaque" "bad_make_dyn_opaque" \
  "unsupported element type in make([dynamic]T, ...) (fail-closed)"
expect_capture_reject "neg_make_dyn_bad_alloc" "bad_make_dyn_bad_alloc" \
  "make() allocator argument must be context.allocator, context.temp_allocator, or an erased allocator parameter (fail-closed)"
expect_capture_reject "neg_make_dyn_5args" "bad_make_dyn_5args" \
  "make([dynamic]T, ...) supports at most 4 arguments (fail-closed)"
expect_capture_reject "neg_make_dyn_u64_len" "bad_make_dyn_u64_len" \
  "make([dynamic]T, ...) length argument must be a lossless i64-representable integer (fail-closed)"
expect_capture_reject "neg_make_dyn_u64_cap" "bad_make_dyn_u64_cap" \
  "make([dynamic]T, ...) capacity argument must be a lossless i64-representable integer (fail-closed)"
expect_capture_reject "neg_make_dyn_bool_len" "bad_make_dyn_bool_len" \
  "make([dynamic]T, ...) length argument must be a lossless i64-representable integer (fail-closed)"
expect_capture_reject "neg_make_dyn_cap_obs" "bad_make_dyn_cap_obs" \
  "requested procedure 'cap' not found"
expect_reject "neg_make_dyn_sep_heap" "make() is unsupported in sep-heap mode (fail-closed)" \
  "$LEADIN" capture tests/negative/neg_guards.odin --profile=sep-heap --procs=bad_make_dyn_cap_obs --module=NegSepDyn --out="$GUARD_OUT"
expect_capture_reject "neg_dyn_alias_copy" "bad_dyn_alias_copy" \
  "aliasing copy of dynamic array into a new local is unsupported (fail-closed)"
expect_capture_reject "neg_dyn_return_slice" "bad_dyn_return_slice" \
  "dynamic array return requires an owned [dynamic]T value (fail-closed)"
expect_capture_reject "neg_dyn_return_field" "bad_dyn_return_field" \
  "dynamic array return requires an owned [dynamic]T value (fail-closed)"
expect_capture_reject "neg_clear_non_addr" "bad_clear_non_addr" \
  "clear() only supports address of a local mutable dynamic array &v (fail-closed)"
expect_capture_reject "neg_clear_slice" "bad_clear_slice" \
  "clear() only supports address of a local mutable dynamic array &v (fail-closed)"
expect_capture_reject "neg_clear_param_ptr" "bad_clear_param_ptr" \
  "clear() only supports address of a local mutable dynamic array &v (fail-closed)"
expect_capture_reject "neg_ptr_dyn_slice_store" "bad_ptr_dyn_slice_store" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_multi_ptr_write" "bad_multi_ptr_write" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_multi_ptr_slice_alias" "bad_multi_ptr_slice_alias" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_multi_ptr_nested_mut" "bad_multi_ptr_nested_mut" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_multi_ptr_eq" "bad_multi_ptr_eq" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_multi_ptr_addr" "bad_multi_ptr_addr" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_multi_ptr_call_escape" "bad_multi_ptr_call_escape" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_ptr_dyn_nested_slice" "bad_ptr_dyn_nested_slice" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_ptr_dyn_ternary_slice" "bad_ptr_dyn_ternary_slice" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_ptr_dyn_deref_slice" "bad_ptr_dyn_deref_slice" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_ptr_dyn_return_nested_slice" "bad_ptr_dyn_return_nested_slice" \
  "returning a sub-slice of a dynamic array is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_local_dyn_slice_view" "bad_local_dyn_slice_view" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_local_dyn_slice_struct_lit" "bad_local_dyn_slice_struct_lit" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_multi_ret_dyn_alias" "bad_multi_ret_dyn_alias" \
  "multi-return containing dynamic array [dynamic]T is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_range_mut_dyn_clear" "bad_range_mut_dyn_clear" \
  "mutating dynamic array 'd' while iterating over it is unsupported (fail-closed)"
expect_capture_reject "neg_range_mut_dyn_index" "bad_range_mut_dyn_index" \
  "mutating dynamic array 'd' while iterating over it is unsupported (fail-closed)"
expect_capture_reject "neg_local_proc_shadow_clear" "bad_local_proc_shadow_clear" \
  "shadowed clear identifier is unsupported (fail-closed)"
expect_capture_reject "neg_local_proc_shadow_make" "bad_local_proc_shadow_make" \
  "shadowed make identifier is unsupported (fail-closed)"

# 21. Stage 30 Track 3 distinct guards: fmt.sbprintf, slice.sort, local dyn aliasing/range
expect_capture_reject "neg_sbprintf_alias" "bad_sbprintf_alias" \
  "fmt.sbprintf cannot alias builder target 'b' in format arguments (fail-closed)"
expect_capture_reject "neg_sbprintf_named" "bad_sbprintf_named" \
  "fmt.sbprintf named arguments are unsupported (fail-closed)"
expect_capture_reject "neg_sbprintf_value" "bad_sbprintf_value" \
  "requested procedure 'sbprintf' not found"
expect_capture_reject "neg_sbprintf_percent" "bad_sbprintf_percent" \
  "fmt.sbprintf '%' format verbs are unsupported (fail-closed)"
expect_capture_reject "neg_sbprintf_repeated_call" "bad_sbprintf_repeated_call" \
  "fmt.sbprintf repeated/reordered placeholders only support pure ident/literal/const arguments (fail-closed)"
expect_capture_reject "neg_sbprintf_shadow_pkg" "bad_sbprintf_shadow_pkg" \
  "shadowed fmt package identifier in fmt.sbprintf is unsupported (fail-closed)"
expect_capture_reject "neg_sort_f64" "bad_sort_f64" \
  "slice.sort only supports strictly-ordered integer and string element types (fail-closed)"
expect_capture_reject "neg_sort_subslice" "bad_sort_subslice" \
  "slice.sort only supports full slice v or v[:] (sub-slices unsupported, fail-closed)"
expect_capture_reject "neg_sort_param" "bad_sort_param" \
  "slice.sort target 's' must be a mutable local [dynamic]T variable (fail-closed)"
expect_capture_reject "neg_sort_struct" "bad_sort_struct" \
  "slice.sort only supports strictly-ordered integer and string element types (fail-closed)"
expect_capture_reject "neg_sort_alias_param" "bad_sort_alias_param" \
  "slice.sort target 'v' must be a mutable local [dynamic]T variable (fail-closed)"
expect_capture_reject "neg_sort_fixed_arr_slice" "bad_sort_fixed_arr_slice" \
  "slice.sort target 'v' must be a mutable local [dynamic]T variable (fail-closed)"
expect_capture_reject "neg_sort_shadow_pkg" "bad_sort_shadow_pkg" \
  "shadowed slice package identifier in slice.sort is unsupported (fail-closed)"
expect_capture_reject "neg_dyn_alias_nested_slice" "bad_dyn_alias_nested_slice" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_dyn_alias_ternary_slice" "bad_dyn_alias_ternary_slice" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_dyn_alias_return" "bad_dyn_alias_return" \
  "returning a sub-slice of a dynamic array is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_dyn_return_subslice" "bad_dyn_return_subslice" \
  "returning a sub-slice of a dynamic array is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_dyn_range_mut_sort" "bad_dyn_range_mut_sort" \
  "mutating dynamic array 'd' while iterating over it is unsupported (fail-closed)"
expect_capture_reject "neg_dyn_range_mut_append" "bad_dyn_range_mut_append" \
  "mutating dynamic array 'd' while iterating over it is unsupported (fail-closed)"
expect_capture_reject "neg_dyn_range_mut_ternary" "bad_dyn_range_mut_ternary" \
  "mutating dynamic array 'd' while iterating over it is unsupported (fail-closed)"
expect_capture_reject "neg_dyn_alias_multi_decl" "bad_dyn_alias_multi_decl" \
  "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)"

# 22. Stage 30 Track 4 guards: overflow_add, raw_data, slice.equal, 2D/i64 heap arrays
expect_capture_reject "neg_raw_data_eq_scalar" "bad_raw_data_eq_scalar" \
  "raw_data pointer comparison requires --profile=sep-heap (fail-closed)"
expect_capture_reject "neg_raw_data_lt_sep" "bad_raw_data_lt_sep" \
  "ordering comparison on raw_data pointers is unsupported (fail-closed)" --profile=sep-heap
expect_capture_reject "neg_raw_data_u8_sep" "bad_raw_data_u8_sep" \
  "raw_data pointer comparison only supports nullable sep-heap []i64 slices (fail-closed)" --profile=sep-heap
expect_capture_reject "neg_slice_equal_scalar" "bad_slice_equal_scalar" \
  "slice.equal expects 2 arguments under --profile=sep-heap (fail-closed)"
expect_capture_reject "neg_slice_equal_u8_sep" "bad_slice_equal_u8_sep" \
  "slice.equal only supports nullable sep-heap []i64 slices (fail-closed)" --profile=sep-heap
expect_capture_reject "neg_overflow_add_i32" "bad_overflow_add_i32" \
  "intrinsics.overflow_add argument 1 type mismatch"
expect_capture_reject "neg_heap_3d_arr_sep" "bad_heap_3d_arr_sep" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)" --profile=sep-heap
expect_capture_reject "neg_heap_2d_i64_sep" "bad_heap_2d_i64_sep" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)" --profile=sep-heap
expect_capture_reject "neg_multi_arr_ptr_scalar" "bad_multi_arr_ptr_scalar" \
  "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)"
expect_capture_reject "neg_mut_nullable_i64_slice_sep" "bad_mut_nullable_i64_slice_sep" \
  "mutation of nullable heap i64 slice is unsupported (fail-closed)" --profile=sep-heap
expect_capture_reject "neg_heap_2d_arr_row_escape_sep" "bad_heap_2d_arr_row_escape_sep" \
  "2D heap array must be indexed with both [row][col] (fail-closed)" --profile=sep-heap
expect_capture_reject "neg_raw_data_shadowed_sep" "bad_raw_data_shadowed_sep" \
  "nil literal without pointer type context" --profile=sep-heap
expect_capture_reject "neg_strings_split_bad_alloc" "bad_strings_split_bad_alloc" \
  "strings.split allocator argument must be context.allocator, context.temp_allocator, or an erased allocator parameter (fail-closed)"
expect_capture_reject "neg_local_const_bad_shift" "bad_local_const_bad_shift" \
  "local constant declarations inside procs are unsupported"
expect_capture_reject "neg_strings_split_empty_sep" "bad_strings_split_empty_sep" \
  "strings.split requires a non-empty compile-time constant separator (fail-closed)"
expect_capture_reject "neg_strings_split_runtime_sep" "bad_strings_split_runtime_sep" \
  "strings.split requires a non-empty compile-time constant separator (fail-closed)"
expect_capture_reject "neg_strings_split_shadow_pkg" "bad_strings_split_shadow_pkg" \
  "shadowed strings package identifier in strings.split is unsupported (fail-closed)"
expect_capture_reject "neg_dyn_return_wrap_copy" "bad_dyn_return_wrap_copy" \
  "returning a sub-slice of a dynamic array is unsupported (aliasing fail-closed)"
expect_capture_reject "neg_dyn_return_wrap_if_assign" "bad_dyn_return_wrap_if_assign" \
  "returning a sub-slice of a dynamic array is unsupported (aliasing fail-closed)"

echo "ALL NEGATIVE TESTS PASSED (REJECTED AS EXPECTED)."
