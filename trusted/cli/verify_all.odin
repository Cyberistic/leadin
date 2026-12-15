package main

import "core:encoding/json"
import "core:fmt"
import "core:os"
import "core:strconv"
import "core:strings"
import "core:time"

// verify-all: fail-closed TCB/preflight, one sandboxed Lake build, receipt
// hash checks, one batched Seatbelt leadin-audit + LDX1 union export, and one
// parallel Seatbelt odin-kernel verification across all audited theorems.

Batch_Receipt :: struct {
	proof_mod:     string,
	captured_mods: []string,
	spec_mods:     []string,
	theorems:      []string,
	thm_count:     int,
}

verify_and_extract_receipt :: proc(rp, live_tcb_sha: string) -> (Batch_Receipt, string) {
	summary, rerr := verify_receipt_file(rp, live_tcb_sha)
	if rerr != "" {
		return {}, rerr
	}

	data, err := os.read_entire_file(rp, context.allocator)
	if err != nil {
		return {}, fmt.tprintf("cannot read receipt '%s': %v", rp, err)
	}
	val, perr := json.parse(data)
	if perr != .None {
		return {}, fmt.tprintf("invalid JSON in receipt '%s': %v", rp, perr)
	}
	root, rok := val.(json.Object)
	if !rok {
		return {}, fmt.tprintf("receipt '%s': top-level JSON must be object", rp)
	}

	proof_mod, pmok := root["proof_module"].(json.String)
	if !pmok || proof_mod == "" {
		return {}, fmt.tprintf("receipt '%s': missing proof_module", rp)
	}

	audit_obj, aok := root["audit"].(json.Object)
	if !aok {
		return {}, fmt.tprintf("receipt '%s': missing audit object", rp)
	}

	captured_mods: [dynamic]string
	if cms, cok := audit_obj["captured_modules"].(json.Array); cok && len(cms) > 0 {
		for cm_val in cms {
			cm, cmok := cm_val.(json.String)
			if !cmok || cm == "" {
				return {}, fmt.tprintf("receipt '%s': invalid audit.captured_modules entry", rp)
			}
			append(&captured_mods, cm)
		}
	} else if cm_top, ctok := root["captured_module"].(json.String); ctok && cm_top != "" {
		append(&captured_mods, cm_top)
	} else {
		return {}, fmt.tprintf("receipt '%s': missing captured_module", rp)
	}

	spec_mods: [dynamic]string
	sms, smok := audit_obj["spec_modules"].(json.Array)
	if !smok {
		return {}, fmt.tprintf("receipt '%s': missing audit.spec_modules array", rp)
	}
	for sm_val in sms {
		sm, smok2 := sm_val.(json.String)
		if !smok2 {
			return {}, fmt.tprintf("receipt '%s': invalid audit.spec_modules entry", rp)
		}
		append(&spec_mods, sm)
	}

	theorems: [dynamic]string
	thms, thok := audit_obj["theorems"].(json.Array)
	if !thok || len(thms) == 0 {
		return {}, fmt.tprintf("receipt '%s': missing audit.theorems array", rp)
	}
	for t_val in thms {
		t_obj, tok := t_val.(json.Object)
		if !tok {
			return {}, fmt.tprintf("receipt '%s': invalid theorem entry", rp)
		}
		t_name, nok := t_obj["name"].(json.String)
		if !nok || t_name == "" {
			return {}, fmt.tprintf("receipt '%s': theorem entry missing name", rp)
		}
		append(&theorems, t_name)
	}

	return Batch_Receipt{
		proof_mod     = proof_mod,
		captured_mods = captured_mods[:],
		spec_mods     = spec_mods[:],
		theorems      = theorems[:],
		thm_count     = summary.theorems,
	}, ""
}

run_verify_all :: proc(args: []string) -> int {
	start := time.tick_now()
	jobs := 8
	receipts: [dynamic]string
	has_receipts_arg := false

	for arg in args {
		if strings.has_prefix(arg, "--jobs=") {
			n, ok := strconv.parse_int(arg[len("--jobs="):], 10)
			if !ok {
				fmt.eprintfln("error: invalid --jobs value: %s", arg[len("--jobs="):])
				return 1
			}
			jobs = n
		} else if strings.has_prefix(arg, "--receipts=") {
			has_receipts_arg = true
			for p in split_csv(arg[len("--receipts="):]) {
				append(&receipts, p)
			}
		} else {
			fmt.eprintfln("error: unknown verify-all argument: %s", arg)
			return 1
		}
	}
	if jobs < 1 {
		jobs = 1
	}
	if jobs > 16 {
		jobs = 16
	}

	if !has_receipts_arg {
		if rerr := collect_default_receipts(&receipts); rerr != "" {
			fmt.eprintfln("VERIFY-ALL FAILED: %s", rerr)
			return 1
		}
	}
	if len(receipts) == 0 {
		fmt.eprintln("VERIFY-ALL FAILED: no receipt files found")
		return 1
	}

	// Step 1: fail-closed TCB boundaries + preflight (same scan as run_audit).
	if terr := audit_tcb_boundaries(); terr != "" {
		fmt.eprintfln("VERIFY-ALL FAILED (TCB boundary): %s", terr)
		return 1
	}
	scan_paths: [dynamic]string
	if cerr := collect_workspace_lean_files(&scan_paths); cerr != "" {
		fmt.eprintfln("VERIFY-ALL FAILED (scan): %s", cerr)
		return 1
	}
	for p in scan_paths {
		if perr := preflight_lean_file(p); perr != "" {
			fmt.eprintfln("VERIFY-ALL FAILED (preflight): %s", perr)
			return 1
		}
	}

	live_tcb_sha, _ := hash_tcb_files()

	// Step 2: one sandboxed Lake build of all proof libraries + auditor.
	build_start := time.tick_now()
	build_args: [dynamic]string
	append(&build_args, "lake", "build", "TinyQueryVerified", "leadin-audit", "leadin-export")
	if os.exists("examples/zkp/ZkpVerified.lean") {
		append(&build_args, "ZkpVerified")
	}
	if os.exists("examples/crypto/CryptoVerified.lean") {
		append(&build_args, "CryptoVerified")
	}
	if os.exists("examples/bb5/BB5Verified.lean") {
		append(&build_args, "BB5Verified")
	}
	if os.exists("examples/quantum/QuantumVerified.lean") {
		append(&build_args, "QuantumVerified")
	}
	if os.exists("examples/es/ESVerified.lean") {
		append(&build_args, "ESVerified")
	}
	build_cmd := wrap_sandboxed_cmd(build_args[:])
	bstate, bstdout, bstderr, berr := os.process_exec(os.Process_Desc{command = build_cmd}, context.allocator)
	build_ms := int(time.tick_since(build_start) / time.Millisecond)
	if berr != nil || bstate.exit_code != 0 {
		fmt.eprintfln("VERIFY-ALL FAILED (lake build): exit=%d err=%v", bstate.exit_code, berr)
		if len(bstdout) > 0 { fmt.eprintln(string(bstdout)) }
		if len(bstderr) > 0 { fmt.eprintln(string(bstderr)) }
		return 1
	}

	// Step 3: verify all receipt hashes/metadata, then run one batched Seatbelt
	// Lean audit + union LDX1 export and one parallel odin-kernel check.
	entries := make([dynamic]Batch_Receipt, 0, len(receipts))
	failed := 0
	total_thms := 0
	for rp in receipts {
		entry, eerr := verify_and_extract_receipt(rp, live_tcb_sha)
		if eerr != "" {
			fmt.eprintfln("VERIFY-ALL FAILED (receipt %s): %s", rp, eerr)
			failed += 1
		} else {
			append(&entries, entry)
			total_thms += entry.thm_count
		}
	}
	if failed > 0 {
		return 1
	}

	if !os.exists(".lake/build/bin/leadin-audit") {
		fmt.eprintln("VERIFY-ALL FAILED: missing .lake/build/bin/leadin-audit")
		return 1
	}
	if !os.exists("build/odin-kernel") {
		fmt.eprintln("VERIFY-ALL FAILED: missing build/odin-kernel")
		return 1
	}

	manifest_sb := strings.builder_make()
	seen_thm := make(map[string]bool)
	unique_thms: [dynamic]string
	for entry in entries {
		strings.write_string(&manifest_sb, entry.proof_mod)
		strings.write_byte(&manifest_sb, '\t')
		strings.write_string(&manifest_sb, strings.join(entry.captured_mods, ","))
		strings.write_byte(&manifest_sb, '\t')
		strings.write_string(&manifest_sb, strings.join(entry.spec_mods, ","))
		strings.write_byte(&manifest_sb, '\t')
		strings.write_string(&manifest_sb, strings.join(entry.theorems, ","))
		strings.write_byte(&manifest_sb, '\n')
		for thm in entry.theorems {
			if !(thm in seen_thm) {
				seen_thm[thm] = true
				append(&unique_thms, thm)
			}
		}
	}

	pid := os.get_pid()
	manifest_path := fmt.tprintf("/private/tmp/leadin_batch_%d.tsv", pid)
	defer os.remove(manifest_path)
	if werr := os.write_entire_file(manifest_path, transmute([]u8)strings.to_string(manifest_sb)); werr != nil {
		fmt.eprintfln("VERIFY-ALL FAILED: cannot write batch manifest %s: %v", manifest_path, werr)
		return 1
	}

	ldx_path := fmt.tprintf("/private/tmp/leadin_batch_%d.ldx", pid)
	defer os.remove(ldx_path)

	lean_env, _ := resolve_lean_env()
	audit_start := time.tick_now()
	audit_cmd: [dynamic]string
	if len(lean_env) > 0 {
		append(&audit_cmd, ".lake/build/bin/leadin-audit")
	} else {
		append(&audit_cmd, "lake", "env", ".lake/build/bin/leadin-audit")
	}
	append(&audit_cmd, fmt.tprintf("--batch=%s", manifest_path), fmt.tprintf("--export-ldx=%s", ldx_path))
	astate, astdout, astderr, aerr := os.process_exec(
		os.Process_Desc{command = wrap_sandboxed_cmd(audit_cmd[:]), env = lean_env},
		context.allocator,
	)
	audit_export_ms := int(time.tick_since(audit_start) / time.Millisecond)
	if aerr != nil || astate.exit_code != 0 {
		fmt.eprintfln("VERIFY-ALL FAILED (batch leadin-audit): exit=%d err=%v", astate.exit_code, aerr)
		if len(astdout) > 0 { fmt.eprintln(string(astdout)) }
		if len(astderr) > 0 { fmt.eprintln(string(astderr)) }
		return 1
	}

	thms_csv := strings.join(unique_thms[:], ",")
	k_start := time.tick_now()
	k_cmd := []string{
		"build/odin-kernel",
		ldx_path,
		fmt.tprintf("--check-thm=%s", thms_csv),
		fmt.tprintf("--jobs=%d", jobs),
	}
	kstate, kstdout, kstderr, kerr := os.process_exec(
		os.Process_Desc{command = wrap_sandboxed_cmd(k_cmd)},
		context.allocator,
	)
	odin_kernel_ms := int(time.tick_since(k_start) / time.Millisecond)
	if kerr != nil || kstate.exit_code != 0 {
		fmt.eprintfln("VERIFY-ALL FAILED (odin-kernel): exit=%d err=%v", kstate.exit_code, kerr)
		if len(kstdout) > 0 { fmt.eprintln(string(kstdout)) }
		if len(kstderr) > 0 { fmt.eprintln(string(kstderr)) }
		return 1
	}
	dk, ok := parse_odin_kernel_ok(string(kstdout))
	if !ok {
		fmt.eprintfln("VERIFY-ALL FAILED: unexpected odin-kernel output: %s", strings.trim_space(string(kstdout)))
		return 1
	}
	if dk.checked_theorems < len(unique_thms) {
		fmt.eprintfln("VERIFY-ALL FAILED: odin-kernel checked %d theorems < requested %d", dk.checked_theorems, len(unique_thms))
		return 1
	}

	total_ms := int(time.tick_since(start) / time.Millisecond)
	fmt.printfln("VERIFY-ALL OK: %d receipt(s) freshly built & dual-kernel-audited (%d theorems, %d decls, sandbox=%s, jobs=%d, build=%dms, audit_export=%dms, odin_kernel=%dms, total=%dms)",
		len(receipts), total_thms, dk.checked_decls, sandbox_name(), jobs, build_ms, audit_export_ms, odin_kernel_ms, total_ms)
	return 0
}
