package main

import "core:encoding/json"
import "core:fmt"
import "core:os"
import "core:strconv"
import "core:strings"
import "core:thread"
import "core:time"

// verify-all: fail-closed TCB/preflight, one sandboxed Lake build, then a
// parallel per-receipt live re-verification (hash checks via
// verify_receipt_file plus a fresh sandboxed leadin-audit run) across
// worker threads. Each worker writes only its own results[i] slots.

Verify_All_Result :: struct {
	theorems: int,
	err:      string,
}

Verify_All_Worker :: struct {
	receipts:     []string,
	results:      []Verify_All_Result,
	live_tcb_sha: string,
	start:        int,
	step:         int,
}

verify_one_receipt :: proc(rp, live_tcb_sha: string) -> Verify_All_Result {
	summary, rerr := verify_receipt_file(rp, live_tcb_sha)
	if rerr != "" {
		return {err = rerr}
	}

	data, err := os.read_entire_file(rp, context.allocator)
	if err != nil {
		return {err = fmt.tprintf("cannot read receipt '%s': %v", rp, err)}
	}
	val, perr := json.parse(data)
	if perr != .None {
		return {err = fmt.tprintf("invalid JSON in receipt '%s': %v", rp, perr)}
	}
	root, rok := val.(json.Object)
	if !rok {
		return {err = fmt.tprintf("receipt '%s': top-level JSON must be object", rp)}
	}

	proof_mod, pmok := root["proof_module"].(json.String)
	if !pmok || proof_mod == "" {
		return {err = fmt.tprintf("receipt '%s': missing proof_module", rp)}
	}

	audit_obj, aok := root["audit"].(json.Object)
	if !aok {
		return {err = fmt.tprintf("receipt '%s': missing audit object", rp)}
	}

	captured_mods: [dynamic]string
	if cms, cok := audit_obj["captured_modules"].(json.Array); cok && len(cms) > 0 {
		for cm_val in cms {
			cm, cmok := cm_val.(json.String)
			if !cmok || cm == "" {
				return {err = fmt.tprintf("receipt '%s': invalid audit.captured_modules entry", rp)}
			}
			append(&captured_mods, cm)
		}
	} else if cm_top, ctok := root["captured_module"].(json.String); ctok && cm_top != "" {
		append(&captured_mods, cm_top)
	} else {
		return {err = fmt.tprintf("receipt '%s': missing captured_module", rp)}
	}

	spec_mods: [dynamic]string
	sms, smok := audit_obj["spec_modules"].(json.Array)
	if !smok {
		return {err = fmt.tprintf("receipt '%s': missing audit.spec_modules array", rp)}
	}
	for sm_val in sms {
		sm, smok2 := sm_val.(json.String)
		if !smok2 {
			return {err = fmt.tprintf("receipt '%s': invalid audit.spec_modules entry", rp)}
		}
		append(&spec_mods, sm)
	}

	theorems: [dynamic]string
	thms, thok := audit_obj["theorems"].(json.Array)
	if !thok || len(thms) == 0 {
		return {err = fmt.tprintf("receipt '%s': missing audit.theorems array", rp)}
	}
	for t_val in thms {
		t_obj, tok := t_val.(json.Object)
		if !tok {
			return {err = fmt.tprintf("receipt '%s': invalid theorem entry", rp)}
		}
		t_name, nok := t_obj["name"].(json.String)
		if !nok || t_name == "" {
			return {err = fmt.tprintf("receipt '%s': theorem entry missing name", rp)}
		}
		append(&theorems, t_name)
	}

	audit_cmd: [dynamic]string
	append(&audit_cmd, "lake", "env", ".lake/build/bin/leadin-audit")
	append(&audit_cmd, fmt.tprintf("--proof-mod=%s", proof_mod))
	for cm in captured_mods {
		append(&audit_cmd, fmt.tprintf("--captured-mod=%s", cm))
	}
	for sm in spec_mods {
		append(&audit_cmd, fmt.tprintf("--spec-mod=%s", sm))
	}
	append(&audit_cmd, fmt.tprintf("--theorems=%s", strings.join(theorems[:], ",")))

	astate, astdout, astderr, aerr := os.process_exec(os.Process_Desc{command = wrap_sandboxed_cmd(audit_cmd[:])}, context.allocator)
	if aerr != nil || astate.exit_code != 0 {
		return {err = fmt.tprintf("leadin-audit failed for '%s': exit=%d err=%v\n%s\n%s", rp, astate.exit_code, aerr, string(astdout), string(astderr))}
	}
	_, dk_err := run_dual_kernel_check(proof_mod, theorems[:], 2)
	if dk_err != "" {
		return {err = fmt.tprintf("dual-kernel failed for '%s': %s", rp, dk_err)}
	}
	return {theorems = summary.theorems}
}

verify_all_worker :: proc(t: ^thread.Thread) {
	w := cast(^Verify_All_Worker)t.data
	for i := w.start; i < len(w.receipts); i += w.step {
		w.results[i] = verify_one_receipt(w.receipts[i], w.live_tcb_sha)
	}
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

	// Step 2: one sandboxed Lake build of all proof libraries + the auditor.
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
	build_cmd := wrap_sandboxed_cmd(build_args[:])
	bstate, bstdout, bstderr, berr := os.process_exec(os.Process_Desc{command = build_cmd}, context.allocator)
	build_ms := int(time.tick_since(build_start) / time.Millisecond)
	if berr != nil || bstate.exit_code != 0 {
		fmt.eprintfln("VERIFY-ALL FAILED (lake build): exit=%d err=%v", bstate.exit_code, berr)
		if len(bstdout) > 0 { fmt.eprintln(string(bstdout)) }
		if len(bstderr) > 0 { fmt.eprintln(string(bstderr)) }
		return 1
	}

	// Step 3: parallel per-receipt live verification. Worker k strides
	// k, k+nworkers, ... and writes only its own results[i] slots.
	audit_start := time.tick_now()
	workers_n := min(jobs, len(receipts))
	results := make([]Verify_All_Result, len(receipts))
	workers: [dynamic]^Verify_All_Worker
	ths: [dynamic]^thread.Thread
	for widx in 0 ..< workers_n {
		w := new(Verify_All_Worker)
		w^ = Verify_All_Worker{
			receipts     = receipts[:],
			results      = results,
			live_tcb_sha = live_tcb_sha,
			start        = widx,
			step         = workers_n,
		}
		th := thread.create(verify_all_worker)
		if th == nil {
			fmt.eprintln("VERIFY-ALL FAILED: cannot create worker thread")
			return 1
		}
		th.data = rawptr(w)
		append(&workers, w)
		append(&ths, th)
		thread.start(th)
	}
	for th in ths {
		thread.join(th)
		thread.destroy(th)
	}
	for w in workers {
		free(w)
	}
	parallel_ms := int(time.tick_since(audit_start) / time.Millisecond)

	// Step 4: report all failures, else the VERIFY-ALL OK summary.
	total_thms := 0
	failed := 0
	for r, i in results {
		if r.err != "" {
			fmt.eprintfln("VERIFY-ALL FAILED (receipt %s): %s", receipts[i], r.err)
			failed += 1
		} else {
			total_thms += r.theorems
		}
	}
	if failed > 0 {
		return 1
	}

	total_ms := int(time.tick_since(start) / time.Millisecond)
	fmt.printfln("VERIFY-ALL OK: %d receipt(s) freshly built & kernel-audited (%d theorems, sandbox=%s, jobs=%d, build=%dms, parallel_audit=%dms, total=%dms)",
		len(receipts), total_thms, sandbox_name(), jobs, build_ms, parallel_ms, total_ms)
	return 0
}
