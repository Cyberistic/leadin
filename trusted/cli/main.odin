package main

import chash "core:crypto/hash"
import "core:encoding/hex"
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"
import "core:sync"
import "core:time"
import capture "../odin-capture"

main :: proc() {
	if len(os.args) < 2 {
		print_usage()
		os.exit(1)
	}
	cmd := os.args[1]
	switch cmd {
	case "capture":
		os.exit(run_capture(os.args[2:]))
	case "verify":
		os.exit(run_verify(os.args[2:]))
	case "audit":
		os.exit(run_audit(os.args[2:]))
	case "verify-all":
		os.exit(run_verify_all(os.args[2:]))
	case:
		fmt.eprintfln("unknown subcommand: %s", cmd)
		print_usage()
		os.exit(1)
	}
}

print_usage :: proc() {
	fmt.eprintln("usage:")
	fmt.eprintln("  leadin capture <file.odin> --procs=p1,p2 [--extra=alias:path.odin] [--mono=K=V,...] [--profile=scalar|sep-heap] [--certify-ir] [--total-folds] --module=<Mod> --out=<file.lean>")
	fmt.eprintln("  leadin verify --source=<file.odin> --procs=p1,p2 [--extra=alias:path.odin] [--mono=K=V,...] [--profile=scalar|sep-heap] [--certify-ir] [--total-folds] --captured-out=<file.lean> --captured-mod=<Mod> [--spec-mod=<Mod>] --proof-mod=<Mod> --theorems=t1,t2 --receipt=<file.json>")
	fmt.eprintln("  leadin audit [--receipts=r1.json,r2.json]")
	fmt.eprintln("  leadin verify-all [--jobs=N] [--receipts=r1.json,r2.json]")
}

parse_extra :: proc(val: string) -> (capture.Extra_Source, bool) {
	colon := strings.index_byte(val, ':')
	if colon <= 0 || colon+1 >= len(val) {
		return {}, false
	}
	return capture.Extra_Source{
		alias = val[:colon],
		path  = val[colon+1:],
	}, true
}

split_csv :: proc(val: string) -> []string {
	parts := strings.split(val, ",")
	out: [dynamic]string
	for p in parts {
		t := strings.trim_space(p)
		if t != "" {
			append(&out, t)
		}
	}
	return out[:]
}

ensure_parent_dir :: proc(path: string) -> bool {
	dir := os.dir(path)
	if dir == "" || dir == "." || os.exists(dir) {
		return true
	}
	err := os.mkdir_all(dir)
	if err != nil && err != .Exist {
		fmt.eprintfln("error: mkdir_all(%s) failed: %v", dir, err)
		return false
	}
	return true
}

run_capture :: proc(args: []string) -> int {
	source_path := ""
	module_name := ""
	out_path := ""
	profile := "scalar"
	certify_ir := false
	total_folds := false
	procs: [dynamic]string
	extras: [dynamic]capture.Extra_Source
	mono_args: [dynamic]string

	for arg in args {
		if strings.has_prefix(arg, "--procs=") {
			for p in split_csv(arg[len("--procs="):]) { append(&procs, p) }
		} else if strings.has_prefix(arg, "--extra=") {
			ex, ok := parse_extra(arg[len("--extra="):])
			if !ok {
				fmt.eprintfln("error: invalid --extra format (expected alias:path): %s", arg)
				return 1
			}
			append(&extras, ex)
		} else if strings.has_prefix(arg, "--mono=") {
			for m in split_csv(arg[len("--mono="):]) { append(&mono_args, m) }
		} else if strings.has_prefix(arg, "--module=") {
			module_name = arg[len("--module="):]
		} else if strings.has_prefix(arg, "--profile=") {
			profile = arg[len("--profile="):]
		} else if strings.has_prefix(arg, "--out=") {
			out_path = arg[len("--out="):]
		} else if arg == "--certify-ir" {
			certify_ir = true
		} else if arg == "--total-folds" {
			total_folds = true
		} else if !strings.has_prefix(arg, "--") && source_path == "" {
			source_path = arg
		} else {
			fmt.eprintfln("error: unknown argument: %s", arg)
			return 1
		}
	}

	if profile != "scalar" && profile != "sep-heap" {
		fmt.eprintfln("error: invalid --profile value: %s (expected scalar or sep-heap)", profile)
		return 1
	}

	if source_path == "" || module_name == "" || out_path == "" || len(procs) == 0 {
		fmt.eprintln("error: capture requires <file.odin>, --procs=..., --module=..., --out=...")
		return 1
	}

	res, err := capture.capture(capture.Capture_Request{
		source_path   = source_path,
		extra_sources = extras[:],
		procs         = procs[:],
		mono_args     = mono_args[:],
		module_name   = module_name,
		sep_heap      = profile == "sep-heap",
		certify_ir    = certify_ir,
		total_folds   = total_folds,
	})
	if err != "" {
		fmt.eprintfln("CAPTURE FAILED: %s", err)
		return 1
	}

	if !ensure_parent_dir(out_path) {
		return 1
	}
	werr := os.write_entire_file(out_path, transmute([]u8)res.lean_source)
	if werr != nil {
		fmt.eprintfln("error: failed to write %s: %v", out_path, werr)
		return 1
	}

	fmt.printfln("captured %d proc(s) -> %s", len(res.captured_procs), out_path)
	for h in res.source_hashes {
		fmt.printfln("  source %s sha256=%s", h.path, h.sha256)
	}
	return 0
}

run_verify :: proc(args: []string) -> int {
	start := time.tick_now()
	source_path := ""
	captured_out := ""
	captured_mod := ""
	proof_mod := ""
	receipt_path := ""
	profile := "scalar"
	certify_ir := false
	total_folds := false
	procs: [dynamic]string
	extras: [dynamic]capture.Extra_Source
	mono_args: [dynamic]string
	spec_mods: [dynamic]string
	theorems: [dynamic]string

	for arg in args {
		if strings.has_prefix(arg, "--source=") {
			source_path = arg[len("--source="):]
		} else if strings.has_prefix(arg, "--procs=") {
			for p in split_csv(arg[len("--procs="):]) { append(&procs, p) }
		} else if strings.has_prefix(arg, "--extra=") {
			ex, ok := parse_extra(arg[len("--extra="):])
			if !ok {
				fmt.eprintfln("error: invalid --extra format: %s", arg)
				return 1
			}
			append(&extras, ex)
		} else if strings.has_prefix(arg, "--mono=") {
			for m in split_csv(arg[len("--mono="):]) { append(&mono_args, m) }
		} else if strings.has_prefix(arg, "--captured-out=") {
			captured_out = arg[len("--captured-out="):]
		} else if strings.has_prefix(arg, "--captured-mod=") {
			captured_mod = arg[len("--captured-mod="):]
		} else if strings.has_prefix(arg, "--spec-mod=") {
			append(&spec_mods, arg[len("--spec-mod="):])
		} else if strings.has_prefix(arg, "--proof-mod=") {
			proof_mod = arg[len("--proof-mod="):]
		} else if strings.has_prefix(arg, "--theorems=") {
			for t in split_csv(arg[len("--theorems="):]) { append(&theorems, t) }
		} else if strings.has_prefix(arg, "--receipt=") {
			receipt_path = arg[len("--receipt="):]
		} else if strings.has_prefix(arg, "--profile=") {
			profile = arg[len("--profile="):]
		} else if arg == "--certify-ir" {
			certify_ir = true
		} else if arg == "--total-folds" {
			total_folds = true
		} else {
			fmt.eprintfln("error: unknown argument: %s", arg)
			return 1
		}
	}

	if profile != "scalar" && profile != "sep-heap" {
		fmt.eprintfln("error: invalid --profile value: %s (expected scalar or sep-heap)", profile)
		return 1
	}

	if source_path == "" || captured_out == "" || captured_mod == "" || proof_mod == "" || len(procs) == 0 || len(theorems) == 0 {
		fmt.eprintln("error: verify requires --source, --procs, --captured-out, --captured-mod, --proof-mod, --theorems")
		return 1
	}

	res, cerr := capture.capture(capture.Capture_Request{
		source_path   = source_path,
		extra_sources = extras[:],
		procs         = procs[:],
		mono_args     = mono_args[:],
		module_name   = captured_mod,
		sep_heap      = profile == "sep-heap",
		certify_ir    = certify_ir,
		total_folds   = total_folds,
	})
	if cerr != "" {
		fmt.eprintfln("VERIFY FAILED (capture): %s", cerr)
		return 1
	}

	// Pre-elaboration syntactic preflight BEFORE invoking `lake build` (fail-closed, non-bypassable).
	if pferr := preflight_for_verify(proof_mod, spec_mods[:]); pferr != "" {
		fmt.eprintfln("VERIFY FAILED (preflight): %s", pferr)
		return 1
	}

	// Write captured file only if missing or content changed so Lake cache stays warm.
	need_write := true
	if existing, rerr := os.read_entire_file(captured_out, context.allocator); rerr == nil {
		if string(existing) == res.lean_source {
			need_write = false
		}
	}
	if need_write {
		if !ensure_parent_dir(captured_out) {
			return 1
		}
		if werr := os.write_entire_file(captured_out, transmute([]u8)res.lean_source); werr != nil {
			fmt.eprintfln("VERIFY FAILED: cannot write %s: %v", captured_out, werr)
			return 1
		}
	}

	cap_digest: [32]u8
	chash.hash_string_to_buffer(.SHA256, res.lean_source, cap_digest[:])
	captured_sha256 := string(hex.encode(cap_digest[:]))

	// Step 2: Run `lake build <proof_mod> leadin-audit leadin-export`
	build_cmd := wrap_sandboxed_cmd([]string{"lake", "build", proof_mod, "leadin-audit", "leadin-export"})
	bstate, bstdout, bstderr, berr := os.process_exec(os.Process_Desc{command = build_cmd}, context.allocator)
	if berr != nil || bstate.exit_code != 0 {
		fmt.eprintfln("VERIFY FAILED (lake build): exit=%d err=%v", bstate.exit_code, berr)
		if len(bstdout) > 0 { fmt.eprintln(string(bstdout)) }
		if len(bstderr) > 0 { fmt.eprintln(string(bstderr)) }
		return 1
	}

	// Step 3: Combined sandboxed Lean kernel audit + binary LDX1 export + Odin dual-kernel replay
	lean_env, _ := resolve_lean_env()
	audit_json, dk_res, dk_err := run_audit_and_dual_kernel(proof_mod, []string{captured_mod}, spec_mods[:], theorems[:], 0, lean_env)
	if dk_err != "" {
		fmt.eprintfln("VERIFY FAILED (audit/dual-kernel): %s", dk_err)
		return 1
	}

	// Step 4: Hash TCB files + capture toolchain versions
	tcb_sha256, tcb_files_json := hash_tcb_files()
	odin_ver := run_version_cmd([]string{"odin", "version"})
	lean_ver := read_trimmed_file("lean-toolchain")

	proof_file, pok := module_to_lean_path(proof_mod)
	if !pok {
		fmt.eprintfln("VERIFY FAILED: cannot map proof module '%s' to a Lean file", proof_mod)
		return 1
	}
	proof_sha256, pserr := sha256_file(proof_file)
	if pserr != "" {
		fmt.eprintfln("VERIFY FAILED: %s", pserr)
		return 1
	}

	spec_sb := strings.builder_make()
	strings.write_byte(&spec_sb, '[')
	for sm, i in spec_mods {
		sp_path, sok := module_to_lean_path(sm)
		if !sok {
			fmt.eprintfln("VERIFY FAILED: cannot map spec module '%s' to a Lean file", sm)
			return 1
		}
		sp_sha, sserr := sha256_file(sp_path)
		if sserr != "" {
			fmt.eprintfln("VERIFY FAILED: %s", sserr)
			return 1
		}
		if i > 0 { strings.write_byte(&spec_sb, ',') }
		strings.write_string(&spec_sb, "{\"path\": \"")
		strings.write_string(&spec_sb, json_escape(sp_path))
		strings.write_string(&spec_sb, "\", \"sha256\": \"")
		strings.write_string(&spec_sb, sp_sha)
		strings.write_string(&spec_sb, "\"}")
	}
	strings.write_byte(&spec_sb, ']')
	spec_files_json := strings.to_string(spec_sb)

	receipt := build_receipt_json(
		source_path,
		res,
		captured_mod,
		captured_out,
		captured_sha256,
		proof_mod,
		proof_file,
		proof_sha256,
		spec_files_json,
		tcb_sha256,
		tcb_files_json,
		odin_ver,
		lean_ver,
		audit_json,
		dk_res,
		sandbox_name(),
	)

	if receipt_path != "" {
		if !ensure_parent_dir(receipt_path) {
			return 1
		}
		if werr := os.write_entire_file(receipt_path, transmute([]u8)receipt); werr != nil {
			fmt.eprintfln("VERIFY FAILED: cannot write receipt %s: %v", receipt_path, werr)
			return 1
		}
	}

	elapsed_ms := int(time.tick_since(start) / time.Millisecond)
	fmt.printfln("VERIFIED %s (%d theorem(s), 0 sorry, 0 custom axioms, %dms)", proof_mod, len(theorems), elapsed_ms)
	if receipt_path != "" {
		fmt.printfln("  receipt -> %s", receipt_path)
	}
	return 0
}

run_version_cmd :: proc(cmd: []string) -> string {
	st, out, _, err := os.process_exec(os.Process_Desc{command = cmd}, context.allocator)
	if err != nil || st.exit_code != 0 {
		return "unknown"
	}
	return strings.trim_space(string(out))
}

read_trimmed_file :: proc(path: string) -> string {
	data, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return "unknown"
	}
	return strings.trim_space(string(data))
}

hash_tcb_files :: proc() -> (combined_sha: string, files_json: string) {
	dirs := []string{
		"trusted/odin-capture",
		"trusted/odin-kernel",
		"trusted/cli",
		"trusted/lean",
		"trusted/lean/LeadinTrusted",
	}
	paths: [dynamic]string
	for d in dirs {
		infos, err := os.read_all_directory_by_path(d, context.allocator)
		if err != nil {
			continue
		}
		for fi in infos {
			if fi.type != .Regular { continue }
			if strings.has_suffix(fi.name, ".odin") || strings.has_suffix(fi.name, ".lean") {
				append(&paths, fmt.tprintf("%s/%s", d, fi.name))
			}
		}
	}
	slice.sort(paths[:])

	ctx: chash.Context
	chash.init(&ctx, .SHA256)

	jsb := strings.builder_make()
	strings.write_byte(&jsb, '[')
	for p, i in paths {
		data, err := os.read_entire_file(p, context.allocator)
		if err != nil { continue }
		d: [32]u8
		chash.hash_bytes_to_buffer(.SHA256, data, d[:])
		sha := string(hex.encode(d[:]))
		chash.update(&ctx, transmute([]u8)p)
		chash.update(&ctx, transmute([]u8)sha)
		if i > 0 { strings.write_byte(&jsb, ',') }
		strings.write_string(&jsb, "{\"path\":\"")
		strings.write_string(&jsb, json_escape(p))
		strings.write_string(&jsb, "\",\"sha256\":\"")
		strings.write_string(&jsb, sha)
		strings.write_string(&jsb, "\"}")
	}
	strings.write_byte(&jsb, ']')

	final_d: [32]u8
	chash.final(&ctx, final_d[:])
	return string(hex.encode(final_d[:])), strings.to_string(jsb)
}

json_escape :: proc(s: string) -> string {
	sb := strings.builder_make()
	for i in 0 ..< len(s) {
		c := s[i]
		switch c {
		case '"':  strings.write_string(&sb, "\\\"")
		case '\\': strings.write_string(&sb, "\\\\")
		case '\n': strings.write_string(&sb, "\\n")
		case '\r': strings.write_string(&sb, "\\r")
		case '\t': strings.write_string(&sb, "\\t")
		case:      strings.write_byte(&sb, c)
		}
	}
	return strings.to_string(sb)
}

json_string_array :: proc(items: []string) -> string {
	sb := strings.builder_make()
	strings.write_byte(&sb, '[')
	for it, i in items {
		if i > 0 { strings.write_byte(&sb, ',') }
		fmt.sbprintf(&sb, "\"%s\"", json_escape(it))
	}
	strings.write_byte(&sb, ']')
	return strings.to_string(sb)
}

Dual_Kernel_Result :: struct {
	checked_decls:    int,
	checked_theorems: int,
	axioms:           []string,
}

g_dual_seq: u64 = 0

is_whitelisted_axiom_name :: #force_inline proc(name: string) -> bool {
	return name == "propext" || name == "Classical.choice" || name == "Quot.sound"
}

parse_odin_kernel_ok :: proc(output: string) -> (Dual_Kernel_Result, bool) {
	marker := "ODIN-KERNEL OK: checked "
	idx := strings.index(output, marker)
	if idx < 0 { return {}, false }
	rest := output[idx + len(marker):]
	if nl := strings.index_byte(rest, '\n'); nl >= 0 {
		rest = rest[:nl]
	}

	decl_sep := " decl(s), "
	di := strings.index(rest, decl_sep)
	if di <= 0 { return {}, false }
	decls, dok := strconv.parse_int(strings.trim_space(rest[:di]), 10)
	if !dok || decls < 1 { return {}, false }
	rest = rest[di + len(decl_sep):]

	thm_sep := " theorem(s), axioms=["
	ti := strings.index(rest, thm_sep)
	if ti <= 0 { return {}, false }
	thms, tok := strconv.parse_int(strings.trim_space(rest[:ti]), 10)
	if !tok || thms < 1 { return {}, false }
	rest = rest[ti + len(thm_sep):]

	close_br := strings.index_byte(rest, ']')
	if close_br < 0 { return {}, false }
	ax_csv := rest[:close_br]

	axioms: [dynamic]string
	for raw in strings.split(ax_csv, ",") {
		ax := strings.trim_space(raw)
		if ax == "" { continue }
		if !is_whitelisted_axiom_name(ax) { return {}, false }
		append(&axioms, ax)
	}
	slice.sort(axioms[:])
	return Dual_Kernel_Result{
		checked_decls    = decls,
		checked_theorems = thms,
		axioms           = axioms[:],
	}, true
}

resolve_lean_env :: proc() -> ([]string, bool) {
	st, out, _, err := os.process_exec(os.Process_Desc{command = []string{"lake", "env", "printenv", "LEAN_PATH"}}, context.allocator)
	if err != nil || st.exit_code != 0 { return nil, false }
	lp := strings.trim_space(string(out))
	if lp == "" { return nil, false }
	base_env, eerr := os.environ(context.allocator)
	if eerr != nil { return nil, false }
	out_env := make([dynamic]string, 0, len(base_env) + 1)
	replaced := false
	for entry in base_env {
		if strings.has_prefix(entry, "LEAN_PATH=") {
			append(&out_env, fmt.aprintf("LEAN_PATH=%s", lp))
			replaced = true
		} else {
			append(&out_env, entry)
		}
	}
	if !replaced {
		append(&out_env, fmt.aprintf("LEAN_PATH=%s", lp))
	}
	return out_env[:], true
}

run_audit_and_dual_kernel :: proc(
	proof_mod: string,
	captured_mods: []string,
	spec_mods: []string,
	theorems: []string,
	jobs: int,
	lean_env: []string,
) -> (audit_json: string, dk: Dual_Kernel_Result, err: string) {
	if !os.exists(".lake/build/bin/leadin-audit") {
		return "", {}, "missing .lake/build/bin/leadin-audit"
	}
	if !os.exists("build/odin-kernel") {
		return "", {}, "missing build/odin-kernel"
	}
	if len(theorems) == 0 {
		return "", {}, "verification requires non-empty theorems list"
	}

	seq := sync.atomic_add(&g_dual_seq, 1)
	ldx_path := fmt.tprintf("/private/tmp/leadin_dual_%d_%d.ldx", os.get_pid(), seq)
	defer os.remove(ldx_path)

	thms_csv := strings.join(theorems, ",")
	audit_cmd: [dynamic]string
	if len(lean_env) > 0 {
		append(&audit_cmd, ".lake/build/bin/leadin-audit")
	} else {
		append(&audit_cmd, "lake", "env", ".lake/build/bin/leadin-audit")
	}
	append(&audit_cmd, fmt.tprintf("--proof-mod=%s", proof_mod))
	for cm in captured_mods {
		append(&audit_cmd, fmt.tprintf("--captured-mod=%s", cm))
	}
	for sm in spec_mods {
		append(&audit_cmd, fmt.tprintf("--spec-mod=%s", sm))
	}
	append(&audit_cmd, fmt.tprintf("--theorems=%s", thms_csv))
	append(&audit_cmd, fmt.tprintf("--export-ldx=%s", ldx_path))

	astate, astdout, astderr, aerr := os.process_exec(
		os.Process_Desc{command = wrap_sandboxed_cmd(audit_cmd[:]), env = lean_env},
		context.allocator,
	)
	if aerr != nil || astate.exit_code != 0 {
		return "", {}, fmt.tprintf("leadin-audit failed: exit=%d err=%v\n%s\n%s", astate.exit_code, aerr, string(astdout), string(astderr))
	}
	audit_json = strings.trim_space(string(astdout))

	k_cmd: [dynamic]string
	append(&k_cmd, "build/odin-kernel", ldx_path, fmt.tprintf("--check-thm=%s", thms_csv))
	if jobs > 0 {
		append(&k_cmd, fmt.tprintf("--jobs=%d", jobs))
	}
	kstate, kstdout, kstderr, kerr := os.process_exec(os.Process_Desc{command = wrap_sandboxed_cmd(k_cmd[:])}, context.allocator)
	if kerr != nil || kstate.exit_code != 0 {
		return "", {}, fmt.tprintf("odin-kernel failed: exit=%d err=%v\n%s\n%s", kstate.exit_code, kerr, string(kstdout), string(kstderr))
	}

	res, ok := parse_odin_kernel_ok(string(kstdout))
	if !ok {
		return "", {}, fmt.tprintf("unexpected odin-kernel output: %s", strings.trim_space(string(kstdout)))
	}
	if res.checked_theorems < len(theorems) {
		return "", {}, fmt.tprintf("odin-kernel checked %d theorems < requested %d", res.checked_theorems, len(theorems))
	}
	return audit_json, res, ""
}

build_receipt_json :: proc(
	source_path: string,
	res: capture.Capture_Result,
	captured_mod: string,
	captured_out: string,
	captured_sha256: string,
	proof_mod: string,
	proof_file: string,
	proof_sha256: string,
	spec_files_json: string,
	tcb_sha256: string,
	tcb_files_json: string,
	odin_ver: string,
	lean_ver: string,
	audit_json: string,
	dk: Dual_Kernel_Result,
	sandbox: string,
) -> string {
	sb := strings.builder_make()
	strings.write_string(&sb, "{\n")
	strings.write_string(&sb, "  \"status\": \"verified\",\n")
	strings.write_string(&sb, "  \"preflight\": \"passed\",\n")
	fmt.sbprintf(&sb, "  \"source\": \"%s\",\n", json_escape(source_path))

	strings.write_string(&sb, "  \"sources\": [")
	for h, i in res.source_hashes {
		if i > 0 { strings.write_string(&sb, ", ") }
		strings.write_string(&sb, "{\"path\": \"")
		strings.write_string(&sb, json_escape(h.path))
		strings.write_string(&sb, "\", \"sha256\": \"")
		strings.write_string(&sb, h.sha256)
		strings.write_string(&sb, "\"}")
	}
	strings.write_string(&sb, "],\n")

	fmt.sbprintf(&sb, "  \"captured_module\": \"%s\",\n", json_escape(captured_mod))
	fmt.sbprintf(&sb, "  \"captured_file\": \"%s\",\n", json_escape(captured_out))
	fmt.sbprintf(&sb, "  \"captured_sha256\": \"%s\",\n", captured_sha256)
	fmt.sbprintf(&sb, "  \"captured_procs\": %s,\n", json_string_array(res.captured_procs))
	fmt.sbprintf(&sb, "  \"no_bounds_check_sites\": %s,\n", json_string_array(res.no_bounds_check_sites))
	fmt.sbprintf(&sb, "  \"proof_module\": \"%s\",\n", json_escape(proof_mod))
	fmt.sbprintf(&sb, "  \"proof_file\": \"%s\",\n", json_escape(proof_file))
	fmt.sbprintf(&sb, "  \"proof_sha256\": \"%s\",\n", proof_sha256)
	fmt.sbprintf(&sb, "  \"spec_files\": %s,\n", spec_files_json)
	fmt.sbprintf(&sb, "  \"tcb_sha256\": \"%s\",\n", tcb_sha256)
	fmt.sbprintf(&sb, "  \"tcb_files\": %s,\n", tcb_files_json)
	fmt.sbprintf(&sb, "  \"odin_version\": \"%s\",\n", json_escape(odin_ver))
	fmt.sbprintf(&sb, "  \"lean_toolchain\": \"%s\",\n", json_escape(lean_ver))
	fmt.sbprintf(&sb, "  \"audit\": %s,\n", audit_json)
	strings.write_string(&sb, "  \"dual_kernel\": {\n")
	strings.write_string(&sb, "    \"kernel\": \"odin-kernel\",\n")
	strings.write_string(&sb, "    \"format\": \"ldx1\",\n")
	strings.write_string(&sb, "    \"status\": \"ok\",\n")
	fmt.sbprintf(&sb, "    \"checked_decls\": %d,\n", dk.checked_decls)
	fmt.sbprintf(&sb, "    \"checked_theorems\": %d,\n", dk.checked_theorems)
	fmt.sbprintf(&sb, "    \"axioms\": %s\n", json_string_array(dk.axioms))
	strings.write_string(&sb, "  },\n")
	strings.write_string(&sb, "  \"taint\": {\n")
	fmt.sbprintf(&sb, "    \"heap_profile\": \"%s\",\n", json_escape(res.heap_profile))
	fmt.sbprintf(&sb, "    \"fuel_bounded_procs\": %s,\n", json_string_array(res.fuel_bounded_procs))
	fmt.sbprintf(&sb, "    \"no_bounds_check_sites\": %s,\n", json_string_array(res.no_bounds_check_sites))
	fmt.sbprintf(&sb, "    \"ir_certified_procs\": %s,\n", json_string_array(res.ir_certified_procs))
	fmt.sbprintf(&sb, "    \"inline_specs\": %s,\n", json_string_array(res.inline_specs))
	fmt.sbprintf(&sb, "    \"opaque_f64_used\": %v,\n", res.opaque_f64_used)
	fmt.sbprintf(&sb, "    \"sandbox\": \"%s\"\n", json_escape(sandbox))
	strings.write_string(&sb, "  }\n")
	strings.write_string(&sb, "}\n")
	return strings.to_string(sb)
}
