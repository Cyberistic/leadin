package main

import chash "core:crypto/hash"
import "core:encoding/hex"
import "core:encoding/json"
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"
import "core:time"

@(private)
FORBIDDEN_EXACT_TOKENS := [?]string{
	"axiom",
	"unsafe",
	"implemented_by",
	"extern",
	"macro",
	"macro_rules",
	"syntax",
	"elab",
	"elab_rules",
	"initialize",
	"builtin_initialize",
	"run_meta",
	"run_cmd",
	"#eval",
	"native_decide",
	"sorry",
	"sorryAx",
	"admit",
	"debug.skipKernelTC",
}

@(private)
FORBIDDEN_PREFIX_TOKENS := [?]string{
	"Lean.Elab",
	"Lean.Meta",
	"IO.FS",
	"IO.Process",
}

@(private)
TCB_FORBIDDEN_TOKENS := [?]string{
	"axiom",
	"unsafe",
	"implemented_by",
	"extern",
	"macro",
	"macro_rules",
	"syntax",
	"elab",
	"elab_rules",
	"initialize",
	"builtin_initialize",
	"run_meta",
	"run_cmd",
	"#eval",
	"native_decide",
	"sorry",
	"sorryAx",
	"admit",
	"debug.skipKernelTC",
}

@(private)
is_lean_tok_char :: proc(b: byte) -> bool {
	if (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') {
		return true
	}
	return b == '_' || b == '.' || b == '\'' || b == '#'
}

@(private)
check_token_forbidden :: proc(tok: string, exact_list, prefix_list: []string) -> bool {
	for ex in exact_list {
		if tok == ex {
			return true
		}
	}
	for pfx in prefix_list {
		if strings.has_prefix(tok, pfx) {
			return true
		}
	}
	return false
}

@(private)
scan_lean_file_tokens :: proc(path: string, exact_list, prefix_list: []string) -> string {
	data, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return fmt.tprintf("cannot read Lean source '%s': %v", path, err)
	}
	src := string(data)
	n := len(src)
	i := 0
	line := 1
	block_depth := 0
	in_line_comment := false
	in_string := false

	for i < n {
		c := src[i]
		if c == '\n' {
			in_line_comment = false
			line += 1
			i += 1
			continue
		}
		if in_line_comment {
			i += 1
			continue
		}
		if in_string {
			if c == '\\' && i+1 < n {
				if src[i+1] == '\n' {
					line += 1
				}
				i += 2
				continue
			}
			if c == '"' {
				in_string = false
			}
			i += 1
			continue
		}
		if block_depth > 0 {
			if c == '/' && i+1 < n && src[i+1] == '-' {
				block_depth += 1
				i += 2
				continue
			}
			if c == '-' && i+1 < n && src[i+1] == '/' {
				block_depth -= 1
				i += 2
				continue
			}
			i += 1
			continue
		}

		// Outside comments and strings:
		if c == '-' && i+1 < n && src[i+1] == '-' {
			in_line_comment = true
			i += 2
			continue
		}
		if c == '/' && i+1 < n && src[i+1] == '-' {
			block_depth = 1
			i += 2
			continue
		}
		if c == '"' {
			in_string = true
			i += 1
			continue
		}

		if is_lean_tok_char(c) {
			start := i
			for i < n && is_lean_tok_char(src[i]) {
				i += 1
			}
			tok := strings.trim_right(src[start:i], ".")
			if tok != "" && check_token_forbidden(tok, exact_list, prefix_list) {
				return fmt.tprintf("%s:%d: forbidden token '%s'", path, line, tok)
			}
			continue
		}
		i += 1
	}
	return ""
}

preflight_lean_file :: proc(path: string) -> string {
	return scan_lean_file_tokens(path, FORBIDDEN_EXACT_TOKENS[:], FORBIDDEN_PREFIX_TOKENS[:])
}

module_to_lean_path :: proc(mod_name: string) -> (string, bool) {
	src_dir := ""
	if mod_name == "TinyQueryVerified" || strings.has_prefix(mod_name, "TinyQueryVerified.") {
		src_dir = "examples/tinyquery"
	} else if mod_name == "ZkpVerified" || strings.has_prefix(mod_name, "ZkpVerified.") {
		src_dir = "examples/zkp"
	} else if mod_name == "CryptoVerified" || strings.has_prefix(mod_name, "CryptoVerified.") {
		src_dir = "examples/crypto"
	} else if mod_name == "BB5Verified" || strings.has_prefix(mod_name, "BB5Verified.") {
		src_dir = "examples/bb5"
	} else if mod_name == "QuantumVerified" || strings.has_prefix(mod_name, "QuantumVerified.") {
		src_dir = "examples/quantum"
	} else if mod_name == "ESVerified" || strings.has_prefix(mod_name, "ESVerified.") {
		src_dir = "examples/es"
	} else if mod_name == "LeadinTheory" || strings.has_prefix(mod_name, "LeadinTheory.") {
		src_dir = "theory"
	} else if mod_name == "LeadinNeg" || strings.has_prefix(mod_name, "LeadinNeg.") {
		src_dir = "tests/negative"
	} else if mod_name == "LeadinTrusted" || strings.has_prefix(mod_name, "LeadinTrusted.") {
		src_dir = "trusted/lean"
	} else {
		return "", false
	}
	rel, _ := strings.replace_all(mod_name, ".", "/")
	return fmt.tprintf("%s/%s.lean", src_dir, rel), true
}

@(private)
collect_default_receipts :: proc(out: ^[dynamic]string) -> string {
	dirs := [?]string{"examples/tinyquery", "examples/zkp", "examples/crypto", "examples/bb5", "examples/quantum", "examples/es"}
	for d in dirs {
		if !os.exists(d) { continue }
		infos, err := os.read_all_directory_by_path(d, context.allocator)
		if err != nil {
			return fmt.tprintf("cannot read %s: %v", d, err)
		}
		for fi in infos {
			if fi.type == .Regular && strings.has_suffix(fi.name, "receipt.json") {
				append(out, fmt.tprintf("%s/%s", d, fi.name))
			}
		}
	}
	slice.sort(out[:])
	return ""
}

@(private)
collect_workspace_lean_files :: proc(out: ^[dynamic]string) -> string {
	dirs := [?]string{
		"theory",
		"examples/tinyquery/TinyQueryVerified",
		"examples/zkp/ZkpVerified",
		"examples/crypto/CryptoVerified",
		"examples/bb5/BB5Verified",
		"examples/quantum/QuantumVerified",
		"examples/es/ESVerified",
	}
	for d in dirs {
		if cerr := collect_lean_files(d, out); cerr != "" {
			return cerr
		}
	}
	roots := [?]string{
		"examples/tinyquery/TinyQueryVerified.lean",
		"examples/zkp/ZkpVerified.lean",
		"examples/crypto/CryptoVerified.lean",
		"examples/bb5/BB5Verified.lean",
		"examples/quantum/QuantumVerified.lean",
		"examples/es/ESVerified.lean",
	}
	for r in roots {
		if os.exists(r) {
			append(out, r)
		}
	}
	return ""
}

@(private)
collect_lean_files :: proc(dir: string, out: ^[dynamic]string) -> string {
	if !os.exists(dir) {
		return ""
	}
	infos, err := os.read_all_directory_by_path(dir, context.allocator)
	if err != nil {
		return fmt.tprintf("cannot read directory '%s': %v", dir, err)
	}
	names := make([]os.File_Info, len(infos))
	copy(names, infos)
	slice.sort_by(names, proc(a, b: os.File_Info) -> bool {
		return a.name < b.name
	})
	for fi in names {
		full := fmt.tprintf("%s/%s", dir, fi.name)
		if fi.type == .Directory {
			if cerr := collect_lean_files(full, out); cerr != "" {
				return cerr
			}
		} else if fi.type == .Regular && strings.has_suffix(fi.name, ".lean") {
			append(out, full)
		}
	}
	return ""
}

preflight_for_verify :: proc(proof_mod: string, spec_mods: []string) -> string {
	paths: [dynamic]string

	proof_path, pok := module_to_lean_path(proof_mod)
	if !pok {
		return fmt.tprintf("cannot map proof module '%s' to a workspace Lean file", proof_mod)
	}
	if !os.exists(proof_path) {
		return fmt.tprintf("proof module file not found: %s", proof_path)
	}
	append(&paths, proof_path)

	for sm in spec_mods {
		sp_path, sok := module_to_lean_path(sm)
		if !sok {
			return fmt.tprintf("cannot map spec module '%s' to a workspace Lean file", sm)
		}
		if !os.exists(sp_path) {
			return fmt.tprintf("spec module file not found: %s", sp_path)
		}
		append(&paths, sp_path)
	}

	if cerr := collect_lean_files("theory", &paths); cerr != "" {
		return cerr
	}

	for p in paths {
		if perr := preflight_lean_file(p); perr != "" {
			return perr
		}
	}
	return ""
}

audit_tcb_boundaries :: proc() -> string {
	tcb_lean_files: [dynamic]string
	if cerr := collect_lean_files("trusted/lean", &tcb_lean_files); cerr != "" {
		return cerr
	}
	if len(tcb_lean_files) == 0 {
		return "no Lean files found under trusted/lean"
	}

	for p in tcb_lean_files {
		if terr := scan_lean_file_tokens(p, TCB_FORBIDDEN_TOKENS[:], {}); terr != "" {
			return terr
		}
		data, rerr := os.read_entire_file(p, context.allocator)
		if rerr != nil {
			return fmt.tprintf("cannot read '%s': %v", p, rerr)
		}
		lines := strings.split(string(data), "\n")
		for line_text, idx in lines {
			trimmed := strings.trim_space(line_text)
			if strings.has_prefix(trimmed, "import ") {
				imp := strings.trim_space(trimmed[len("import "):])
				if strings.contains(imp, "LeadinTheory") ||
				   strings.contains(imp, "TinyQueryVerified") ||
				   strings.contains(imp, "ZkpVerified") ||
				   strings.contains(imp, "CryptoVerified") ||
				   strings.contains(imp, "BB5Verified") ||
				   strings.contains(imp, "QuantumVerified") ||
				   strings.contains(imp, "ESVerified") ||
				   strings.contains(imp, "LeadinNeg") {
					return fmt.tprintf("%s:%d: disallowed TCB import '%s'", p, idx+1, trimmed)
				}
			}
		}
	}
	return ""
}

sha256_file :: proc(path: string) -> (string, string) {
	data, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return "", fmt.tprintf("cannot read '%s': %v", path, err)
	}
	digest: [32]u8
	chash.hash_bytes_to_buffer(.SHA256, data, digest[:])
	return string(hex.encode(digest[:])), ""
}

@(private)
Receipt_Summary :: struct {
	theorems:     int,
	fuel_procs:   int,
	nbc_sites:    int,
	ir_certified: int,
	inline_specs: int,
	opaque_f64:   bool,
}

@(private)
verify_receipt_file :: proc(path, live_tcb_sha: string) -> (Receipt_Summary, string) {
	data, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return {}, fmt.tprintf("cannot read receipt '%s': %v", path, err)
	}
	val, perr := json.parse(data)
	if perr != .None {
		return {}, fmt.tprintf("invalid JSON in receipt '%s': %v", path, perr)
	}
	root, rok := val.(json.Object)
	if !rok {
		return {}, fmt.tprintf("receipt '%s': top-level JSON must be object", path)
	}

	status, sok := root["status"].(json.String)
	if !sok || status != "verified" {
		return {}, fmt.tprintf("receipt '%s': expected status='verified'", path)
	}
	preflight_st, pfok := root["preflight"].(json.String)
	if !pfok || preflight_st != "passed" {
		return {}, fmt.tprintf("receipt '%s': expected preflight='passed'", path)
	}
	tcb_sha, tok := root["tcb_sha256"].(json.String)
	if !tok || tcb_sha != live_tcb_sha {
		return {}, fmt.tprintf("receipt '%s': stale tcb_sha256 (%s != live %s)", path, tcb_sha, live_tcb_sha)
	}

	cap_file, cfok := root["captured_file"].(json.String)
	cap_sha, csok := root["captured_sha256"].(json.String)
	if !cfok || !csok {
		return {}, fmt.tprintf("receipt '%s': missing captured_file or captured_sha256", path)
	}
	live_cap_sha, lcerr := sha256_file(cap_file)
	if lcerr != "" {
		return {}, fmt.tprintf("receipt '%s': %s", path, lcerr)
	}
	if live_cap_sha != cap_sha {
		return {}, fmt.tprintf("receipt '%s': captured_file '%s' hash mismatch (%s != live %s)", path, cap_file, cap_sha, live_cap_sha)
	}

	sources, srcs_ok := root["sources"].(json.Array)
	if !srcs_ok || len(sources) == 0 {
		return {}, fmt.tprintf("receipt '%s': missing sources array", path)
	}
	for s_val in sources {
		s_obj, so_ok := s_val.(json.Object)
		if !so_ok {
			return {}, fmt.tprintf("receipt '%s': invalid source entry", path)
		}
		sp, spok := s_obj["path"].(json.String)
		ssha, ssha_ok := s_obj["sha256"].(json.String)
		if !spok || !ssha_ok {
			return {}, fmt.tprintf("receipt '%s': source entry missing path or sha256", path)
		}
		live_src_sha, lserr := sha256_file(sp)
		if lserr != "" {
			return {}, fmt.tprintf("receipt '%s': %s", path, lserr)
		}
		if live_src_sha != ssha {
			return {}, fmt.tprintf("receipt '%s': source '%s' hash mismatch (%s != live %s)", path, sp, ssha, live_src_sha)
		}
	}

	proof_file, proof_fok := root["proof_file"].(json.String)
	proof_sha, pfsha_ok := root["proof_sha256"].(json.String)
	if !proof_fok || !pfsha_ok {
		return {}, fmt.tprintf("receipt '%s': missing proof_file or proof_sha256", path)
	}
	live_proof_sha, lperr := sha256_file(proof_file)
	if lperr != "" {
		return {}, fmt.tprintf("receipt '%s': %s", path, lperr)
	}
	if live_proof_sha != proof_sha {
		return {}, fmt.tprintf("receipt '%s': proof_file '%s' hash mismatch (%s != live %s)", path, proof_file, proof_sha, live_proof_sha)
	}

	spec_files, spf_ok := root["spec_files"].(json.Array)
	if !spf_ok {
		return {}, fmt.tprintf("receipt '%s': missing spec_files array", path)
	}
	for sf_val in spec_files {
		sf_obj, sfo_ok := sf_val.(json.Object)
		if !sfo_ok {
			return {}, fmt.tprintf("receipt '%s': invalid spec_file entry", path)
		}
		sfp, sfp_ok := sf_obj["path"].(json.String)
		sfsha, sfsha_ok := sf_obj["sha256"].(json.String)
		if !sfp_ok || !sfsha_ok {
			return {}, fmt.tprintf("receipt '%s': spec_file entry missing path or sha256", path)
		}
		live_sf_sha, lsferr := sha256_file(sfp)
		if lsferr != "" {
			return {}, fmt.tprintf("receipt '%s': %s", path, lsferr)
		}
		if live_sf_sha != sfsha {
			return {}, fmt.tprintf("receipt '%s': spec_file '%s' hash mismatch (%s != live %s)", path, sfp, sfsha, live_sf_sha)
		}
	}

	audit_obj, aok := root["audit"].(json.Object)
	if !aok {
		return {}, fmt.tprintf("receipt '%s': missing audit object", path)
	}
	audit_st, ast_ok := audit_obj["status"].(json.String)
	if !ast_ok || audit_st != "ok" {
		return {}, fmt.tprintf("receipt '%s': expected audit.status='ok'", path)
	}
	thms, thm_ok := audit_obj["theorems"].(json.Array)
	if !thm_ok || len(thms) == 0 {
		return {}, fmt.tprintf("receipt '%s': missing audit.theorems array", path)
	}
	for t_val in thms {
		t_obj, to_ok := t_val.(json.Object)
		if !to_ok {
			return {}, fmt.tprintf("receipt '%s': invalid theorem entry", path)
		}
		t_name, _ := t_obj["name"].(json.String)
		axs, ax_ok := t_obj["axioms"].(json.Array)
		if !ax_ok {
			return {}, fmt.tprintf("receipt '%s': theorem '%s' missing axioms", path, t_name)
		}
		for a_val in axs {
			ax_name, an_ok := a_val.(json.String)
			if !an_ok {
				return {}, fmt.tprintf("receipt '%s': theorem '%s' invalid axiom entry", path, t_name)
			}
			if !is_whitelisted_axiom_name(ax_name) {
				return {}, fmt.tprintf("receipt '%s': theorem '%s' uses disallowed axiom '%s'", path, t_name, ax_name)
			}
		}
	}

	audit_proof_mod, apm_ok := audit_obj["proof_module"].(json.String)
	if !apm_ok {
		return {}, fmt.tprintf("receipt '%s': missing audit.proof_module", path)
	}
	expected_proof_file, epf_ok := module_to_lean_path(audit_proof_mod)
	if !epf_ok || expected_proof_file != proof_file {
		return {}, fmt.tprintf("receipt '%s': proof_file '%s' does not match audit.proof_module '%s'", path, proof_file, audit_proof_mod)
	}

	audit_spec_mods, asm_ok := audit_obj["spec_modules"].(json.Array)
	if !asm_ok {
		return {}, fmt.tprintf("receipt '%s': missing audit.spec_modules array", path)
	}
	if len(audit_spec_mods) != len(spec_files) {
		return {}, fmt.tprintf("receipt '%s': audit.spec_modules length (%d) != spec_files length (%d)", path, len(audit_spec_mods), len(spec_files))
	}
	for sm_val, idx in audit_spec_mods {
		sm_name, sm_ok := sm_val.(json.String)
		if !sm_ok {
			return {}, fmt.tprintf("receipt '%s': invalid audit.spec_modules entry", path)
		}
		exp_sf, esf_ok := module_to_lean_path(sm_name)
		sf_obj, _ := spec_files[idx].(json.Object)
		sfp, _ := sf_obj["path"].(json.String)
		if !esf_ok || exp_sf != sfp {
			return {}, fmt.tprintf("receipt '%s': spec_files[%d] '%s' does not match audit.spec_modules '%s'", path, idx, sfp, sm_name)
		}
	}
	taint_obj, taint_ok := root["taint"].(json.Object)
	if !taint_ok {
		return {}, fmt.tprintf("receipt '%s': missing taint object", path)
	}
	heap_profile, hp_ok := taint_obj["heap_profile"].(json.String)
	if !hp_ok || (heap_profile != "pure-value" && heap_profile != "single-mut-disjoint" && heap_profile != "sep-heap") {
		return {}, fmt.tprintf("receipt '%s': invalid taint.heap_profile '%s'", path, heap_profile)
	}
	fuel_procs, fuel_ok := taint_obj["fuel_bounded_procs"].(json.Array)
	if !fuel_ok {
		return {}, fmt.tprintf("receipt '%s': missing taint.fuel_bounded_procs array", path)
	}
	for fp_val in fuel_procs {
		_, fp_is_str := fp_val.(json.String)
		if !fp_is_str {
			return {}, fmt.tprintf("receipt '%s': invalid taint.fuel_bounded_procs entry", path)
		}
	}
	nbc_sites, nbc_ok := taint_obj["no_bounds_check_sites"].(json.Array)
	if !nbc_ok {
		return {}, fmt.tprintf("receipt '%s': missing taint.no_bounds_check_sites array", path)
	}
	for nbc_val in nbc_sites {
		_, nbc_is_str := nbc_val.(json.String)
		if !nbc_is_str {
			return {}, fmt.tprintf("receipt '%s': invalid taint.no_bounds_check_sites entry", path)
		}
	}
	ir_cert_procs, ir_ok := taint_obj["ir_certified_procs"].(json.Array)
	if !ir_ok {
		return {}, fmt.tprintf("receipt '%s': missing taint.ir_certified_procs array", path)
	}
	for ic_val in ir_cert_procs {
		pname, ic_is_str := ic_val.(json.String)
		if !ic_is_str {
			return {}, fmt.tprintf("receipt '%s': invalid taint.ir_certified_procs entry", path)
		}
		suffix := fmt.tprintf(".%s_ir_correspondence", pname)
		found := false
		for t_val in thms {
			t_obj, _ := t_val.(json.Object)
			t_name, _ := t_obj["name"].(json.String)
			if strings.has_suffix(t_name, suffix) {
				found = true
				break
			}
		}
		if !found {
			return {}, fmt.tprintf("receipt '%s': ir_certified proc '%s' missing kernel-checked '%s_ir_correspondence' theorem", path, pname, pname)
		}
	}
	inline_specs_arr, is_ok := taint_obj["inline_specs"].(json.Array)
	if !is_ok {
		return {}, fmt.tprintf("receipt '%s': missing taint.inline_specs array", path)
	}
	for is_val in inline_specs_arr {
		_, is_is_str := is_val.(json.String)
		if !is_is_str {
			return {}, fmt.tprintf("receipt '%s': invalid taint.inline_specs entry", path)
		}
	}
	opaque_f64_used, of_ok := taint_obj["opaque_f64_used"].(json.Boolean)
	if !of_ok {
		return {}, fmt.tprintf("receipt '%s': invalid taint.opaque_f64_used", path)
	}
	taint_sandbox, tsb_ok := taint_obj["sandbox"].(json.String)
	expected_sandbox := sandbox_name()
	if !tsb_ok || taint_sandbox != expected_sandbox {
		return {}, fmt.tprintf("receipt '%s': taint.sandbox '%s' != expected '%s'", path, taint_sandbox, expected_sandbox)
	}

	json_as_int :: proc(v: json.Value) -> (int, bool) {
		#partial switch x in v {
		case json.Integer: return int(x), true
		case json.Float:   return int(x), true
		}
		return 0, false
	}

	dk_obj, dkok := root["dual_kernel"].(json.Object)
	if !dkok {
		return {}, fmt.tprintf("receipt '%s': missing dual_kernel object", path)
	}
	dk_kernel, dkkok := dk_obj["kernel"].(json.String)
	if !dkkok || dk_kernel != "odin-kernel" {
		return {}, fmt.tprintf("receipt '%s': expected dual_kernel.kernel='odin-kernel'", path)
	}
	dk_fmt, dkfok := dk_obj["format"].(json.String)
	if !dkfok || dk_fmt != "ldx1" {
		return {}, fmt.tprintf("receipt '%s': expected dual_kernel.format='ldx1'", path)
	}
	dk_status, dksok := dk_obj["status"].(json.String)
	if !dksok || dk_status != "ok" {
		return {}, fmt.tprintf("receipt '%s': expected dual_kernel.status='ok'", path)
	}
	dk_decls, dkdok := json_as_int(dk_obj["checked_decls"])
	if !dkdok || dk_decls < 1 {
		return {}, fmt.tprintf("receipt '%s': invalid dual_kernel.checked_decls", path)
	}
	dk_thms, dktok := json_as_int(dk_obj["checked_theorems"])
	if !dktok || dk_thms < len(thms) {
		return {}, fmt.tprintf("receipt '%s': dual_kernel.checked_theorems (%d) < audit.theorems (%d)", path, dk_thms, len(thms))
	}
	dk_axs, dkaok := dk_obj["axioms"].(json.Array)
	if !dkaok {
		return {}, fmt.tprintf("receipt '%s': missing dual_kernel.axioms array", path)
	}
	for a_val in dk_axs {
		ax_name, an_ok := a_val.(json.String)
		if !an_ok || !is_whitelisted_axiom_name(ax_name) {
			return {}, fmt.tprintf("receipt '%s': dual_kernel uses disallowed axiom '%s'", path, ax_name)
		}
	}

	return Receipt_Summary{
		theorems     = len(thms),
		fuel_procs   = len(fuel_procs),
		nbc_sites    = len(nbc_sites),
		ir_certified = len(ir_cert_procs),
		inline_specs = len(inline_specs_arr),
		opaque_f64   = opaque_f64_used,
	}, ""
}

run_audit :: proc(args: []string) -> int {
	start := time.tick_now()
	receipts: [dynamic]string
	for arg in args {
		if strings.has_prefix(arg, "--receipts=") {
			for p in split_csv(arg[len("--receipts="):]) {
				append(&receipts, p)
			}
		} else {
			fmt.eprintfln("error: unknown audit argument: %s", arg)
			return 1
		}
	}

	if len(receipts) == 0 {
		if rerr := collect_default_receipts(&receipts); rerr != "" {
			fmt.eprintfln("AUDIT FAILED: %s", rerr)
			return 1
		}
	}
	if len(receipts) == 0 {
		fmt.eprintln("AUDIT FAILED: no receipt files found")
		return 1
	}

	if berr := audit_tcb_boundaries(); berr != "" {
		fmt.eprintfln("AUDIT FAILED (TCB boundary): %s", berr)
		return 1
	}

	scan_paths: [dynamic]string
	if cerr := collect_workspace_lean_files(&scan_paths); cerr != "" {
		fmt.eprintfln("AUDIT FAILED (scan): %s", cerr)
		return 1
	}
	for p in scan_paths {
		if perr := preflight_lean_file(p); perr != "" {
			fmt.eprintfln("AUDIT FAILED (preflight): %s", perr)
			return 1
		}
	}

	live_tcb_sha, _ := hash_tcb_files()
	total_thms := 0
	total_fuel := 0
	total_nbc := 0
	total_ir_cert := 0
	total_inline_specs := 0
	total_f64 := 0
	for rp in receipts {
		summary, rerr := verify_receipt_file(rp, live_tcb_sha)
		if rerr != "" {
			fmt.eprintfln("AUDIT FAILED (receipt): %s", rerr)
			return 1
		}
		total_thms += summary.theorems
		total_fuel += summary.fuel_procs
		total_nbc += summary.nbc_sites
		total_ir_cert += summary.ir_certified
		total_inline_specs += summary.inline_specs
		if summary.opaque_f64 {
			total_f64 += 1
		}
	}

	elapsed_ms := int(time.tick_since(start) / time.Millisecond)
	fmt.printfln("AUDIT OK: %d file(s) preflighted, %d receipt(s) verified (%d theorems, sandbox=%s, fuel_procs=%d, nbc_sites=%d, ir_certified=%d, inline_specs=%d, opaque_f64=%d, tcb_sha256=%s, %dms)",
		len(scan_paths), len(receipts), total_thms, sandbox_name(), total_fuel, total_nbc, total_ir_cert, total_inline_specs, total_f64, live_tcb_sha[:12], elapsed_ms)
	return 0
}
