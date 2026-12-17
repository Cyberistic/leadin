package odin_capture

import chash "core:crypto/hash"
import "core:encoding/hex"
import "core:fmt"
import "core:odin/ast"
import "core:odin/parser"
import "core:odin/tokenizer"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"

capture :: proc(req: Capture_Request) -> (res: Capture_Result, err: string) {
	if req.source_path == "" {
		return res, "capture: source_path is empty"
	}
	if req.module_name == "" {
		return res, "capture: module_name is empty"
	}
	if len(req.procs) == 0 {
		return res, "capture: at least one procedure name is required"
	}

	ctx := Capture_Ctx{sep_heap = req.sep_heap, certify_ir = req.certify_ir, total_folds = req.total_folds}

	for ma in req.mono_args {
		eq := strings.index_byte(ma, '=')
		if eq <= 0 || eq == len(ma) - 1 || strings.index_byte(ma[eq + 1:], '=') >= 0 {
			return res, fmt.tprintf("capture: invalid --mono binding '%s' (expected K=V)", ma)
		}
		mkey := ma[:eq]
		mval := ma[eq + 1:]
		for i in 0 ..< len(mkey) {
			c := mkey[i]
			is_alpha := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
			is_digit := c >= '0' && c <= '9'
			if (!is_alpha && !is_digit) || (i == 0 && is_digit) {
				return res, fmt.tprintf("capture: invalid --mono binding '%s' (expected K=V)", ma)
			}
		}
		if _, dup := ctx.mono_bools[mkey]; dup {
			return res, fmt.tprintf("capture: duplicate --mono binding '%s'", mkey)
		}
		if _, dup := ctx.mono_types[mkey]; dup {
			return res, fmt.tprintf("capture: duplicate --mono binding '%s'", mkey)
		}
		if mval == "true" || mval == "false" {
			ctx.mono_bools[mkey] = mval == "true"
			continue
		}
		mono_t := Odin_Type{}
		switch mval {
		case "bool":          mono_t = Odin_Type{kind = .BOOL}
		case "u8":            mono_t = Odin_Type{kind = .U8}
		case "i8":            mono_t = Odin_Type{kind = .I8}
		case "u16":           mono_t = Odin_Type{kind = .U16}
		case "i16":           mono_t = Odin_Type{kind = .I16}
		case "i32":           mono_t = Odin_Type{kind = .I32}
		case "u32":           mono_t = Odin_Type{kind = .U32}
		case "i64", "int":    mono_t = Odin_Type{kind = .I64}
		case "u64", "uint":   mono_t = Odin_Type{kind = .U64}
		case "i128":          mono_t = Odin_Type{kind = .I128}
		case "u128":          mono_t = Odin_Type{kind = .U128}
		case "f64":           mono_t = Odin_Type{kind = .F64}
		case "string":        mono_t = Odin_Type{kind = .STRING}
		case:
			mcheck := mval
			if strings.has_prefix(mcheck, "^") {
				mcheck = mcheck[1:]
			}
			valid_m := false
			if dot := strings.index_byte(mcheck, '.'); dot > 0 && dot < len(mcheck) - 1 {
				valid_m = is_valid_odin_ident(mcheck[:dot]) && is_valid_odin_ident(mcheck[dot + 1:])
			} else {
				valid_m = is_valid_odin_ident(mcheck)
			}
			if !valid_m {
				return res, fmt.tprintf("capture: invalid --mono binding '%s'", ma)
			}
			ctx.mono_deferred[mkey] = mval
			continue
		}
		ctx.mono_types[mkey] = mono_t
		ctx.mono_type_names[mkey] = mval
	}

	if err = load_source(&ctx, "", req.source_path, true); err != "" {
		return res, err
	}
	for ex in req.extra_sources {
		if ex.alias == "" || ex.path == "" {
			return res, "capture: extra_sources entries require both alias and path"
		}
		alias := (ex.alias == ctx.primary_pkg_name || ex.alias == "self") ? "" : ex.alias
		if err = load_source(&ctx, alias, ex.path, false); err != "" {
			return res, err
		}
	}

	for src in ctx.sources {
		if err = index_file(&ctx, src); err != "" {
			return res, err
		}
	}

	for mkey, mval in ctx.mono_deferred {
		is_ptr := strings.has_prefix(mval, "^")
		inner := is_ptr ? mval[1:] : mval
		mpkg := ""
		mname := inner
		if dot := strings.index_byte(inner, '.'); dot > 0 {
			mpkg = inner[:dot]
			mname = inner[dot + 1:]
		}
		mt, merr := resolve_named_type(&ctx, mpkg, mname, tokenizer.Pos{})
		if merr != "" {
			return res, fmt.tprintf("capture: invalid --mono binding '%s=%s': %s", mkey, mval, merr)
		}
		if is_ptr {
			ep := new(Odin_Type)
			ep^ = mt
			mt = Odin_Type{kind = .PTR, elem = ep}
		}
		ctx.mono_types[mkey] = mt
		ctx.mono_type_names[mkey] = mval
	}

	for pname in req.procs {
		key := Sym_Key{pkg = "", name = pname}
		if dot := strings.index_byte(pname, '.'); dot > 0 && dot < len(pname) - 1 {
			ppkg := pname[:dot]
			if ppkg == ctx.primary_pkg_name || ppkg == "self" { ppkg = "" }
			key = Sym_Key{pkg = ppkg, name = pname[dot + 1:]}
		}
		if err = resolve_proc(&ctx, key); err != "" {
			return res, err
		}
	}

	if ctx.certify_ir {
		for p in ctx.ordered_procs {
			ir, ierr := emit_proc_ir(&ctx, p, p.lit)
			if ierr != "" {
				return res, ierr
			}
			p.ir_lean = ir
		}
	}

	res.lean_source = emit_lean(&ctx, req.module_name)

	hashes := make([]Source_Hash, len(ctx.sources))
	for src, i in ctx.sources {
		hashes[i] = Source_Hash{path = src.path, sha256 = src.sha256}
	}
	res.source_hashes = hashes

	cprocs := make([]string, len(ctx.ordered_procs))
	for p, i in ctx.ordered_procs {
		cprocs[i] = p.odin_name
	}
	res.captured_procs = cprocs

	ctypes: [dynamic]string
	for e in ctx.ordered_enums { append(&ctypes, e.odin_name) }
	for s in ctx.ordered_structs { append(&ctypes, s.odin_name) }
	res.captured_types = ctypes[:]

	res.no_bounds_check_sites = ctx.no_bounds_check_sites[:]
	res.inline_specs = ctx.inline_specs[:]

	fuel_procs: [dynamic]string
	for p in ctx.ordered_procs {
		if p.needs_fuel { append(&fuel_procs, p.odin_name) }
	}
	res.fuel_bounded_procs = fuel_procs[:]

	certified_procs: [dynamic]string
	for p in ctx.ordered_procs {
		if p.ir_lean != "" { append(&certified_procs, p.odin_name) }
	}
	res.ir_certified_procs = certified_procs[:]

	opaque := false
	for s in ctx.ordered_structs {
		if s.has_f64 { opaque = true }
	}
	for p in ctx.ordered_procs {
		if p.uses_f64 { opaque = true }
		for prm in p.params {
			if type_contains_f64(&ctx, prm.type) { opaque = true }
		}
		if type_contains_f64(&ctx, p.orig_ret_type) || type_contains_f64(&ctx, p.ret_type) {
			opaque = true
		}
	}
	res.opaque_f64_used = opaque

	if req.sep_heap {
		res.heap_profile = "sep-heap"
	} else {
		res.heap_profile = "pure-value"
		for p in ctx.ordered_procs {
			if p.mut_param_name != "" { res.heap_profile = "single-mut-disjoint"; break }
		}
	}
	return res, ""
}

@(private)
load_source :: proc(ctx: ^Capture_Ctx, alias, path: string, is_primary: bool) -> string {
	raw, rerr := os.read_entire_file(path, context.allocator)
	if rerr != nil {
		return fmt.tprintf("capture: failed to read %s: %v", path, rerr)
	}
	digest: [32]u8
	chash.hash_bytes_to_buffer(.SHA256, raw, digest[:])
	sha := string(hex.encode(digest[:]))

	f := new(ast.File)
	f.fullpath = path
	f.src = string(raw)

	p := parser.default_parser()
	p.err = proc(pos: tokenizer.Pos, msg: string, args: ..any) {}
	p.warn = proc(pos: tokenizer.Pos, msg: string, args: ..any) {}
	ok := parser.parse_file(&p, f)
	if !ok || f.syntax_error_count > 0 {
		return fmt.tprintf("capture: Odin syntax error while parsing %s (%d errors)", path, f.syntax_error_count)
	}
	if is_primary {
		ctx.primary_pkg_name = f.pkg_name
	}

	append(&ctx.sources, Parsed_Source{
		pkg_alias = alias,
		path      = path,
		sha256    = sha,
		file      = f,
	})
	return ""
}

@(private)
pos_err :: proc(pos: tokenizer.Pos, msg: string, args: ..any) -> string {
	body := fmt.tprintf(msg, ..args)
	return fmt.tprintf("%s:%d:%d: %s", pos.file, pos.line, pos.column, body)
}

@(private)
make_lean_name :: proc(pkg, name: string) -> string {
	if pkg == "" { return lean_ident(name) }
	return lean_ident(fmt.tprintf("%s_%s", pkg, name))
}

@(private)
is_valid_odin_ident :: proc(s: string) -> bool {
	if len(s) == 0 { return false }
	for i in 0 ..< len(s) {
		c := s[i]
		is_alpha := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
		is_digit := c >= '0' && c <= '9'
		if (!is_alpha && !is_digit) || (i == 0 && is_digit) { return false }
	}
	return true
}

@(private)
has_rodata_attr :: proc(attrs: [dynamic]^ast.Attribute) -> bool {
	for attr in attrs {
		if attr == nil { continue }
		for el in attr.elems {
			if id, ok := ast.unparen_expr(el).derived.(^ast.Ident); ok && id.name == "rodata" {
				return true
			}
		}
	}
	return false
}

@(private)
index_file :: proc(ctx: ^Capture_Ctx, src: Parsed_Source) -> string {
	for decl in src.file.decls {
		vd, ok := decl.derived.(^ast.Value_Decl)
		if !ok {
			continue
		}
		is_rodata := has_rodata_attr(vd.attributes)
		if is_rodata && len(vd.values) == 0 && vd.type != nil {
			for nm in vd.names {
				ident, id_ok := nm.derived.(^ast.Ident)
				if !id_ok { continue }
				key := Sym_Key{pkg = src.pkg_alias, name = ident.name}
				lean_name := make_lean_name(src.pkg_alias, ident.name)
				ro := new(Ro_Array_Info)
				ro^ = Ro_Array_Info{
					pkg       = src.pkg_alias,
					odin_name = ident.name,
					lean_name = lean_name,
					zero_init = true,
				}
				ctx.type_defs[key] = vd.type
				ctx.ro_arrays[key] = ro
			}
			continue
		}
		if len(vd.names) != len(vd.values) {
			continue
		}
		if vd.is_mutable && !is_rodata {
			for i in 0 ..< len(vd.names) {
				ident, id_ok := vd.names[i].derived.(^ast.Ident)
				if !id_ok { continue }
				val := ast.unparen_expr(vd.values[i])
				key := Sym_Key{pkg = src.pkg_alias, name = ident.name}
				if bl, is_bl := val.derived.(^ast.Basic_Lit); is_bl && bl.tok.kind == .String {
					rsg := new(Ro_String_Global_Info)
					rsg^ = Ro_String_Global_Info{
						pkg       = src.pkg_alias,
						odin_name = ident.name,
						lean_name = make_lean_name(src.pkg_alias, ident.name),
						init_expr = val,
					}
					ctx.ro_string_globals[key] = rsg
				} else if comp, is_comp := val.derived.(^ast.Comp_Lit); is_comp && comp.type != nil {
					if at, is_arr := ast.unparen_expr(comp.type).derived.(^ast.Array_Type); is_arr && at.len != nil && at.tag == nil {
						if _, is_lit := ast.unparen_expr(at.len).derived.(^ast.Basic_Lit); !is_lit {
							et := new(Enum_Table_Info)
							et^ = Enum_Table_Info{
								pkg       = src.pkg_alias,
								odin_name = ident.name,
								lean_name = make_lean_name(src.pkg_alias, ident.name),
								comp_lit  = comp,
							}
							ctx.enum_tables[key] = et
						}
					} else if is_arr && at.len == nil && at.tag == nil {
						if eid, is_eid := ast.unparen_expr(at.elem).derived.(^ast.Ident); is_eid && eid.name == "string" {
							rsg := new(Ro_String_Global_Info)
							rsg^ = Ro_String_Global_Info{
								pkg       = src.pkg_alias,
								odin_name = ident.name,
								lean_name = make_lean_name(src.pkg_alias, ident.name),
								init_expr = val,
							}
							ctx.ro_string_globals[key] = rsg
						}
					}
				}
			}
			continue
		}
		for i in 0 ..< len(vd.names) {
			ident, id_ok := vd.names[i].derived.(^ast.Ident)
			if !id_ok { continue }
			val := ast.unparen_expr(vd.values[i])
			key := Sym_Key{pkg = src.pkg_alias, name = ident.name}
			lean_name := make_lean_name(src.pkg_alias, ident.name)

			if is_rodata {
				if comp, is_comp := val.derived.(^ast.Comp_Lit); is_comp {
					ro := new(Ro_Array_Info)
					ro^ = Ro_Array_Info{
						pkg       = src.pkg_alias,
						odin_name = ident.name,
						lean_name = lean_name,
					}
					ro.vals = nil
					// Temporarily stash AST Comp_Lit in a type_def or parse inline if explicit array type.
					if comp.type != nil {
						ctx.type_defs[key] = comp
						ctx.ro_arrays[key] = ro
					}
				}
				continue
			}

			#partial switch v in val.derived {
			case ^ast.Enum_Type:
				variants := make([]string, len(v.fields))
				trivial := true
				for fld, fi in v.fields {
					if fi_ident, is_id := fld.derived.(^ast.Ident); is_id {
						variants[fi] = fi_ident.name
					} else if fv, is_fv := fld.derived.(^ast.Field_Value); is_fv {
						if fid, fok := ast.unparen_expr(fv.field).derived.(^ast.Ident); fok {
							if iv, iok := parse_int_literal(fv.value); iok && iv == i64(fi) {
								variants[fi] = fid.name
							} else {
								variants[fi] = ""
								trivial = false
							}
						} else {
							variants[fi] = ""
							trivial = false
						}
					} else {
						variants[fi] = ""
						trivial = false
					}
				}
				info := new(Enum_Info)
				if trivial {
					info^ = Enum_Info{
						pkg       = src.pkg_alias,
						odin_name = ident.name,
						lean_name = lean_name,
						variants  = variants,
					}
				} else {
					b_variants := make([]string, len(v.fields))
					b_vals := make([]i64, len(v.fields))
					backed_err := ""
					bt := Odin_Type{}
					if v.base_type == nil {
						backed_err = "has non-trivial variant values without an explicit integer backing type (unsupported)"
					} else if bid, bid_ok := ast.unparen_expr(v.base_type).derived.(^ast.Ident); !bid_ok {
						backed_err = "has unsupported enum backing type"
					} else if kt, kok := scalar_int_kind_by_name(bid.name); !kok || kt == .I128 || kt == .U128 {
						backed_err = "has unsupported enum backing type"
					} else {
						bt = Odin_Type{kind = kt}
						seen_names := make(map[string]bool)
						seen_vals := make(map[i64]bool)
						next_val: i64 = 0
						for fld, fi in v.fields {
							vname := ""
							vval := next_val
							if fi_ident, is_id := fld.derived.(^ast.Ident); is_id {
								vname = fi_ident.name
							} else if fv, is_fv := fld.derived.(^ast.Field_Value); is_fv {
								if fid, fok := ast.unparen_expr(fv.field).derived.(^ast.Ident); fok {
									vname = fid.name
									if iv, iok := parse_signed_enum_val(fv.value); iok {
										vval = iv
									} else {
										backed_err = "has non-constant enum variant value (unsupported)"
										break
									}
								} else {
									backed_err = "has malformed enum variant"
									break
								}
							} else {
								backed_err = "has malformed enum variant"
								break
							}
							if !enum_val_fits(bt.kind, vval) {
								backed_err = "has enum variant value out of backing type range"
								break
							}
							if seen_names[vname] || seen_vals[vval] {
								backed_err = "has duplicate enum variant name or value"
								break
							}
							seen_names[vname] = true
							seen_vals[vval] = true
							b_variants[fi] = vname
							b_vals[fi] = vval
							next_val = vval + 1
						}
					}
					info^ = Enum_Info{
						pkg          = src.pkg_alias,
						odin_name    = ident.name,
						lean_name    = lean_name,
						variants     = b_variants,
						is_backed    = backed_err == "",
						backing_type = bt,
						variant_vals = b_vals,
						backed_err   = backed_err,
					}
				}
				ctx.enums[key] = info

			case ^ast.Struct_Type:
				info := new(Struct_Info)
				info^ = Struct_Info{
					pkg       = src.pkg_alias,
					odin_name = ident.name,
					lean_name = lean_name,
					ast_type  = v,
				}
				ctx.structs[key] = info

			case ^ast.Proc_Lit:
				info := new(Proc_Info)
				info^ = Proc_Info{
					pkg            = src.pkg_alias,
					odin_name      = ident.name,
					lean_name      = lean_name,
					file_path      = src.path,
					mut_param_idx  = -1,
					lit            = v,
				}
				ctx.procs[key] = info

			case ^ast.Distinct_Type:
				ctx.type_defs[key] = v.type

			case ^ast.Array_Type:
				ctx.type_defs[key] = val

			case ^ast.Basic_Lit, ^ast.Call_Expr, ^ast.Type_Cast, ^ast.Binary_Expr:
				if bl, is_bl := v.(^ast.Basic_Lit); is_bl && bl.tok.kind == .String {
					cinfo := new(Const_Info)
					cinfo^ = Const_Info{
						pkg       = src.pkg_alias,
						odin_name = ident.name,
						lean_name = lean_name,
						type      = Odin_Type{kind = .STRING},
						is_string = true,
						expr      = val,
					}
					ctx.consts[key] = cinfo
				} else if ct, uv, iv, hu, hi, cok := parse_const_int_expr(val); cok {
					if vd.type != nil {
						if tid, tid_ok := ast.unparen_expr(vd.type).derived.(^ast.Ident); tid_ok {
							if kt, kok := scalar_int_kind_by_name(tid.name); kok {
								ct = Odin_Type{kind = kt}
							}
						}
					}
					cinfo := new(Const_Info)
					cinfo^ = Const_Info{
						pkg       = src.pkg_alias,
						odin_name = ident.name,
						lean_name = lean_name,
						type      = ct,
						val_u64   = uv,
						has_u64   = hu,
						val_i64   = iv,
						has_i64   = hi,
						expr      = val,
					}
					ctx.consts[key] = cinfo
				} else if _, is_bin := v.(^ast.Binary_Expr); is_bin && looks_like_const_string_add(val) {
					cinfo := new(Const_Info)
					cinfo^ = Const_Info{
						pkg       = src.pkg_alias,
						odin_name = ident.name,
						lean_name = lean_name,
						type      = Odin_Type{kind = .STRING},
						is_string = true,
						expr      = val,
					}
					ctx.consts[key] = cinfo
				}

			case ^ast.Selector_Expr:
				if pid, p_ok := ast.unparen_expr(v.expr).derived.(^ast.Ident); p_ok {
					ctx.aliases[key] = Alias_Info{target_pkg = pid.name, target_name = v.field.name}
				}

			case ^ast.Ident:
				ctx.aliases[key] = Alias_Info{target_pkg = src.pkg_alias, target_name = v.name}
			}
		}
	}
	return ""
}

@(private)
parse_const_int_expr :: proc(expr: ^ast.Expr) -> (Odin_Type, u64, i64, bool, bool, bool) {
	e := ast.unparen_expr(expr)
	explicit_t := Odin_Type{kind = .I64}
	inner := e
	#partial switch n in e.derived {
	case ^ast.Binary_Expr:
		_, lu, li, lhu, lhi, lok := parse_const_int_expr(n.left)
		_, ru, ri, rhu, rhi, rok := parse_const_int_expr(n.right)
		if !lok || !rok { return {}, 0, 0, false, false, false }
		lv := lhi ? li : i64(lu)
		rv := rhi ? ri : i64(ru)
		luv := lhu ? lu : u64(li)
		ruv := rhu ? ru : u64(ri)
		#partial switch n.op.kind {
		case .Add: return explicit_t, luv + ruv, lv + rv, true, true, true
		case .Sub: return explicit_t, luv - ruv, lv - rv, true, true, true
		case .Mul: return explicit_t, luv * ruv, lv * rv, true, true, true
		case .Shl: return explicit_t, luv << u64(rv), lv << u64(rv), true, true, true
		}
		return {}, 0, 0, false, false, false
	case ^ast.Call_Expr:
		id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident)
		if !ok || len(n.args) != 1 { return {}, 0, 0, false, false, false }
		if id.name == "size_of" {
			tid, tok := ast.unparen_expr(n.args[0]).derived.(^ast.Ident)
			if !tok { return {}, 0, 0, false, false, false }
			sz: u64 = 0
			switch tid.name {
			case "i8", "u8", "byte", "bool":          sz = 1
			case "i16", "u16":                        sz = 2
			case "i32", "u32", "f32", "rune":         sz = 4
			case "i64", "u64", "int", "uint", "f64":  sz = 8
			case "i128", "u128":                      sz = 16
			case: return {}, 0, 0, false, false, false
			}
			return explicit_t, sz, i64(sz), true, true, true
		}
		kt, kok := scalar_int_kind_by_name(id.name)
		if !kok { return {}, 0, 0, false, false, false }
		explicit_t = Odin_Type{kind = kt}
		inner = ast.unparen_expr(n.args[0])
	case ^ast.Type_Cast:
		id, ok := ast.unparen_expr(n.type).derived.(^ast.Ident)
		if !ok { return {}, 0, 0, false, false, false }
		kt, kok := scalar_int_kind_by_name(id.name)
		if !kok { return {}, 0, 0, false, false, false }
		explicit_t = Odin_Type{kind = kt}
		inner = ast.unparen_expr(n.expr)
	}
	lit, lok := inner.derived.(^ast.Basic_Lit)
	if !lok || lit.tok.kind != .Integer {
		return {}, 0, 0, false, false, false
	}
	uv, hu := strconv.parse_u64(lit.tok.text)
	iv, hi := strconv.parse_i64(lit.tok.text)
	return explicit_t, uv, iv, hu, hi, hu || hi
}

@(private)
scalar_int_kind_by_name :: proc(name: string) -> (Type_Kind, bool) {
	switch name {
	case "u8", "byte":  return .U8, true
	case "i8":          return .I8, true
	case "u16":         return .U16, true
	case "i16":         return .I16, true
	case "i32":         return .I32, true
	case "u32":         return .U32, true
	case "i64", "int":  return .I64, true
	case "u64", "uint": return .U64, true
	case "i128":        return .I128, true
	case "u128":        return .U128, true
	}
	return .INVALID, false
}

@(private)
canonical_key :: proc(ctx: ^Capture_Ctx, key: Sym_Key) -> Sym_Key {
	cur := key
	for _ in 0 ..< 8 {
		al, ok := ctx.aliases[cur]
		if !ok { break }
		tpkg := (al.target_pkg == ctx.primary_pkg_name) ? "" : al.target_pkg
		cur = Sym_Key{pkg = tpkg, name = al.target_name}
	}
	return cur
}

@(private)
parse_signed_enum_val :: proc(expr: ^ast.Expr) -> (i64, bool) {
	e := ast.unparen_expr(expr)
	if un, is_un := e.derived.(^ast.Unary_Expr); is_un && un.op.kind == .Sub {
		if iv, ok := parse_int_literal(un.expr); ok {
			return -iv, true
		}
		return 0, false
	}
	return parse_int_literal(e)
}

@(private)
enum_val_fits :: proc(k: Type_Kind, v: i64) -> bool {
	#partial switch k {
	case .U8:  return v >= 0 && v <= 255
	case .I8:  return v >= -128 && v <= 127
	case .U16: return v >= 0 && v <= 65535
	case .I16: return v >= -32768 && v <= 32767
	case .U32: return v >= 0 && v <= 0xffffffff
	case .I32: return v >= -0x80000000 && v <= 0x7fffffff
	case .U64: return v >= 0
	case .I64: return true
	}
	return false
}

@(private)
resolve_enum :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key, pos: tokenizer.Pos) -> (^Enum_Info, string) {
	key := canonical_key(ctx, key_in)
	info, ok := ctx.enums[key]
	if !ok {
		return nil, pos_err(pos, "unsupported or unknown enum '%s'", key.name)
	}
	if info.backed_err != "" {
		return nil, pos_err(pos, "enum '%s' %s", key.name, info.backed_err)
	}
	if info.is_backed {
		if ctx.certify_ir {
			return nil, pos_err(pos, "backed enum '%s' is unsupported with --certify-ir", key.name)
		}
	} else {
		for v in info.variants {
			if v == "" {
				return nil, pos_err(pos, "enum '%s' has non-trivial variant values (unsupported)", key.name)
			}
		}
	}
	if !ctx.visited_enums[key] {
		ctx.visited_enums[key] = true
		append(&ctx.ordered_enums, info)
	}
	return info, ""
}

@(private)
type_contains_f64 :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> bool {
	switch t.kind {
	case .F64:
		return true
	case .ARRAY, .SLICE, .PTR:
		return t.elem != nil && type_contains_f64(ctx, t.elem^)
	case .STRUCT:
		if sinfo, ok := ctx.structs[Sym_Key{pkg = t.pkg, name = t.name}]; ok {
			return sinfo.has_f64
		}
		for sinfo in ctx.ordered_structs {
			if sinfo.lean_name == t.name { return sinfo.has_f64 }
		}
		return false
	case .TUPLE:
		for e in t.elems {
			if type_contains_f64(ctx, e) { return true }
		}
		return false
	case .INVALID, .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .STRING, .STRING_BUILDER, .ENUM, .RAWPTR, .HEAP_ARR_PTR, .HEAP_STRUCT_PTR, .HEAP_BYTE_SLICE, .HEAP_SCALAR_PTR, .HEAP_I64_SLICE, .SEP_HEAP, .OPAQUE, .ENUM_TABLE:
		return false
	}
	return false
}

@(private)
poly_param_names :: proc(fl: ^ast.Field_List) -> ([]string, string) {
	names: [dynamic]string
	if fl == nil { return names[:], "" }
	for fld in fl.list {
		for nm in fld.names {
			#partial switch n in nm.derived {
			case ^ast.Poly_Type:
				if n.type == nil {
					return nil, "missing polymorphic parameter name"
				}
				append(&names, n.type.name)
			case ^ast.Ident:
				append(&names, n.name)
			case:
				return nil, fmt.tprintf("unsupported polymorphic parameter name %T", nm.derived)
			}
		}
	}
	return names[:], ""
}

@(private)
mangle_poly_struct_name :: proc(ctx: ^Capture_Ctx, info: ^Struct_Info, fl: ^ast.Field_List, pos: tokenizer.Pos) -> (string, string) {
	names, nerr := poly_param_names(fl)
	if nerr != "" { return "", pos_err(pos, "%s", nerr) }
	if len(names) == 0 {
		return "", pos_err(pos, "polymorphic struct '%s' has no parameters", info.odin_name)
	}
	parts: [dynamic]string
	for pname in names {
		tname, bound := ctx.mono_type_names[pname]
		if !bound {
			return "", pos_err(pos, "unbound polymorphic type '$%s' in struct '%s' (requires --mono=%s=<type>)", pname, info.odin_name, pname)
		}
		append(&parts, tname)
	}
	return fmt.tprintf("%s_%s", make_lean_name(info.pkg, info.odin_name), strings.join(parts[:], "_")), ""
}

@(private)
resolve_struct :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key, pos: tokenizer.Pos) -> (^Struct_Info, string) {
	key := canonical_key(ctx, key_in)
	info, ok := ctx.structs[key]
	if !ok {
		return nil, pos_err(pos, "unsupported or unknown struct '%s'", key.name)
	}
	if ctx.visited_structs[key] {
		return info, ""
	}
	if ctx.visiting_structs[key] {
		return nil, pos_err(pos, "recursive struct '%s' is unsupported", key.name)
	}
	st := info.ast_type
	if st.is_packed || st.is_raw_union {
		return nil, pos_err(st.pos, "packed/raw_union struct '%s' is unsupported", key.name)
	}
	if st.poly_params != nil {
		mangled, merr := mangle_poly_struct_name(ctx, info, st.poly_params, st.pos)
		if merr != "" { return nil, merr }
		info.lean_name = mangled
	}
	ctx.visiting_structs[key] = true

	fields: [dynamic]Struct_Field
	if st.fields != nil {
		for fld in st.fields.list {
			if .Using in fld.flags || fld.default_value != nil {
				return nil, pos_err(fld.pos, "struct field using/default_value in '%s' is unsupported", key.name)
			}
			ft: Odin_Type
			ferr: string
			field_ast := ast.unparen_expr(fld.type)
			_, is_map := field_ast.derived.(^ast.Map_Type)
			dyn_ast, is_dyn := field_ast.derived.(^ast.Dynamic_Array_Type)
			is_opaque_ptr := false
			if !ctx.sep_heap {
				if _, is_ptr := field_ast.derived.(^ast.Pointer_Type); is_ptr {
					is_opaque_ptr = true
				} else if at, is_arr := field_ast.derived.(^ast.Array_Type); is_arr && at.len == nil {
					if _, elem_is_ptr := ast.unparen_expr(at.elem).derived.(^ast.Pointer_Type); elem_is_ptr {
						is_opaque_ptr = true
					}
				}
			}
			if is_map || is_opaque_ptr {
				ft = Odin_Type{kind = .OPAQUE}
				info.has_opaque = true
			} else if is_dyn {
				if dyn_ast.tag == nil {
					elem_t, eerr := resolve_type_expr(ctx, info.pkg, dyn_ast.elem)
					if eerr == "" && !type_contains_opaque(ctx, elem_t) {
						elem_ptr := new(Odin_Type)
						elem_ptr^ = elem_t
						ft = Odin_Type{kind = .SLICE, elem = elem_ptr, readonly_dyn = true}
					} else {
						ft = Odin_Type{kind = .OPAQUE}
						info.has_opaque = true
					}
				} else {
					ft = Odin_Type{kind = .OPAQUE}
					info.has_opaque = true
				}
			} else {
				ft, ferr = resolve_type_expr(ctx, info.pkg, fld.type)
				if ferr != "" { return nil, ferr }
				if type_contains_opaque(ctx, ft) {
					info.has_opaque = true
				}
			}
			if type_contains_f64(ctx, ft) {
				info.has_f64 = true
			}
			for nm in fld.names {
				id, id_ok := nm.derived.(^ast.Ident)
				if !id_ok {
					return nil, pos_err(nm.pos, "unsupported struct field name")
				}
				append(&fields, Struct_Field{name = id.name, type = ft})
			}
		}
	}
	info.fields = fields[:]
	info.resolved = true
	delete_key(&ctx.visiting_structs, key)
	ctx.visited_structs[key] = true
	append(&ctx.ordered_structs, info)
	return info, ""
}

@(private)
eval_const_len :: proc(ctx: ^Capture_Ctx, pkg: string, expr: ^ast.Expr) -> (int, bool) {
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Basic_Lit:
		if n.tok.kind == .Integer {
			v, ok := strconv.parse_i64(n.tok.text)
			return int(v), ok && v >= 0
		}
	case ^ast.Ident:
		key := canonical_key(ctx, Sym_Key{pkg = pkg, name = n.name})
		if ci, ok := ctx.consts[key]; ok && ci.has_i64 && ci.val_i64 >= 0 {
			return int(ci.val_i64), true
		}
	case ^ast.Selector_Expr:
		if pid, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok {
			tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
			key := canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name})
			if ci, cok := ctx.consts[key]; cok && ci.has_i64 && ci.val_i64 >= 0 {
				return int(ci.val_i64), true
			}
		}
	}
	return 0, false
}

@(private)
resolve_named_type :: proc(ctx: ^Capture_Ctx, pkg, name: string, pos: tokenizer.Pos) -> (Odin_Type, string) {
	key := canonical_key(ctx, Sym_Key{pkg = pkg, name = name})
	if _, is_e := ctx.enums[key]; is_e {
		einfo, err := resolve_enum(ctx, key, pos)
		if err != "" { return Odin_Type{}, err }
		return Odin_Type{kind = .ENUM, name = einfo.lean_name, pkg = einfo.pkg}, ""
	}
	if _, is_s := ctx.structs[key]; is_s {
		sinfo, err := resolve_struct(ctx, key, pos)
		if err != "" { return Odin_Type{}, err }
		return Odin_Type{kind = .STRUCT, name = sinfo.lean_name, pkg = sinfo.pkg}, ""
	}
	if _, is_ro := ctx.ro_arrays[key]; !is_ro {
		if td, is_td := ctx.type_defs[key]; is_td {
			return resolve_type_expr(ctx, key.pkg, td)
		}
	}
	return Odin_Type{}, pos_err(pos, "unsupported type identifier '%s'", name)
}

@(private)
resolve_ro_array :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key, pos: tokenizer.Pos) -> (^Ro_Array_Info, string) {
	key := canonical_key(ctx, key_in)
	ro, ok := ctx.ro_arrays[key]
	if !ok {
		return nil, pos_err(pos, "unknown rodata array '%s'", key_in.name)
	}
	if ctx.visited_ro_arrays[key] {
		return ro, ""
	}
	comp_expr, cok := ctx.type_defs[key]
	if !cok {
		return nil, pos_err(pos, "missing rodata array definition '%s'", ro.odin_name)
	}
	if ro.zero_init {
		arr_t, aerr := resolve_type_expr(ctx, ro.pkg, comp_expr)
		if aerr != "" { return nil, aerr }
		if arr_t.kind != .ARRAY || arr_t.elem == nil || !is_int_kind(arr_t.elem.kind) {
			return nil, pos_err(pos, "rodata array '%s' must be a fixed integer array", ro.odin_name)
		}
		ro.type = arr_t
		ro.vals = make([]u64, arr_t.arr_len)
		ctx.visited_ro_arrays[key] = true
		append(&ctx.ordered_ro_arrays, ro)
		return ro, ""
	}
	comp, is_comp := comp_expr.derived.(^ast.Comp_Lit)
	if !is_comp || comp.type == nil {
		return nil, pos_err(pos, "invalid rodata array '%s'", ro.odin_name)
	}
	arr_t, aerr := resolve_type_expr(ctx, ro.pkg, comp.type)
	if aerr != "" { return nil, aerr }
	if arr_t.kind != .ARRAY || arr_t.elem == nil || !is_int_kind(arr_t.elem.kind) {
		return nil, pos_err(comp.pos, "rodata array '%s' must be a fixed integer array", ro.odin_name)
	}
	if len(comp.elems) != arr_t.arr_len {
		return nil, pos_err(comp.pos, "rodata array '%s' length mismatch", ro.odin_name)
	}
	vals := make([]u64, arr_t.arr_len)
	for el, i in comp.elems {
		lit, lok := ast.unparen_expr(el).derived.(^ast.Basic_Lit)
		if !lok || lit.tok.kind != .Integer {
			return nil, pos_err(el.pos, "rodata array '%s' elements must be integer literals", ro.odin_name)
		}
		uv, uok := strconv.parse_u64(lit.tok.text)
		if !uok {
			return nil, pos_err(el.pos, "cannot parse integer literal '%s' in rodata array", lit.tok.text)
		}
		vals[i] = uv
	}
	ro.type = arr_t
	ro.vals = vals
	ctx.visited_ro_arrays[key] = true
	append(&ctx.ordered_ro_arrays, ro)
	return ro, ""
}

@(private)
is_heap_struct_scalar_field :: proc(t: Odin_Type) -> bool {
	#partial switch t.kind {
	case .BOOL, .U8, .U32, .I32, .I64, .U64, .ENUM:
		return true
	}
	return false
}

@(private)
heap_struct_field_byte_size :: proc(t: Odin_Type) -> (int, bool) {
	if is_heap_arr_type(t) {
		eb := 1
		if t.elem.kind == .U64 { eb = 8 } else if t.elem.kind == .U32 { eb = 4 }
		return t.arr_len * eb, true
	}
	#partial switch t.kind {
	case .BOOL, .U8, .ENUM: return 1, true
	case .U32, .I32:        return 4, true
	case .I64, .U64:        return 8, true
	}
	return 0, false
}

@(private)
is_heap_struct_type :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> (^Struct_Info, bool) {
	if !ctx.sep_heap || t.kind != .STRUCT { return nil, false }
	sinfo, ok := find_struct_info(ctx, t)
	if !ok || len(sinfo.fields) == 0 { return nil, false }
	has_arr := false
	for fld in sinfo.fields {
		if is_heap_arr_type(fld.type) {
			has_arr = true
		} else if !is_heap_struct_scalar_field(fld.type) {
			return nil, false
		}
	}
	if !has_arr { return nil, false }
	sinfo.is_heap_struct = true
	return sinfo, true
}

@(private)
resolve_ro_struct :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key, pos: tokenizer.Pos) -> (^Ro_Struct_Info, string) {
	key := canonical_key(ctx, key_in)
	if rs, ok := ctx.ro_structs[key]; ok && ctx.visited_ro_structs[key] {
		return rs, ""
	}
	ro, has_ro := ctx.ro_arrays[key]
	if !has_ro {
		return nil, pos_err(pos, "unknown rodata struct '%s'", key_in.name)
	}
	comp_expr, cok := ctx.type_defs[key]
	if !cok {
		return nil, pos_err(pos, "missing rodata struct definition '%s'", ro.odin_name)
	}
	comp, is_comp := comp_expr.derived.(^ast.Comp_Lit)
	if !is_comp || comp.type == nil {
		return nil, pos_err(pos, "invalid rodata struct '%s'", ro.odin_name)
	}
	st_t, serr := resolve_type_expr(ctx, ro.pkg, comp.type)
	if serr != "" { return nil, serr }
	sinfo, is_hs := is_heap_struct_type(ctx, st_t)
	if !is_hs {
		return nil, pos_err(comp.pos, "rodata struct '%s' is not a sep-heap array struct", ro.odin_name)
	}
	if len(comp.elems) != len(sinfo.fields) {
		return nil, pos_err(comp.pos, "rodata struct '%s' field count mismatch", ro.odin_name)
	}
	rfields := make([]Ro_Struct_Field, len(sinfo.fields))
	for el, fi in comp.elems {
		fld := sinfo.fields[fi]
		if fld.type.elem == nil || fld.type.elem.kind != .U64 {
			return nil, pos_err(el.pos, "rodata struct '%s' field '%s' must be [N]u64", ro.odin_name, fld.name)
		}
		fval := ast.unparen_expr(el)
		if fv, is_fv := fval.derived.(^ast.Field_Value); is_fv {
			fid, ok := ast.unparen_expr(fv.field).derived.(^ast.Ident)
			if !ok || fid.name != fld.name {
				return nil, pos_err(el.pos, "rodata struct '%s' field mismatch: expected '%s'", ro.odin_name, fld.name)
			}
			fval = ast.unparen_expr(fv.value)
		}
		fcomp, is_fcomp := fval.derived.(^ast.Comp_Lit)
		if !is_fcomp || len(fcomp.elems) != fld.type.arr_len {
			return nil, pos_err(el.pos, "rodata struct '%s' field '%s' must be a fixed array literal", ro.odin_name, fld.name)
		}
		vals := make([]u64, fld.type.arr_len)
		for fel, vi in fcomp.elems {
			lit, lok := ast.unparen_expr(fel).derived.(^ast.Basic_Lit)
			if !lok || lit.tok.kind != .Integer {
				return nil, pos_err(fel.pos, "rodata struct '%s' elements must be integer literals", ro.odin_name)
			}
			uv, uok := strconv.parse_u64(lit.tok.text)
			if !uok {
				return nil, pos_err(fel.pos, "cannot parse integer literal '%s' in rodata struct", lit.tok.text)
			}
			vals[vi] = uv
		}
		rfields[fi] = Ro_Struct_Field{name = fld.name, vals = vals}
	}
	rs := new(Ro_Struct_Info)
	rs^ = Ro_Struct_Info{
		pkg         = ro.pkg,
		odin_name   = ro.odin_name,
		lean_name   = ro.lean_name,
		struct_type = st_t,
		fields      = rfields,
	}
	ctx.ro_structs[key] = rs
	ctx.visited_ro_structs[key] = true
	return rs, ""
}

@(private)
ro_is_struct :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key) -> bool {
	key := canonical_key(ctx, key_in)
	ro, ok := ctx.ro_arrays[key]
	if !ok { return false }
	comp_expr, cok := ctx.type_defs[key]
	if !cok { return false }
	comp, is_comp := comp_expr.derived.(^ast.Comp_Lit)
	if !is_comp || comp.type == nil { return false }
	st_t, serr := resolve_type_expr(ctx, ro.pkg, comp.type)
	if serr != "" { return false }
	_, is_hs := is_heap_struct_type(ctx, st_t)
	return is_hs
}

@(private)
expr_uses_raw_data_cast_on :: proc(expr: ^ast.Expr, name: string) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Call_Expr:
		ce := ast.unparen_expr(n.expr)
		if _, is_pt := ce.derived.(^ast.Pointer_Type); is_pt && len(n.args) == 1 {
			if se, sok := raw_data_slice_arg(n.args[0]); sok {
				if sid, ok := ast.unparen_expr(se).derived.(^ast.Ident); ok && sid.name == name {
					return true
				}
			}
		}
		if expr_uses_raw_data_cast_on(n.expr, name) { return true }
		for a in n.args {
			if expr_uses_raw_data_cast_on(a, name) { return true }
		}
	case ^ast.Unary_Expr:
		return expr_uses_raw_data_cast_on(n.expr, name)
	case ^ast.Binary_Expr:
		return expr_uses_raw_data_cast_on(n.left, name) || expr_uses_raw_data_cast_on(n.right, name)
	case ^ast.Type_Cast:
		return expr_uses_raw_data_cast_on(n.expr, name)
	case ^ast.Selector_Expr:
		return expr_uses_raw_data_cast_on(n.expr, name)
	case ^ast.Index_Expr:
		return expr_uses_raw_data_cast_on(n.expr, name) || expr_uses_raw_data_cast_on(n.index, name)
	}
	return false
}

@(private)
stmt_uses_raw_data_cast_on :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts { if stmt_uses_raw_data_cast_on(st, name) { return true } }
	case ^ast.If_Stmt:
		return stmt_uses_raw_data_cast_on(s.init, name) || expr_uses_raw_data_cast_on(s.cond, name) ||
			stmt_uses_raw_data_cast_on(s.body, name) || stmt_uses_raw_data_cast_on(s.else_stmt, name)
	case ^ast.For_Stmt:
		return stmt_uses_raw_data_cast_on(s.init, name) || expr_uses_raw_data_cast_on(s.cond, name) ||
			stmt_uses_raw_data_cast_on(s.post, name) || stmt_uses_raw_data_cast_on(s.body, name)
	case ^ast.Range_Stmt:
		return stmt_uses_raw_data_cast_on(s.init, name) || expr_uses_raw_data_cast_on(s.expr, name) ||
			stmt_uses_raw_data_cast_on(s.body, name)
	case ^ast.Value_Decl:
		for v in s.values { if expr_uses_raw_data_cast_on(v, name) { return true } }
	case ^ast.Assign_Stmt:
		for l in s.lhs { if expr_uses_raw_data_cast_on(l, name) { return true } }
		for r in s.rhs { if expr_uses_raw_data_cast_on(r, name) { return true } }
	case ^ast.Expr_Stmt:
		return expr_uses_raw_data_cast_on(s.expr, name)
	case ^ast.Return_Stmt:
		for r in s.results { if expr_uses_raw_data_cast_on(r, name) { return true } }
	case ^ast.Defer_Stmt:
		return stmt_uses_raw_data_cast_on(s.stmt, name)
	}
	return false
}

@(private)
expr_checks_slice_nil :: proc(expr: ^ast.Expr, name: string) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Binary_Expr:
		if n.op.kind == .Cmp_Eq || n.op.kind == .Not_Eq {
			lid, lok := ast.unparen_expr(n.left).derived.(^ast.Ident)
			rid, rok := ast.unparen_expr(n.right).derived.(^ast.Ident)
			if lok && rok && ((lid.name == name && rid.name == "nil") || (rid.name == name && lid.name == "nil")) {
				return true
			}
		}
		return expr_checks_slice_nil(n.left, name) || expr_checks_slice_nil(n.right, name)
	case ^ast.Unary_Expr:
		return expr_checks_slice_nil(n.expr, name)
	case ^ast.Ternary_If_Expr:
		return expr_checks_slice_nil(n.cond, name) || expr_checks_slice_nil(n.x, name) || expr_checks_slice_nil(n.y, name)
	}
	return false
}

@(private)
stmt_checks_slice_nil :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts { if stmt_checks_slice_nil(st, name) { return true } }
	case ^ast.If_Stmt:
		return stmt_checks_slice_nil(s.init, name) || expr_checks_slice_nil(s.cond, name) ||
			stmt_checks_slice_nil(s.body, name) || stmt_checks_slice_nil(s.else_stmt, name)
	case ^ast.For_Stmt:
		return stmt_checks_slice_nil(s.init, name) || expr_checks_slice_nil(s.cond, name) ||
			stmt_checks_slice_nil(s.post, name) || stmt_checks_slice_nil(s.body, name)
	case ^ast.Range_Stmt:
		return stmt_checks_slice_nil(s.init, name) || stmt_checks_slice_nil(s.body, name)
	case ^ast.Switch_Stmt:
		return stmt_checks_slice_nil(s.body, name)
	case ^ast.Case_Clause:
		for st in s.body { if stmt_checks_slice_nil(st, name) { return true } }
	}
	return false
}

@(private)
stmt_reslices_ident :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts { if stmt_reslices_ident(st, name) { return true } }
	case ^ast.If_Stmt:
		return stmt_reslices_ident(s.body, name) || stmt_reslices_ident(s.else_stmt, name)
	case ^ast.For_Stmt:
		return stmt_reslices_ident(s.body, name)
	case ^ast.Range_Stmt:
		return stmt_reslices_ident(s.body, name)
	case ^ast.Switch_Stmt:
		return stmt_reslices_ident(s.body, name)
	case ^ast.Case_Clause:
		for st in s.body { if stmt_reslices_ident(st, name) { return true } }
	case ^ast.Assign_Stmt:
		if s.op.kind == .Eq && len(s.lhs) == 1 && len(s.rhs) == 1 {
			if lid, lok := ast.unparen_expr(s.lhs[0]).derived.(^ast.Ident); lok && lid.name == name {
				if sl, sok := ast.unparen_expr(s.rhs[0]).derived.(^ast.Slice_Expr); sok {
					if sid, id_ok := ast.unparen_expr(sl.expr).derived.(^ast.Ident); id_ok && sid.name == name {
						return true
					}
				}
			}
		}
	}
	return false
}

@(private)
node_refs_ident :: proc(node: ^ast.Node, name: string) -> bool {
	if node == nil { return false }
	State :: struct {
		target: string,
		found:  bool,
	}
	st := State{target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.found { return nil }
		if id, ok := n.derived.(^ast.Ident); ok && id.name == s.target {
			s.found = true
			return nil
		}
		if sel, ok := n.derived.(^ast.Selector_Expr); ok {
			ast.walk(visitor, sel.expr)
			return nil
		}
		if fv, ok := n.derived.(^ast.Field_Value); ok {
			ast.walk(visitor, fv.value)
			return nil
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, node)
	return st.found
}

// Fail-closed whitelist when a mutated slice parameter is re-sliced via `dst = dst[k:]`
// using `mut_slice_off_var`: `name` may only appear in `dst := dst` self-rebindings,
// `dst = dst[k:]` (with `high == nil`), and `endian.unchecked_put_u{32,64}le(dst[lo:hi], val)`.
@(private)
validate_mut_slice_off_stmt :: proc(stmt: ^ast.Stmt, name: string) -> string {
	if stmt == nil { return "" }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts {
			if err := validate_mut_slice_off_stmt(st, name); err != "" { return err }
		}
	case ^ast.If_Stmt:
		if err := validate_mut_slice_off_stmt(s.init, name); err != "" { return err }
		if node_refs_ident(s.cond, name) {
			return pos_err(s.cond.pos, "unsupported use of re-sliced mutable slice '%s' in if condition", name)
		}
		if err := validate_mut_slice_off_stmt(s.body, name); err != "" { return err }
		return validate_mut_slice_off_stmt(s.else_stmt, name)
	case ^ast.For_Stmt:
		if err := validate_mut_slice_off_stmt(s.init, name); err != "" { return err }
		if node_refs_ident(s.cond, name) {
			return pos_err(s.cond.pos, "unsupported use of re-sliced mutable slice '%s' in loop condition", name)
		}
		if err := validate_mut_slice_off_stmt(s.post, name); err != "" { return err }
		return validate_mut_slice_off_stmt(s.body, name)
	case ^ast.Range_Stmt:
		if node_refs_ident(s.expr, name) {
			return pos_err(s.expr.pos, "unsupported use of re-sliced mutable slice '%s' in range loop", name)
		}
		if err := validate_mut_slice_off_stmt(s.init, name); err != "" { return err }
		return validate_mut_slice_off_stmt(s.body, name)
	case ^ast.Switch_Stmt:
		if err := validate_mut_slice_off_stmt(s.init, name); err != "" { return err }
		if node_refs_ident(s.cond, name) {
			return pos_err(s.cond.pos, "unsupported use of re-sliced mutable slice '%s' in switch condition", name)
		}
		return validate_mut_slice_off_stmt(s.body, name)
	case ^ast.Case_Clause:
		for c in s.list {
			if node_refs_ident(c, name) {
				return pos_err(c.pos, "unsupported use of re-sliced mutable slice '%s' in case clause", name)
			}
		}
		for st in s.body {
			if err := validate_mut_slice_off_stmt(st, name); err != "" { return err }
		}
	case ^ast.When_Stmt:
		if err := validate_mut_slice_off_stmt(s.body, name); err != "" { return err }
		return validate_mut_slice_off_stmt(s.else_stmt, name)
	case ^ast.Defer_Stmt:
		return validate_mut_slice_off_stmt(s.stmt, name)
	case ^ast.Value_Decl:
		for i in 0 ..< len(s.values) {
			if !node_refs_ident(s.values[i], name) { continue }
			is_self := false
			if i < len(s.names) {
				if nid, nok := ast.unparen_expr(s.names[i]).derived.(^ast.Ident); nok && nid.name == name {
					if vid, vok := ast.unparen_expr(s.values[i]).derived.(^ast.Ident); vok && vid.name == name {
						is_self = true
					}
				}
			}
			if !is_self {
				return pos_err(s.values[i].pos, "unsupported use of re-sliced mutable slice '%s' in declaration", name)
			}
		}
		for i in 0 ..< len(s.names) {
			if nid, nok := ast.unparen_expr(s.names[i]).derived.(^ast.Ident); nok && nid.name == name {
				is_self := false
				if i < len(s.values) {
					if vid, vok := ast.unparen_expr(s.values[i]).derived.(^ast.Ident); vok && vid.name == name {
						is_self = true
					}
				}
				if !is_self {
					return pos_err(s.names[i].pos, "unsupported rebinding of re-sliced mutable slice '%s'", name)
				}
			}
		}
	case ^ast.Assign_Stmt:
		if s.op.kind == .Eq && len(s.lhs) == 1 && len(s.rhs) == 1 {
			if lid, lok := ast.unparen_expr(s.lhs[0]).derived.(^ast.Ident); lok && lid.name == name {
				if sl, sok := ast.unparen_expr(s.rhs[0]).derived.(^ast.Slice_Expr); sok && sl.high == nil {
					if sid, id_ok := ast.unparen_expr(sl.expr).derived.(^ast.Ident); id_ok && sid.name == name {
						if node_refs_ident(sl.low, name) {
							return pos_err(sl.low.pos, "unsupported use of re-sliced mutable slice '%s' in slice offset", name)
						}
						return ""
					}
				}
			}
		}
		for lhs in s.lhs {
			if node_refs_ident(lhs, name) {
				return pos_err(lhs.pos, "unsupported assignment target using re-sliced mutable slice '%s'", name)
			}
		}
		for rhs in s.rhs {
			if node_refs_ident(rhs, name) {
				return pos_err(rhs.pos, "unsupported use of re-sliced mutable slice '%s' in assignment", name)
			}
		}
	case ^ast.Expr_Stmt:
		if call, ok := ast.unparen_expr(s.expr).derived.(^ast.Call_Expr); ok && len(call.args) == 2 {
			if sel, sok := ast.unparen_expr(call.expr).derived.(^ast.Selector_Expr); sok {
				if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && pid.name == "endian" &&
				   (sel.field.name == "unchecked_put_u64le" || sel.field.name == "unchecked_put_u32le") {
					if sl, is_sl := ast.unparen_expr(call.args[0]).derived.(^ast.Slice_Expr); is_sl && sl.interval.kind == .Colon {
						if sid, id_ok := ast.unparen_expr(sl.expr).derived.(^ast.Ident); id_ok && sid.name == name {
							if node_refs_ident(sl.low, name) || node_refs_ident(sl.high, name) || node_refs_ident(call.args[1], name) {
								return pos_err(s.pos, "unsupported use of re-sliced mutable slice '%s' in endian.%s", name, sel.field.name)
							}
							return ""
						}
					}
				}
			}
		}
		if node_refs_ident(s.expr, name) {
			return pos_err(s.pos, "unsupported use of re-sliced mutable slice '%s' in statement", name)
		}
	case ^ast.Return_Stmt:
		for r in s.results {
			if node_refs_ident(r, name) {
				return pos_err(r.pos, "unsupported use of re-sliced mutable slice '%s' in return", name)
			}
		}
	case:
		if node_refs_ident(stmt, name) {
			return pos_err(stmt.pos, "unsupported use of re-sliced mutable slice '%s'", name)
		}
	}
	return ""
}

@(private)
resolve_default_param_expr :: proc(ctx: ^Capture_Ctx, pkg: string, expr: ^ast.Expr) -> (string, Odin_Type, bool) {
	e := ast.unparen_expr(expr)
	if id, ok := e.derived.(^ast.Ident); ok {
		if id.name == "true" || id.name == "false" {
			return id.name, Odin_Type{kind = .BOOL}, true
		}
		key := canonical_key(ctx, Sym_Key{pkg = pkg, name = id.name})
		if ci, cok := ctx.consts[key]; cok {
			if ci.is_string && ci.expr != nil {
				if bs, bok := eval_const_string_bytes(ctx, ci.pkg, ci.expr); bok {
					return bytes_to_lean_odin_string(bs), Odin_Type{kind = .STRING}, true
				}
				return "", Odin_Type{}, false
			}
			val := ci.has_u64 ? i64(ci.val_u64) : ci.val_i64
			return fmt.tprintf("(%d : %s)", val, lean_type_name(ci.type)), ci.type, true
		}
	}
	if sel, sok := e.derived.(^ast.Selector_Expr); sok {
		if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
			tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
			ckey := Sym_Key{pkg = tpkg, name = sel.field.name}
			if al, aok := ctx.aliases[ckey]; aok {
				ekey := Sym_Key{pkg = tpkg, name = al.target_pkg}
				if einfo, eok := ctx.enums[ekey]; eok {
					if _, err := resolve_enum(ctx, ekey, expr.pos); err == "" {
						et := Odin_Type{kind = .ENUM, name = einfo.lean_name, pkg = einfo.pkg}
						return fmt.tprintf("%s.%s", einfo.lean_name, al.target_name), et, true
					}
				}
			}
			ekey := Sym_Key{pkg = pkg, name = pid.name}
			if einfo, eok := ctx.enums[ekey]; eok {
				if _, err := resolve_enum(ctx, ekey, expr.pos); err == "" {
					et := Odin_Type{kind = .ENUM, name = einfo.lean_name, pkg = einfo.pkg}
					return fmt.tprintf("%s.%s", einfo.lean_name, sel.field.name), et, true
				}
			}
		}
	}
	if bl, bok := e.derived.(^ast.Basic_Lit); bok && bl.tok.kind == .String {
		if bytes, pok := parse_string_bytes(bl.tok.text); pok {
			return bytes_to_lean_odin_string(bytes), Odin_Type{kind = .STRING}, true
		}
	}
	if ct, uv, iv, hu, hi, cok := parse_const_int_expr(e); cok {
		val := hu ? i64(uv) : iv
		_ = hi
		return fmt.tprintf("(%d : %s)", val, lean_type_name(ct)), ct, true
	}
	return "", Odin_Type{}, false
}

@(private)
eval_when_int :: proc(expr: ^ast.Expr) -> (i64, bool) {
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Basic_Lit:
		if n.tok.kind == .Integer {
			if iv, ok := strconv.parse_i64(n.tok.text); ok { return iv, true }
		}
	case ^ast.Call_Expr:
		if id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok && id.name == "size_of" && len(n.args) == 1 {
			if tid, tok := ast.unparen_expr(n.args[0]).derived.(^ast.Ident); tok {
				switch tid.name {
				case "int", "uint", "i64", "u64": return 8, true
				case "i32", "u32": return 4, true
				case "i16", "u16": return 2, true
				case "i8", "u8", "byte", "bool": return 1, true
				}
			}
		}
	}
	return 0, false
}

@(private)
eval_when_cond :: proc(ctx: ^Capture_Ctx, cond: ^ast.Expr) -> (bool, string) {
	if cond == nil { return false, "nil when condition" }
	e := ast.unparen_expr(cond)
	#partial switch n in e.derived {
	case ^ast.Ident:
		if bv, ok := ctx.mono_bools[n.name]; ok { return bv, "" }
		if n.name == "true" { return true, "" }
		if n.name == "false" { return false, "" }
		return false, pos_err(cond.pos, "unsupported when condition identifier '%s'", n.name)
	case ^ast.Binary_Expr:
		if n.op.kind == .Cmp_Or || n.op.kind == .Cmp_And {
			lb, lerr := eval_when_cond(ctx, n.left)
			if lerr != "" { return false, lerr }
			rb, rerr := eval_when_cond(ctx, n.right)
			if rerr != "" { return false, rerr }
			return n.op.kind == .Cmp_Or ? (lb || rb) : (lb && rb), ""
		}
		if li, lok := eval_when_int(n.left); lok {
			if ri, rok := eval_when_int(n.right); rok {
				#partial switch n.op.kind {
				case .Cmp_Eq: return li == ri, ""
				case .Not_Eq: return li != ri, ""
				case .Lt:     return li < ri, ""
				case .Lt_Eq:  return li <= ri, ""
				case .Gt:     return li > ri, ""
				case .Gt_Eq:  return li >= ri, ""
				}
			}
		}
		if n.op.kind != .Cmp_Eq && n.op.kind != .Not_Eq {
			return false, pos_err(cond.pos, "unsupported when condition operator '%s'", n.op.text)
		}
		lid, lok := ast.unparen_expr(n.left).derived.(^ast.Ident)
		rid, rok := ast.unparen_expr(n.right).derived.(^ast.Ident)
		if !lok || !rok {
			return false, pos_err(cond.pos, "when comparison must compare two identifiers")
		}
		lhs := lid.name
		if mn, mok := ctx.mono_type_names[lid.name]; mok { lhs = mn }
		rhs := rid.name
		if mn, mok := ctx.mono_type_names[rid.name]; mok { rhs = mn }
		eq := (lhs == rhs)
		return n.op.kind == .Cmp_Eq ? eq : !eq, ""
	}
	return false, pos_err(cond.pos, "unsupported 'when' condition %T", e.derived)
}

@(private)
resolve_type_expr :: proc(ctx: ^Capture_Ctx, pkg: string, expr: ^ast.Expr) -> (Odin_Type, string) {
	if expr == nil {
		return Odin_Type{}, "missing type expression"
	}
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		switch n.name {
		case "bool":         return Odin_Type{kind = .BOOL}, ""
		case "u8", "byte":   return Odin_Type{kind = .U8}, ""
		case "i8":           return Odin_Type{kind = .I8}, ""
		case "u16":          return Odin_Type{kind = .U16}, ""
		case "i16":          return Odin_Type{kind = .I16}, ""
		case "i32", "rune":  return Odin_Type{kind = .I32}, ""
		case "u32":          return Odin_Type{kind = .U32}, ""
		case "i64", "int":   return Odin_Type{kind = .I64}, ""
		case "u64", "uint":  return Odin_Type{kind = .U64}, ""
		case "i128":         return Odin_Type{kind = .I128}, ""
		case "u128":         return Odin_Type{kind = .U128}, ""
		case "f64":          return Odin_Type{kind = .F64}, ""
		case "string":       return Odin_Type{kind = .STRING}, ""
		case "rawptr":
			if ctx.sep_heap { return Odin_Type{kind = .RAWPTR}, "" }
		}
		if mt, is_mono := ctx.mono_types[n.name]; is_mono {
			return mt, ""
		}
		return resolve_named_type(ctx, pkg, n.name, e.pos)

	case ^ast.Selector_Expr:
		pident, p_ok := ast.unparen_expr(n.expr).derived.(^ast.Ident)
		if !p_ok {
			return Odin_Type{}, pos_err(e.pos, "unsupported qualified type expression")
		}
		if !ctx.sep_heap && pident.name == "strings" && n.field.name == "Builder" {
			return Odin_Type{kind = .STRING_BUILDER}, ""
		}
		tpkg := (pident.name == ctx.primary_pkg_name) ? "" : pident.name
		return resolve_named_type(ctx, tpkg, n.field.name, e.pos)

	case ^ast.Poly_Type:
		if n.type == nil {
			return Odin_Type{}, pos_err(e.pos, "unsupported polymorphic type")
		}
		if n.specialization != nil {
			return Odin_Type{}, pos_err(e.pos, "specialized polymorphic type '$%s' is unsupported", n.type.name)
		}
		mt, is_mono := ctx.mono_types[n.type.name]
		if !is_mono {
			return Odin_Type{}, pos_err(e.pos, "unbound polymorphic type '$%s' (requires --mono=%s=<type>)", n.type.name, n.type.name)
		}
		return mt, ""

	case ^ast.Call_Expr:
		base_id, base_ok := ast.unparen_expr(n.expr).derived.(^ast.Ident)
		if !base_ok {
			return Odin_Type{}, pos_err(e.pos, "unsupported call expression in type position")
		}
		key := canonical_key(ctx, Sym_Key{pkg = pkg, name = base_id.name})
		sraw, is_struct := ctx.structs[key]
		if !is_struct || sraw.ast_type == nil || sraw.ast_type.poly_params == nil {
			return Odin_Type{}, pos_err(e.pos, "unsupported type instantiation '%s(...)' (expected a polymorphic struct)", base_id.name)
		}
		pnames, pnerr := poly_param_names(sraw.ast_type.poly_params)
		if pnerr != "" { return Odin_Type{}, pos_err(e.pos, "%s", pnerr) }
		if len(n.args) != len(pnames) {
			return Odin_Type{}, pos_err(e.pos, "polymorphic struct '%s' expects %d type argument(s), got %d", base_id.name, len(pnames), len(n.args))
		}
		for arg, ai in n.args {
			pname := pnames[ai]
			bound_t, bound := ctx.mono_types[pname]
			if !bound {
				return Odin_Type{}, pos_err(e.pos, "unbound polymorphic type '$%s' in struct '%s' (requires --mono=%s=<type>)", pname, base_id.name, pname)
			}
			arg_t, aerr := resolve_type_expr(ctx, pkg, arg)
			if aerr != "" { return Odin_Type{}, aerr }
			if !types_equal(arg_t, bound_t) {
				return Odin_Type{}, pos_err(e.pos, "type argument for '$%s' in '%s' does not match --mono binding", pname, base_id.name)
			}
		}
		sinfo, serr := resolve_struct(ctx, key, e.pos)
		if serr != "" { return Odin_Type{}, serr }
		return Odin_Type{kind = .STRUCT, name = sinfo.lean_name, pkg = sinfo.pkg}, ""

	case ^ast.Array_Type:
		if n.tag != nil {
			return Odin_Type{}, pos_err(e.pos, "tagged/enumerated array types are unsupported")
		}
		elem_t, err := resolve_type_expr(ctx, pkg, n.elem)
		if err != "" { return Odin_Type{}, err }
		elem_ptr := new(Odin_Type)
		elem_ptr^ = elem_t
		if n.len == nil {
			return Odin_Type{kind = .SLICE, elem = elem_ptr}, ""
		}
		arr_len, ok := eval_const_len(ctx, pkg, n.len)
		if !ok {
			return Odin_Type{}, pos_err(e.pos, "array length must be a non-negative integer constant")
		}
		return Odin_Type{kind = .ARRAY, elem = elem_ptr, arr_len = arr_len}, ""

	case ^ast.Dynamic_Array_Type:
		if ctx.sep_heap || n.tag != nil {
			return Odin_Type{}, pos_err(e.pos, "dynamic array type is unsupported")
		}
		elem_t, err := resolve_type_expr(ctx, pkg, n.elem)
		if err != "" { return Odin_Type{}, err }
		if type_contains_opaque(ctx, elem_t) {
			return Odin_Type{}, pos_err(e.pos, "dynamic array of opaque element type is unsupported")
		}
		elem_ptr := new(Odin_Type)
		elem_ptr^ = elem_t
		return Odin_Type{kind = .SLICE, elem = elem_ptr, is_dyn = true}, ""

	case ^ast.Pointer_Type:
		if n.tag != nil {
			return Odin_Type{}, pos_err(e.pos, "tagged pointer types are unsupported")
		}
		elem_t, err := resolve_type_expr(ctx, pkg, n.elem)
		if err != "" { return Odin_Type{}, err }
		if elem_t.kind == .PTR {
			return Odin_Type{}, pos_err(e.pos, "nested pointer types (^^T) are unsupported")
		}
		elem_ptr := new(Odin_Type)
		elem_ptr^ = elem_t
		return Odin_Type{kind = .PTR, elem = elem_ptr}, ""
	}
	return Odin_Type{}, pos_err(e.pos, "unsupported type AST node %T", e.derived)
}

@(private)
resolve_comp_lit_type :: proc(ctx: ^Capture_Ctx, pkg: string, n: ^ast.Comp_Lit) -> (Odin_Type, string) {
	if n.type == nil { return Odin_Type{}, "" }
	if at, is_arr := ast.unparen_expr(n.type).derived.(^ast.Array_Type); is_arr && at.len != nil && at.tag == nil {
		if un, is_un := ast.unparen_expr(at.len).derived.(^ast.Unary_Expr); is_un && un.op.kind == .Question && un.expr == nil {
			if len(n.elems) == 0 {
				return Odin_Type{}, pos_err(n.pos, "empty inferred-length array literal '[?]T{}' unsupported (fail-closed)")
			}
			for el in n.elems {
				if _, is_fv := ast.unparen_expr(el).derived.(^ast.Field_Value); is_fv {
					return Odin_Type{}, pos_err(el.pos, "keyed inferred-length array literal '[?]T{...}' unsupported (fail-closed)")
				}
			}
			elem_t, eerr := resolve_type_expr(ctx, pkg, at.elem)
			if eerr != "" { return Odin_Type{}, eerr }
			ep := new(Odin_Type)
			ep^ = elem_t
			return Odin_Type{kind = .ARRAY, elem = ep, arr_len = len(n.elems)}, ""
		}
	}
	return resolve_type_expr(ctx, pkg, n.type)
}

@(private)
resolve_proc :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key) -> string {
	key := canonical_key(ctx, key_in)
	if ctx.visited_procs[key] {
		return ""
	}
	if ctx.visiting_procs[key] {
		return fmt.tprintf("capture: recursive procedure '%s' is unsupported (fail-closed)", key.name)
	}
	info, ok := ctx.procs[key]
	if !ok {
		return fmt.tprintf("capture: requested procedure '%s' not found", key.name)
	}
	ctx.visiting_procs[key] = true
	defer delete_key(&ctx.visiting_procs, key)

	lit := info.lit
	if lit.body == nil {
		return pos_err(lit.pos, "foreign procedure '%s' without body is unsupported", info.odin_name)
	}
	if lit.type == nil || lit.type.params == nil {
		return pos_err(lit.pos, "procedure '%s' must have explicit params", info.odin_name)
	}
	if lit.type.diverging {
		return pos_err(lit.pos, "diverging procedure '%s' is unsupported", info.odin_name)
	}
	if lit.type.generic && len(ctx.mono_types) == 0 && len(ctx.mono_bools) == 0 {
		return pos_err(lit.pos, "generic procedure '%s' requires --mono bindings (fail-closed)", info.odin_name)
	}

	spec_props, spec_err := scan_inline_specs(ctx, info, lit)
	if spec_err != "" { return spec_err }

	params: [dynamic]Proc_Param
	mono_indices: [dynamic]int
	mono_names: [dynamic]string
	erased_alloc_indices: [dynamic]int
	erased_alloc_names: [dynamic]string
	locals := make(map[string]Local_Info)
	mut_ptr_count := 0
	mut_ptr_name := ""
	mut_ptr_idx := -1
	mut_ptr_type := Odin_Type{}
	orig_idx := 0
	has_variadic := false
	for fld, fld_idx in lit.type.params.list {
		is_default_nil := false
		is_erased_alloc := false
		default_expr: ^ast.Expr = nil
		default_inferred_t := Odin_Type{}
		if fld.default_value != nil {
			if is_context_alloc_expr(fld.default_value) {
				alloc_type_ok := fld.type == nil
				if !alloc_type_ok {
					if tsel, tok := ast.unparen_expr(fld.type).derived.(^ast.Selector_Expr); tok {
						if tpid, tpok := ast.unparen_expr(tsel.expr).derived.(^ast.Ident); tpok && tpid.name == "mem" && tsel.field.name == "Allocator" {
							alloc_type_ok = true
						}
					}
				}
				if !alloc_type_ok {
					return pos_err(fld.pos, "erased allocator default parameter must have implicit or mem.Allocator type")
				}
				is_erased_alloc = true
			}
			if !is_erased_alloc && ctx.sep_heap {
				if did, dok := ast.unparen_expr(fld.default_value).derived.(^ast.Ident); dok && did.name == "nil" {
					is_default_nil = true
				}
			}
			if !is_erased_alloc && !is_default_nil {
				_, dt, dok := resolve_default_param_expr(ctx, info.pkg, fld.default_value)
				if !dok {
					return pos_err(fld.pos, "default parameter values are unsupported")
				}
				default_expr = fld.default_value
				default_inferred_t = dt
			}
		}
		pt := Odin_Type{}
		pt_resolved := false
		is_variadic := false
		for nm in fld.names {
			cur_idx := orig_idx
			orig_idx += 1
			if is_erased_alloc {
				aid, aid_ok := nm.derived.(^ast.Ident)
				if !aid_ok || aid.name == "_" {
					return pos_err(nm.pos, "unsupported erased allocator parameter name")
				}
				append(&erased_alloc_indices, cur_idx)
				append(&erased_alloc_names, aid.name)
				continue
			}
			if poly, is_poly := nm.derived.(^ast.Poly_Type); is_poly {
				if poly.type == nil {
					return pos_err(nm.pos, "unsupported polymorphic parameter")
				}
				if poly.specialization != nil {
					return pos_err(nm.pos, "specialized polymorphic parameter '$%s' is unsupported", poly.type.name)
				}
				pname := poly.type.name
				if _, is_bool := ctx.mono_bools[pname]; is_bool {
					rt, rerr := resolve_type_expr(ctx, info.pkg, fld.type)
					if fld.type == nil || rerr != "" || rt.kind != .BOOL {
						return pos_err(nm.pos, "polymorphic parameter '$%s' bound to a bool --mono value must have declared type bool", pname)
					}
					append(&mono_indices, cur_idx)
					append(&mono_names, pname)
					continue
				}
				if bt, is_type := ctx.mono_types[pname]; is_type {
					if fld.type != nil {
						if rt, rerr := resolve_type_expr(ctx, info.pkg, fld.type); rerr == "" && !types_equal(rt, bt) {
							return pos_err(nm.pos, "polymorphic parameter '$%s' declared type does not match --mono binding", pname)
						}
					}
					append(&mono_indices, cur_idx)
					append(&mono_names, pname)
					continue
				}
				return pos_err(nm.pos, "unbound polymorphic parameter '$%s' in procedure '%s' (requires --mono=%s=...)", pname, info.odin_name, pname)
			}
			id, id_ok := nm.derived.(^ast.Ident)
			if !id_ok {
				return pos_err(nm.pos, "unsupported parameter pattern")
			}
			if !pt_resolved {
				if fld.type == nil && default_expr != nil {
					pt = default_inferred_t
					pt_resolved = true
				} else if fld.type != nil {
					if ell, is_ell := ast.unparen_expr(fld.type).derived.(^ast.Ellipsis); is_ell {
						if ell.expr == nil {
							return pos_err(fld.type.pos, "untyped variadic parameter '..any' is unsupported")
						}
						if len(fld.names) != 1 {
							return pos_err(fld.pos, "multi-name variadic parameter is unsupported")
						}
						if fld_idx != len(lit.type.params.list) - 1 {
							return pos_err(fld.pos, "non-trailing variadic parameter is unsupported")
						}
						if is_default_nil || default_expr != nil || is_erased_alloc || fld.default_value != nil {
							return pos_err(fld.pos, "default value on variadic parameter is unsupported")
						}
						elem_t, perr := resolve_type_expr(ctx, info.pkg, ell.expr)
						if perr != "" { return perr }
						if type_contains_opaque(ctx, elem_t) {
							return pos_err(fld.type.pos, "unsupported variadic element type in '%s'", info.odin_name)
						}
						#partial switch elem_t.kind {
						case .PTR, .OPAQUE, .RAWPTR, .HEAP_ARR_PTR, .HEAP_STRUCT_PTR, .HEAP_BYTE_SLICE, .HEAP_SCALAR_PTR, .HEAP_I64_SLICE, .SEP_HEAP:
							return pos_err(fld.type.pos, "unsupported variadic element type in '%s'", info.odin_name)
						}
						elem_ptr := new(Odin_Type)
						elem_ptr^ = elem_t
						pt = Odin_Type{kind = .SLICE, elem = elem_ptr}
						is_variadic = true
						has_variadic = true
						pt_resolved = true
					} else {
						rpt, perr := resolve_type_expr(ctx, info.pkg, fld.type)
						if perr != "" { return perr }
						pt = rpt
						pt_resolved = true
					}
				} else {
					rpt, perr := resolve_type_expr(ctx, info.pkg, fld.type)
					if perr != "" { return perr }
					pt = rpt
					pt_resolved = true
				}
			}
			if pt.is_dyn {
				return pos_err(fld.pos, "by-value dynamic array parameter is unsupported (fail-closed)")
			}
			if pt.kind == .STRING_BUILDER {
				return pos_err(fld.pos, "by-value strings.Builder parameter is unsupported (fail-closed)")
			}
			if pt.kind == .PTR {
				if ctx.sep_heap && pt.elem != nil && pt.elem.kind == .ARRAY && pt.elem.elem != nil && (pt.elem.elem.kind == .U64 || pt.elem.elem.kind == .U32 || pt.elem.elem.kind == .U8) {
					if is_default_nil {
						return pos_err(fld.pos, "default nil value is only supported on sep-heap struct pointers")
					}
					elem_copy := new(Odin_Type)
					elem_copy^ = pt.elem.elem^
					pt = Odin_Type{kind = .HEAP_ARR_PTR, elem = elem_copy, arr_len = pt.elem.arr_len}
				} else if ctx.sep_heap && pt.elem != nil {
					if sinfo, is_hs := is_heap_struct_type(ctx, pt.elem^); is_hs {
						pt = Odin_Type{kind = .HEAP_STRUCT_PTR, name = sinfo.lean_name, pkg = sinfo.pkg, nullable = is_default_nil}
					} else if _, rok := heap_read_fn(pt.elem.kind); rok {
						if is_default_nil {
							return pos_err(fld.pos, "default nil value is only supported on sep-heap struct pointers")
						}
						pt = Odin_Type{kind = .HEAP_SCALAR_PTR, elem = pt.elem}
					} else {
						if is_default_nil {
							return pos_err(fld.pos, "default nil value is only supported on sep-heap struct pointers")
						}
						mut_ptr_count += 1
						mut_ptr_name = id.name
						mut_ptr_idx = len(params)
						mut_ptr_type = pt
					}
				} else {
					if is_default_nil {
						return pos_err(fld.pos, "default nil value is only supported on sep-heap struct pointers")
					}
					mut_ptr_count += 1
					mut_ptr_name = id.name
					mut_ptr_idx = len(params)
					mut_ptr_type = pt
				}
			} else if is_default_nil {
				return pos_err(fld.pos, "default nil value is only supported on sep-heap struct pointers")
			} else if ctx.sep_heap && pt.kind == .SLICE && pt.elem != nil && pt.elem.kind == .U8 && stmt_uses_raw_data_cast_on(lit.body, id.name) {
				pt = Odin_Type{kind = .HEAP_BYTE_SLICE}
			} else if pt.kind == .SLICE && stmt_checks_slice_nil(lit.body, id.name) {
				pt.nullable = true
			}
			append(&params, Proc_Param{name = id.name, type = pt, default_nil = is_default_nil, default_expr = default_expr, is_variadic = is_variadic})
			locals[id.name] = Local_Info{type = pt, is_mut = false}
		}
	}
	info.params = params[:]
	info.mono_param_indices = mono_indices[:]
	info.mono_param_names = mono_names[:]
	info.erased_alloc_param_indices = erased_alloc_indices[:]
	info.erased_alloc_param_names = erased_alloc_names[:]

	mutated_slices := scan_mutated_slice_params(ctx, lit.body, params[:])
	if ctx.sep_heap && len(mutated_slices) > 0 {
		remaining: [dynamic]string
		for mname in mutated_slices {
			upgraded := false
			for &prm in params {
				if prm.name == mname && prm.type.kind == .SLICE && prm.type.elem != nil && prm.type.elem.kind == .I64 {
					prm.type = Odin_Type{kind = .HEAP_I64_SLICE}
					locals[mname] = Local_Info{type = prm.type, is_mut = false}
					upgraded = true
					break
				}
			}
			if !upgraded {
				append(&remaining, mname)
			}
		}
		mutated_slices = remaining[:]
		info.params = params[:]
	}
	mut_count := mut_ptr_count + len(mutated_slices)
	if mut_count > 1 {
		return pos_err(lit.pos, "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)")
	}
	mut_param_name := ""
	mut_param_idx := -1
	mut_param_type := Odin_Type{}
	if mut_count == 1 {
		if mut_ptr_count == 1 {
			mut_param_name = mut_ptr_name
			mut_param_idx = mut_ptr_idx
			mut_param_type = mut_ptr_type
		} else {
			for prm, pi in params {
				if prm.name == mutated_slices[0] {
					mut_param_name = prm.name
					mut_param_idx = pi
					mut_param_type = prm.type
					break
				}
			}
		}
	}

	ro_refs: [dynamic]Sym_Key
	if ctx.sep_heap {
		uses_h, muts_h, uses_stack, refs, serr := scan_heap_usage(ctx, info, lit.body)
		if serr != "" { return serr }
		info.uses_heap = uses_h
		info.mutates_heap = muts_h
		info.uses_stack_alloc = uses_stack
		ro_refs = refs
	}

	is_void := lit.type.results == nil || len(lit.type.results.list) == 0
	info.is_void = is_void
	info.mut_param_name = mut_param_name
	info.mut_param_idx = mut_param_idx
	info.mut_param_type = mut_param_type
	if has_variadic && (mut_count > 0 || info.uses_heap || info.mutates_heap || info.uses_stack_alloc || len(info.mono_param_indices) > 0 || len(info.erased_alloc_param_indices) > 0) {
		return pos_err(lit.pos, "variadic parameters are only supported on pure non-polymorphic procedures")
	}
	named_ret_names: [dynamic]string
	named_ret_types: [dynamic]Odin_Type
	if is_void {
		if mut_count != 1 && !info.mutates_heap && !ctx.sep_heap {
			return pos_err(lit.pos, "procedure '%s' must have an explicit return type", info.odin_name)
		}
		info.orig_ret_type = Odin_Type{}
		if mut_count == 1 {
			info.ret_type = mut_param_type
			locals[mut_param_name] = Local_Info{type = mut_param_type, is_mut = true}
			if info.mutates_heap {
				elems := make([]Odin_Type, 2)
				elems[0] = mut_param_type
				elems[1] = Odin_Type{kind = .SEP_HEAP}
				info.ret_type = Odin_Type{kind = .TUPLE, elems = elems}
			}
		} else if info.mutates_heap {
			info.ret_type = Odin_Type{kind = .SEP_HEAP}
		} else {
			info.ret_type = Odin_Type{kind = .INVALID}
		}
	} else {
		ret_elems: [dynamic]Odin_Type
		for rfld in lit.type.results.list {
			rt, rerr := resolve_type_expr(ctx, info.pkg, rfld.type)
			if rerr != "" { return rerr }
			if rt.is_dyn || rt.kind == .STRING_BUILDER || (rt.kind == .PTR && rt.elem != nil && (rt.elem.is_dyn || rt.elem.kind == .STRING_BUILDER)) {
				return pos_err(rfld.pos, "dynamic array or strings.Builder return type is unsupported (fail-closed)")
			}
			if ctx.sep_heap && rt.kind == .PTR && rt.elem != nil && rt.elem.kind == .ARRAY && rt.elem.elem != nil && (rt.elem.elem.kind == .U64 || rt.elem.elem.kind == .U8) {
				elem_copy := new(Odin_Type)
				elem_copy^ = rt.elem.elem^
				rt = Odin_Type{kind = .HEAP_ARR_PTR, elem = elem_copy, arr_len = rt.elem.arr_len}
			}
			if len(rfld.names) == 0 {
				append(&ret_elems, rt)
			} else {
				for nm in rfld.names {
					id, id_ok := nm.derived.(^ast.Ident)
					if !id_ok { return pos_err(nm.pos, "unsupported return name") }
					append(&ret_elems, rt)
					if id.name != "_" {
						append(&named_ret_names, id.name)
						append(&named_ret_types, rt)
					}
				}
			}
		}
		orig_ret_type := Odin_Type{}
		if len(ret_elems) == 1 {
			orig_ret_type = ret_elems[0]
		} else {
			orig_ret_type = Odin_Type{kind = .TUPLE, elems = ret_elems[:]}
		}
		info.orig_ret_type = orig_ret_type
		if mut_count == 1 {
			locals[mut_param_name] = Local_Info{type = mut_param_type, is_mut = true}
			elems := make([]Odin_Type, 2)
			elems[0] = orig_ret_type
			elems[1] = mut_param_type
			info.ret_type = Odin_Type{kind = .TUPLE, elems = elems}
		} else {
			info.ret_type = orig_ret_type
		}
		if info.mutates_heap {
			elems := make([]Odin_Type, 2)
			elems[0] = info.ret_type
			elems[1] = Odin_Type{kind = .SEP_HEAP}
			info.ret_type = Odin_Type{kind = .TUPLE, elems = elems}
		}
	}
	info.named_ret_names = named_ret_names[:]
	info.named_ret_types = named_ret_types[:]

	body_blk, blk_ok := lit.body.derived.(^ast.Block_Stmt)
	if !blk_ok {
		return pos_err(lit.body.pos, "procedure body must be a block")
	}
	// Procedure-level `#no_bounds_check` is stored in `lit.tags` (and
	// `lit.type.tags`) by the Odin parser, not in a statement's state_flags.
	if .No_Bounds_Check in lit.state_flags || .No_Bounds_Check in lit.tags || (lit.type != nil && .No_Bounds_Check in lit.type.tags) || .No_Bounds_Check in body_blk.state_flags {
		record_no_bounds_check_site(ctx, info.file_path, lit.pos.line)
	}

	sb := strings.builder_make()
	if info.mut_param_name != "" {
		write_indent(&sb, 2)
		fmt.sbprintf(&sb, "let mut %s : %s := %s\n", lean_ident(info.mut_param_name), lean_type_name(info.mut_param_type), lean_ident(info.mut_param_name))
		info.emitted_mut_locals[lean_ident(info.mut_param_name)] = true
		if info.mut_param_type.kind == .SLICE && stmt_reslices_ident(lit.body, info.mut_param_name) {
			if verr := validate_mut_slice_off_stmt(lit.body, info.mut_param_name); verr != "" {
				return verr
			}
			off_name := fmt.tprintf("%s__off", info.mut_param_name)
			info.mut_slice_off_var = off_name
			write_indent(&sb, 2)
			fmt.sbprintf(&sb, "let mut %s : I64 := (0 : I64)\n", off_name)
			locals[off_name] = Local_Info{type = Odin_Type{kind = .I64}, is_mut = true}
		}
	}
	for i in 0 ..< len(info.named_ret_names) {
		rname := info.named_ret_names[i]
		rtype := info.named_ret_types[i]
		write_indent(&sb, 2)
		fmt.sbprintf(&sb, "let mut %s : %s := %s\n", lean_ident(rname), lean_type_name(rtype), zero_value_lean(rtype))
		info.emitted_mut_locals[lean_ident(rname)] = true
		locals[rname] = Local_Info{type = rtype, is_mut = true}
	}
	if ctx.sep_heap && info.uses_heap {
		if _, hexists := locals["h"]; hexists {
			return pos_err(lit.pos, "parameter or named return named 'h' conflicts with the SepHeap parameter")
		}
		locals["h"] = Local_Info{type = Odin_Type{kind = .SEP_HEAP}, is_mut = info.mutates_heap}
		if info.mutates_heap {
			write_indent(&sb, 2)
			fmt.sbprintf(&sb, "let mut h : SepHeap := h\n")
		}
		if info.uses_stack_alloc && len(ro_refs) > 0 {
			for rkey in ro_refs {
				if _, already := info.ro_ptrs[rkey]; already { continue }
				if _, already_s := info.ro_struct_ptrs[rkey]; already_s { continue }
				if ro_is_struct(ctx, rkey) {
					rs, rserr := resolve_ro_struct(ctx, rkey, lit.pos)
					if rserr != "" { return rserr }
					fparts := make([]string, len(rs.fields))
					for rf, fi in rs.fields {
						slot := info.stack_slots
						info.stack_slots += 1
						val_parts := make([]string, len(rf.vals))
						for v, vi in rf.vals {
							val_parts[vi] = fmt.tprintf("(%d : U64)", v)
						}
						atmp := next_tmp(ctx, "roalloc")
						write_indent(&sb, 2)
						fmt.sbprintf(&sb, "let %s : SepHeap := (← allocConstU64Arr h (stackBase + %d) #[%s])\n", atmp, slot, strings.join(val_parts, ", "))
						write_indent(&sb, 2)
						fmt.sbprintf(&sb, "h := %s\n", atmp)
						fparts[fi] = fmt.tprintf("%s := %c alloc := stackBase + %d, offset := (0 : I64) }", lean_ident(rf.name), '{', slot)
					}
					stmp := next_tmp(ctx, "rostruct")
					write_indent(&sb, 2)
					fmt.sbprintf(&sb, "let %s : %s := %c %s }\n", stmp, rs.struct_type.name, '{', strings.join(fparts, ", "))
					info.ro_struct_ptrs[rkey] = stmp
					continue
				}
				ro, rerr := resolve_ro_array(ctx, rkey, lit.pos)
				if rerr != "" { return rerr }
				if ro.type.elem == nil || ro.type.elem.kind != .U64 {
					return pos_err(lit.pos, "address-of rodata array '%s' only supports [N]u64 arrays", ro.odin_name)
				}
				slot := info.stack_slots
				info.stack_slots += 1
				val_parts := make([]string, len(ro.vals))
				for v, vi in ro.vals {
					val_parts[vi] = fmt.tprintf("(%d : U64)", v)
				}
				atmp := next_tmp(ctx, "roalloc")
				ptmp := next_tmp(ctx, "roptr")
				write_indent(&sb, 2)
				fmt.sbprintf(&sb, "let %s : SepHeap := (← allocConstU64Arr h (stackBase + %d) #[%s])\n", atmp, slot, strings.join(val_parts, ", "))
				write_indent(&sb, 2)
				fmt.sbprintf(&sb, "h := %s\n", atmp)
				write_indent(&sb, 2)
				fmt.sbprintf(&sb, "let %s : Ptr := %c alloc := stackBase + %d, offset := (0 : I64) }\n", ptmp, '{', slot)
				info.ro_ptrs[rkey] = ptmp
			}
		}
	}
	// Local `::` integer constants are registered in `ctx.consts` for the
	// duration of this procedure's translation only; restore afterwards so
	// they cannot leak into other procedures (nested resolves snapshot the
	// consts visible at their entry, including an outer proc's locals).
	saved_consts := make(map[Sym_Key]^Const_Info)
	for k, v in ctx.consts {
		saved_consts[k] = v
	}
	serr := translate_block_stmts(ctx, info, &locals, body_blk.stmts, 2, 0, nil, &sb, true)
	extra_const_keys: [dynamic]Sym_Key
	for k in ctx.consts {
		if _, kept := saved_consts[k]; !kept { append(&extra_const_keys, k) }
	}
	for k in extra_const_keys {
		delete_key(&ctx.consts, k)
	}
	for k, v in saved_consts {
		ctx.consts[k] = v
	}
	if serr != "" {
		return serr
	}
	if info.is_void && (info.mut_param_name != "" || info.mutates_heap || ctx.sep_heap) {
		needs_trailing_ret := true
		if len(body_blk.stmts) > 0 {
			if _, is_ret := body_blk.stmts[len(body_blk.stmts)-1].derived.(^ast.Return_Stmt); is_ret {
				needs_trailing_ret = false
			}
		}
		if needs_trailing_ret {
			if derr := emit_defers(ctx, info, &locals, 2, 0, nil, &sb); derr != "" {
				return derr
			}
			emit_free_stack_slots(ctx, info, 2, &sb)
			write_indent(&sb, 2)
			if info.mut_param_name != "" && info.mutates_heap {
				fmt.sbprintf(&sb, "return (%s, h)\n", lean_ident(info.mut_param_name))
			} else if info.mut_param_name != "" {
				fmt.sbprintf(&sb, "return %s\n", lean_ident(info.mut_param_name))
			} else if info.mutates_heap {
				strings.write_string(&sb, "return h\n")
			} else {
				strings.write_string(&sb, "return ()\n")
			}
		}
	} else if !info.is_void && len(body_blk.stmts) > 0 {
		if _, is_for := body_blk.stmts[len(body_blk.stmts)-1].derived.(^ast.For_Stmt); is_for {
			write_indent(&sb, 2)
			strings.write_string(&sb, "Result.ub \"unreachable end of procedure\"\n")
		}
	}
	info.body_lean = strings.to_string(sb)

	for prop, si in spec_props {
		spec_name := fmt.tprintf("%s_inline_spec_%d", info.lean_name, si)
		append(&info.inline_spec_defs, make_inline_spec_def(info, spec_name, prop))
		append(&ctx.inline_specs, spec_name)
	}

	delete_key(&ctx.visiting_procs, key)
	ctx.visited_procs[key] = true
	append(&ctx.ordered_procs, info)
	return ""
}

@(private)
scan_inline_specs :: proc(ctx: ^Capture_Ctx, info: ^Proc_Info, lit: ^ast.Proc_Lit) -> ([]string, string) {
	src_text := ""
	found := false
	for src in ctx.sources {
		if src.path == info.file_path && src.file != nil {
			src_text = src.file.src
			found = true
			break
		}
	}
	if !found {
		return nil, pos_err(lit.pos, "internal: source text not found for inline specs in '%s'", info.odin_name)
	}
	lines := strings.split(src_text, "\n")
	rev_props: [dynamic]string
	for idx := lit.pos.line - 2; idx >= 0; idx -= 1 {
		trimmed := strings.trim_space(lines[idx])
		if strings.has_prefix(trimmed, "//") {
			if strings.has_prefix(trimmed, "// @leadin:ensures") {
				rest := trimmed[len("// @leadin:ensures"):]
				if len(rest) > 0 && rest[0] != ' ' && rest[0] != '\t' {
					continue
				}
				prop := strings.trim_space(rest)
				if prop == "" {
					return nil, pos_err(lit.pos, "empty @leadin:ensures spec in '%s'", info.odin_name)
				}
				for tok in ([11]string{"sorry", "axiom", "unsafe", "native_decide", "#eval", "elab", "macro", "syntax", "implemented_by", "extern", "LeadinTheory"}) {
					if strings.contains(prop, tok) {
						return nil, pos_err(lit.pos, "forbidden token '%s' in @leadin:ensures spec for '%s'", tok, info.odin_name)
					}
				}
				append(&rev_props, prop)
			}
			continue
		}
		if strings.has_prefix(trimmed, "@(") {
			continue
		}
		break
	}
	props := make([]string, len(rev_props))
	for i in 0 ..< len(rev_props) {
		props[i] = rev_props[len(rev_props) - 1 - i]
	}
	return props, ""
}

@(private)
make_inline_spec_def :: proc(info: ^Proc_Info, spec_name, prop: string) -> string {
	sb := strings.builder_make()
	fmt.sbprintf(&sb, "def %s", spec_name)
	if info.needs_fuel {
		strings.write_string(&sb, " (fuel : Nat)")
	}
	if info.uses_heap {
		strings.write_string(&sb, " (h : SepHeap)")
	}
	for prm in info.params {
		fmt.sbprintf(&sb, " (%s : %s)", lean_ident(prm.name), lean_type_name(prm.type))
	}
	fmt.sbprintf(&sb, " : Prop := %s", prop)
	return strings.to_string(sb)
}

@(private)
is_slice_param :: proc(params: []Proc_Param, name: string) -> bool {
	for prm in params {
		if prm.name == name && prm.type.kind == .SLICE { return true }
	}
	return false
}

@(private)
copy_dst_root_name :: proc(expr: ^ast.Expr) -> (string, bool) {
	e := ast.unparen_expr(expr)
	if sl, ok := e.derived.(^ast.Slice_Expr); ok {
		e = ast.unparen_expr(sl.expr)
	}
	if id, ok := e.derived.(^ast.Ident); ok {
		return id.name, true
	}
	return "", false
}

@(private)
append_mutated_slice :: proc(mutated: ^[dynamic]string, name: string) {
	for m in mutated^ {
		if m == name { return }
	}
	append(mutated, name)
}

@(private)
scan_stmt_mutated :: proc(ctx: ^Capture_Ctx, stmt: ^ast.Stmt, params: []Proc_Param, shadowed: ^map[string]bool, mutated: ^[dynamic]string) {
	if stmt == nil { return }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts { scan_stmt_mutated(ctx, st, params, shadowed, mutated) }
	case ^ast.If_Stmt:
		scan_stmt_mutated(ctx, s.init, params, shadowed, mutated)
		scan_stmt_mutated(ctx, s.body, params, shadowed, mutated)
		scan_stmt_mutated(ctx, s.else_stmt, params, shadowed, mutated)
	case ^ast.When_Stmt:
		if cond, cerr := eval_when_cond(ctx, s.cond); cerr == "" {
			if cond {
				scan_stmt_mutated(ctx, s.body, params, shadowed, mutated)
			} else {
				scan_stmt_mutated(ctx, s.else_stmt, params, shadowed, mutated)
			}
		}
	case ^ast.Switch_Stmt:
		scan_stmt_mutated(ctx, s.init, params, shadowed, mutated)
		scan_stmt_mutated(ctx, s.body, params, shadowed, mutated)
	case ^ast.Case_Clause:
		for st in s.body { scan_stmt_mutated(ctx, st, params, shadowed, mutated) }
	case ^ast.For_Stmt:
		scan_stmt_mutated(ctx, s.init, params, shadowed, mutated)
		scan_stmt_mutated(ctx, s.body, params, shadowed, mutated)
		scan_stmt_mutated(ctx, s.post, params, shadowed, mutated)
	case ^ast.Range_Stmt:
		scan_stmt_mutated(ctx, s.init, params, shadowed, mutated)
		scan_stmt_mutated(ctx, s.body, params, shadowed, mutated)
	case ^ast.Value_Decl:
		for nm, ni in s.names {
			if id, id_ok := nm.derived.(^ast.Ident); id_ok && is_slice_param(params, id.name) {
				// `dst := dst` keeps aliasing the parameter's backing slice in Odin.
				if ni < len(s.values) {
					if vid, vok := ast.unparen_expr(s.values[ni]).derived.(^ast.Ident); vok && vid.name == id.name {
						continue
					}
				}
				shadowed[id.name] = true
			}
		}
	case ^ast.Expr_Stmt:
		e := ast.unparen_expr(s.expr)
		if call, ok := e.derived.(^ast.Call_Expr); ok && len(call.args) >= 1 {
			ce := ast.unparen_expr(call.expr)
			if id, id_ok := ce.derived.(^ast.Ident); id_ok && id.name == "copy" {
				if root_name, rok := copy_dst_root_name(call.args[0]); rok && is_slice_param(params, root_name) && !shadowed[root_name] {
					append_mutated_slice(mutated, root_name)
				}
			} else if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
				if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
					if pid.name == "endian" && (sel.field.name == "unchecked_put_u32le" || sel.field.name == "unchecked_put_u64le") {
						if root_name, rok := copy_dst_root_name(call.args[0]); rok && is_slice_param(params, root_name) && !shadowed[root_name] {
							append_mutated_slice(mutated, root_name)
						}
					}
				}
			}
			// Also detect calls to void mutating procs passing a slice param (e.g. `sum` calling `final(&ctx, dst)`).
			for a in call.args {
				if aid, aok := ast.unparen_expr(a).derived.(^ast.Ident); aok && is_slice_param(params, aid.name) && !shadowed[aid.name] {
					ckey := Sym_Key{}
					has_c := false
					if cid, cok := ce.derived.(^ast.Ident); cok {
						ckey = canonical_key(ctx, Sym_Key{pkg = "", name = cid.name})
						_, has_c = ctx.procs[ckey]
					} else if csel, csok := ce.derived.(^ast.Selector_Expr); csok {
						if cpid, cpok := ast.unparen_expr(csel.expr).derived.(^ast.Ident); cpok {
							tpkg := (cpid.name == ctx.primary_pkg_name) ? "" : cpid.name
							ckey = canonical_key(ctx, Sym_Key{pkg = tpkg, name = csel.field.name})
							_, has_c = ctx.procs[ckey]
						}
					}
					if has_c {
						if resolve_proc(ctx, ckey) == "" {
							target := ctx.procs[ckey]
							if target.mut_param_name != "" && target.mut_param_type.kind == .SLICE {
								mi := runtime_to_orig_idx(target, target.mut_param_idx)
								if mi >= 0 && mi < len(call.args) && call.args[mi] == a {
									append_mutated_slice(mutated, aid.name)
								}
							}
						}
					}
				}
			}
		}
	case ^ast.Assign_Stmt:
		for lhs in s.lhs {
			if root_name, frames, ok := unwrap_place(lhs); ok && len(frames) > 0 && is_slice_param(params, root_name) && !shadowed[root_name] {
				append_mutated_slice(mutated, root_name)
			}
		}
	}
}

@(private)
scan_mutated_slice_params :: proc(ctx: ^Capture_Ctx, body: ^ast.Stmt, params: []Proc_Param) -> []string {
	mutated: [dynamic]string
	shadowed := make(map[string]bool)
	scan_stmt_mutated(ctx, body, params, &shadowed, &mutated)
	return mutated[:]
}

@(private)
heap_ptr_cast_elem :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, expr: ^ast.Expr) -> (Odin_Type, ^ast.Expr, bool) {
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Type_Cast:
		pt, is_ptr := ast.unparen_expr(n.type).derived.(^ast.Pointer_Type)
		if !is_ptr { return Odin_Type{}, nil, false }
		elem_t, err := resolve_type_expr(ctx, pinfo.pkg, pt.elem)
		if err != "" { return Odin_Type{}, nil, false }
		return elem_t, n.expr, true
	case ^ast.Call_Expr:
		// Odin parses `(^T)(x)` as a call whose callee is the pointer type.
		if len(n.args) != 1 { return Odin_Type{}, nil, false }
		pt, is_ptr := ast.unparen_expr(n.expr).derived.(^ast.Pointer_Type)
		if !is_ptr { return Odin_Type{}, nil, false }
		elem_t, err := resolve_type_expr(ctx, pinfo.pkg, pt.elem)
		if err != "" { return Odin_Type{}, nil, false }
		return elem_t, n.args[0], true
	}
	return Odin_Type{}, nil, false
}

@(private)
record_no_bounds_check_site :: proc(ctx: ^Capture_Ctx, file_path: string, line: int) {
	site := fmt.tprintf("%s:%d", file_path, line)
	for s in ctx.no_bounds_check_sites {
		if s == site { return }
	}
	append(&ctx.no_bounds_check_sites, site)
}

@(private)
unwrap_uintptr_call_arg :: proc(e: ^ast.Expr) -> (^ast.Expr, bool) {
	c, is_call := ast.unparen_expr(e).derived.(^ast.Call_Expr)
	if !is_call || len(c.args) != 1 { return nil, false }
	id, is_id := ast.unparen_expr(c.expr).derived.(^ast.Ident)
	if !is_id || id.name != "uintptr" { return nil, false }
	return c.args[0], true
}

@(private)
raw_data_slice_arg :: proc(e: ^ast.Expr) -> (^ast.Expr, bool) {
	c, is_call := ast.unparen_expr(e).derived.(^ast.Call_Expr)
	if !is_call || len(c.args) != 1 { return nil, false }
	id, is_id := ast.unparen_expr(c.expr).derived.(^ast.Ident)
	if !is_id || id.name != "raw_data" { return nil, false }
	return c.args[0], true
}

@(private)
is_slice_u8_or_string :: proc(t: Odin_Type) -> bool {
	if t.kind == .STRING { return true }
	return t.kind == .SLICE && t.elem != nil && t.elem^.kind == .U8
}

// Structural match for a read-only unaligned u64 load from a byte slice:
// `(^u64)(rawptr(uintptr(raw_data(slice)) + uintptr(off)))`.
@(private)
slice_unaligned_load_parts :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, arg: ^ast.Expr) -> (^ast.Expr, ^ast.Expr, bool) {
	elem_t, ptr_inner, cok := heap_ptr_cast_elem(ctx, pinfo, arg)
	if !cok || elem_t.kind != .U64 { return nil, nil, false }
	rp_call, is_call := ast.unparen_expr(ptr_inner).derived.(^ast.Call_Expr)
	if !is_call || len(rp_call.args) != 1 { return nil, nil, false }
	rp_id, is_id := ast.unparen_expr(rp_call.expr).derived.(^ast.Ident)
	if !is_id || rp_id.name != "rawptr" { return nil, nil, false }
	bin, is_bin := ast.unparen_expr(rp_call.args[0]).derived.(^ast.Binary_Expr)
	if !is_bin || bin.op.kind != .Add { return nil, nil, false }
	left_inner, lok := unwrap_uintptr_call_arg(bin.left)
	right_inner, rok := unwrap_uintptr_call_arg(bin.right)
	if !lok || !rok { return nil, nil, false }
	if slice_expr, sok := raw_data_slice_arg(left_inner); sok {
		if _, off_is_raw_data := raw_data_slice_arg(right_inner); off_is_raw_data { return nil, nil, false }
		return slice_expr, right_inner, true
	}
	if slice_expr, sok := raw_data_slice_arg(right_inner); sok {
		if _, off_is_raw_data := raw_data_slice_arg(left_inner); off_is_raw_data { return nil, nil, false }
		return slice_expr, left_inner, true
	}
	return nil, nil, false
}

@(private)
heap_read_fn :: proc(elem_kind: Type_Kind) -> (string, bool) {
	#partial switch elem_kind {
	case .BOOL: return "readBoolByte", true
	case .U8:   return "readByte", true
	case .U32:  return "readU32LE", true
	case .I64:  return "readI64LE", true
	case .U64:  return "readU64LE", true
	}
	return "", false
}

@(private)
heap_write_fn :: proc(elem_kind: Type_Kind) -> (string, bool) {
	#partial switch elem_kind {
	case .BOOL: return "writeBoolByte", true
	case .U8:   return "writeByte", true
	case .U32:  return "writeU32LE", true
	case .I64:  return "writeI64LE", true
	case .U64:  return "writeU64LE", true
	}
	return "", false
}

@(private)
emit_free_stack_slots :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, indent: int, sb: ^strings.Builder) {
	if !pinfo.uses_stack_alloc || pinfo.stack_slots <= 0 { return }
	slot := pinfo.stack_slots - 1
	for slot >= 0 {
		guard := pinfo.slot_guards[slot]
		if guard != "" {
			write_indent(sb, indent)
			fmt.sbprintf(sb, "if %s then do\n", guard)
			for slot >= 0 && pinfo.slot_guards[slot] == guard {
				ftmp := next_tmp(ctx, "free")
				write_indent(sb, indent + 2)
				fmt.sbprintf(sb, "let %s : SepHeap := (← freeBlock h (stackBase + %d))\n", ftmp, slot)
				write_indent(sb, indent + 2)
				fmt.sbprintf(sb, "h := %s\n", ftmp)
				slot -= 1
			}
		} else {
			ftmp := next_tmp(ctx, "free")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : SepHeap := (← freeBlock h (stackBase + %d))\n", ftmp, slot)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "h := %s\n", ftmp)
			slot -= 1
		}
	}
}

@(private)
emit_defers :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	indent: int,
	loop_depth: int,
	loop_mut_vars: []string,
	sb: ^strings.Builder,
) -> string {
	for i := len(pinfo.defers) - 1; i >= 0; i -= 1 {
		if err := translate_stmt(ctx, pinfo, locals, pinfo.defers[i], indent, loop_depth, loop_mut_vars, sb); err != "" {
			return err
		}
	}
	return ""
}

@(private)
stmt_has_stack_alloc :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, stmt: ^ast.Stmt) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts { if stmt_has_stack_alloc(ctx, pinfo, st) { return true } }
	case ^ast.Value_Decl:
		if s.is_mutable && s.type != nil {
			if dt, derr := resolve_type_expr(ctx, pinfo.pkg, s.type); derr == "" {
				if is_stack_arr_decl(dt, s.values) { return true }
				if _, is_hs := is_heap_struct_type(ctx, dt); is_hs { return true }
			}
		}
	}
	return false
}

@(private)
is_heap_arr_type :: proc(t: Odin_Type) -> bool {
	return t.kind == .ARRAY && t.elem != nil && (t.elem.kind == .U64 || t.elem.kind == .U32 || t.elem.kind == .U8)
}

@(private)
// Keep zero-initialized `[8]u8` locals as value vectors for the `load64(&seed[0])`
// idiom in `load64_stack_array_name`.
is_stack_arr_decl :: proc(t: Odin_Type, values: []^ast.Expr) -> bool {
	if !is_heap_arr_type(t) { return false }
	if t.elem.kind == .U8 && t.arr_len == 8 && len(values) == 0 { return false }
	return true
}

@(private)
scan_heap_expr :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, expr: ^ast.Expr, uses: ^bool, muts: ^bool, uses_stack: ^bool, ro_refs: ^[dynamic]Sym_Key) -> string {
	if expr == nil { return "" }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Call_Expr:
		for a in n.args {
			if err := scan_heap_expr(ctx, pinfo, a, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
		ce := ast.unparen_expr(n.expr)
		key := Sym_Key{}
		found := false
		is_intrinsics := false
		intr_field := ""
		if id, id_ok := ce.derived.(^ast.Ident); id_ok {
			if id.name == "zero_explicit" || id.name == "fe_clear" || id.name == "fe_clear_vec" || id.name == "copy_slice" {
				uses^ = true; muts^ = true
				return ""
			}
			if id.name == "copy" && len(n.args) >= 1 {
				// copy(ctx._buffer[...], msg) or copy(arr[:], src) mutates SepHeap
				dst_u := ast.unparen_expr(n.args[0])
				if sl, is_sl := dst_u.derived.(^ast.Slice_Expr); is_sl {
					if _, is_sel := ast.unparen_expr(sl.expr).derived.(^ast.Selector_Expr); is_sel {
						uses^ = true; muts^ = true
						return ""
					}
					if sid, is_sid := ast.unparen_expr(sl.expr).derived.(^ast.Ident); is_sid {
						if _, is_hap := find_heap_arr_param(pinfo, sid.name); is_hap {
							uses^ = true; muts^ = true
							return ""
						}
					}
				}
			}
			key = canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
			_, found = ctx.procs[key]
		} else if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
			if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
				if pid.name == "intrinsics" {
					is_intrinsics = true
					intr_field = sel.field.name
				} else if pid.name == "endian" && (sel.field.name == "unchecked_put_u64le" || sel.field.name == "unchecked_put_u32le") && len(n.args) >= 1 {
					dst_u := ast.unparen_expr(n.args[0])
					if sl, is_sl := dst_u.derived.(^ast.Slice_Expr); is_sl {
						if sid, is_sid := ast.unparen_expr(sl.expr).derived.(^ast.Ident); is_sid {
							if !is_slice_param(pinfo.params, sid.name) {
								uses^ = true; muts^ = true
							}
						} else if _, is_sel2 := ast.unparen_expr(sl.expr).derived.(^ast.Selector_Expr); is_sel2 {
							uses^ = true; muts^ = true
						}
					}
					return ""
				} else if (pid.name == "crypto" && sel.field.name == "zero_explicit") || sel.field.name == "fe_clear" || sel.field.name == "fe_clear_vec" {
					uses^ = true; muts^ = true
					return ""
				} else if pid.name == "crypto" && sel.field.name == "compare_constant_time" {
					uses^ = true
					return ""
				} else if pid.name == "strings" && (is_builtin_strings_proc(ctx, sel.field.name) || sel.field.name == "builder_destroy") {
					return ""
				} else if pid.name == "slice" && (sel.field.name == "contains" || sel.field.name == "binary_search" || sel.field.name == "linear_search") {
					return ""
				} else if pid.name == "fmt" && (sel.field.name == "tprintf" || sel.field.name == "aprintf") {
					return ""
				} else {
					tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
					key = canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
					_, found = ctx.procs[key]
				}
			}
		}
		if is_intrinsics {
			if intr_field == "unaligned_load" {
				// A `raw_data(slice)` load is a read-only slice load, not a SepHeap load.
				if len(n.args) == 1 {
					if _, _, pok := slice_unaligned_load_parts(ctx, pinfo, n.args[0]); !pok {
						uses^ = true
					}
				} else {
					uses^ = true
				}
			}
			if intr_field == "unaligned_store" { uses^ = true; muts^ = true }
			return ""
		}
		if found {
			if rerr := resolve_proc(ctx, key); rerr != "" { return rerr }
			target := ctx.procs[key]
			if target.uses_heap { uses^ = true }
			if target.mutates_heap { uses^ = true; muts^ = true }
			if target.uses_stack_alloc { uses^ = true; muts^ = true; uses_stack^ = true }
		}
	case ^ast.Deref_Expr:
		if _, _, is_heap := heap_ptr_cast_elem(ctx, pinfo, n.expr); is_heap { uses^ = true }
		if err := scan_heap_expr(ctx, pinfo, n.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Type_Cast:
		if err := scan_heap_expr(ctx, pinfo, n.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Binary_Expr:
		if err := scan_heap_expr(ctx, pinfo, n.left, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, n.right, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Unary_Expr:
		if n.op.kind == .And {
			inner := ast.unparen_expr(n.expr)
			if id, id_ok := inner.derived.(^ast.Ident); id_ok {
				rkey := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
				if _, is_ro := ctx.ro_arrays[rkey]; is_ro {
					uses^ = true; muts^ = true; uses_stack^ = true
					append(ro_refs, rkey)
				}
			} else if sel, sel_ok := inner.derived.(^ast.Selector_Expr); sel_ok {
				if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
					tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
					rkey := canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
					if _, is_ro := ctx.ro_arrays[rkey]; is_ro {
						uses^ = true; muts^ = true; uses_stack^ = true
						append(ro_refs, rkey)
					}
				}
			}
		}
		if err := scan_heap_expr(ctx, pinfo, n.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Selector_Expr:
		if err := scan_heap_expr(ctx, pinfo, n.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Index_Expr:
		if err := scan_heap_expr(ctx, pinfo, n.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, n.index, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Slice_Expr:
		if err := scan_heap_expr(ctx, pinfo, n.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, n.low, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, n.high, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Comp_Lit:
		for el in n.elems {
			if err := scan_heap_expr(ctx, pinfo, el, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
	case ^ast.Field_Value:
		if err := scan_heap_expr(ctx, pinfo, n.value, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Ternary_If_Expr:
		if err := scan_heap_expr(ctx, pinfo, n.cond, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, n.x, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, n.y, uses, muts, uses_stack, ro_refs); err != "" { return err }
	}
	return ""
}

@(private)
find_heap_arr_param :: proc(pinfo: ^Proc_Info, name: string) -> (Odin_Type, bool) {
	for prm in pinfo.params {
		if prm.name == name && prm.type.kind == .HEAP_ARR_PTR {
			return prm.type, true
		}
	}
	return Odin_Type{}, false
}

@(private)
scan_heap_stmt :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, stmt: ^ast.Stmt, uses: ^bool, muts: ^bool, uses_stack: ^bool, ro_refs: ^[dynamic]Sym_Key) -> string {
	if stmt == nil { return "" }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts {
			if err := scan_heap_stmt(ctx, pinfo, st, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
	case ^ast.If_Stmt:
		if err := scan_heap_stmt(ctx, pinfo, s.init, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, s.cond, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_stmt(ctx, pinfo, s.body, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_stmt(ctx, pinfo, s.else_stmt, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.When_Stmt:
		cond, cerr := eval_when_cond(ctx, s.cond)
		if cerr != "" { return cerr }
		if cond {
			return scan_heap_stmt(ctx, pinfo, s.body, uses, muts, uses_stack, ro_refs)
		}
		return scan_heap_stmt(ctx, pinfo, s.else_stmt, uses, muts, uses_stack, ro_refs)
	case ^ast.Switch_Stmt:
		if err := scan_heap_stmt(ctx, pinfo, s.init, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, s.cond, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_stmt(ctx, pinfo, s.body, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Case_Clause:
		for e in s.list {
			if err := scan_heap_expr(ctx, pinfo, e, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
		for st in s.body {
			if err := scan_heap_stmt(ctx, pinfo, st, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
	case ^ast.For_Stmt:
		if err := scan_heap_stmt(ctx, pinfo, s.init, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, s.cond, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_stmt(ctx, pinfo, s.post, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_stmt(ctx, pinfo, s.body, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Range_Stmt:
		if err := scan_heap_stmt(ctx, pinfo, s.init, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_expr(ctx, pinfo, s.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
		if err := scan_heap_stmt(ctx, pinfo, s.body, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Value_Decl:
		if s.is_mutable && s.type != nil {
			if dt, derr := resolve_type_expr(ctx, pinfo.pkg, s.type); derr == "" {
				_, is_hs := is_heap_struct_type(ctx, dt)
				if is_stack_arr_decl(dt, s.values) || is_hs {
					all_undef := len(s.values) == 0
					if !all_undef {
						all_undef = true
						for v in s.values {
							if _, is_u := ast.unparen_expr(v).derived.(^ast.Undef); !is_u {
								all_undef = false
								break
							}
						}
					}
					if all_undef {
						uses^ = true; muts^ = true; uses_stack^ = true
					}
				}
			}
		}
		for v in s.values {
			if err := scan_heap_expr(ctx, pinfo, v, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
	case ^ast.Assign_Stmt:
		for lhs in s.lhs {
			lhs_un := ast.unparen_expr(lhs)
			if d, is_deref := lhs_un.derived.(^ast.Deref_Expr); is_deref {
				if _, _, is_heap := heap_ptr_cast_elem(ctx, pinfo, d.expr); is_heap {
					uses^ = true; muts^ = true
				} else if did, is_did := ast.unparen_expr(d.expr).derived.(^ast.Ident); is_did {
					for prm in pinfo.params {
						if prm.name == did.name && prm.type.kind == .HEAP_SCALAR_PTR {
							uses^ = true; muts^ = true
							break
						}
					}
				}
			} else if idx, is_idx := lhs_un.derived.(^ast.Index_Expr); is_idx {
				base_u := ast.unparen_expr(idx.expr)
				if id, is_id := base_u.derived.(^ast.Ident); is_id {
					if _, is_hap := find_heap_arr_param(pinfo, id.name); is_hap {
						uses^ = true; muts^ = true
					}
					for prm in pinfo.params {
						if prm.name == id.name && prm.type.kind == .HEAP_I64_SLICE {
							uses^ = true; muts^ = true
							break
						}
					}
					// Local alias like `x := &ctx._s; x[12] = ...`
					for prm in pinfo.params {
						if prm.type.kind == .HEAP_STRUCT_PTR { uses^ = true; muts^ = true; break }
					}
				} else if sel, is_sel := base_u.derived.(^ast.Selector_Expr); is_sel {
					if sid, is_sid := ast.unparen_expr(sel.expr).derived.(^ast.Ident); is_sid {
						for prm in pinfo.params {
							if prm.name == sid.name && prm.type.kind == .HEAP_STRUCT_PTR {
								uses^ = true; muts^ = true
								break
							}
						}
					}
				}
			} else if sel, is_sel := lhs_un.derived.(^ast.Selector_Expr); is_sel {
				if sid, is_sid := ast.unparen_expr(sel.expr).derived.(^ast.Ident); is_sid {
					for prm in pinfo.params {
						if prm.name == sid.name && prm.type.kind == .HEAP_STRUCT_PTR {
							uses^ = true; muts^ = true
							break
						}
					}
				}
			}
			if err := scan_heap_expr(ctx, pinfo, lhs, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
		for rhs in s.rhs {
			if err := scan_heap_expr(ctx, pinfo, rhs, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
	case ^ast.Expr_Stmt:
		if err := scan_heap_expr(ctx, pinfo, s.expr, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Defer_Stmt:
		if err := scan_heap_stmt(ctx, pinfo, s.stmt, uses, muts, uses_stack, ro_refs); err != "" { return err }
	case ^ast.Return_Stmt:
		for r in s.results {
			if err := scan_heap_expr(ctx, pinfo, r, uses, muts, uses_stack, ro_refs); err != "" { return err }
		}
	}
	return ""
}

@(private)
scan_heap_usage :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, body: ^ast.Stmt) -> (bool, bool, bool, [dynamic]Sym_Key, string) {
	uses := false
	muts := false
	uses_stack := false
	ro_refs: [dynamic]Sym_Key
	for prm in pinfo.params {
		if prm.type.kind == .HEAP_ARR_PTR || prm.type.kind == .HEAP_STRUCT_PTR || prm.type.kind == .HEAP_BYTE_SLICE || prm.type.kind == .HEAP_SCALAR_PTR || prm.type.kind == .HEAP_I64_SLICE {
			uses = true
			break
		}
	}
	err := scan_heap_stmt(ctx, pinfo, body, &uses, &muts, &uses_stack, &ro_refs)
	return uses, muts, uses_stack, ro_refs, err
}

@(private)
next_tmp :: proc(ctx: ^Capture_Ctx, prefix: string) -> string {
	ctx.tmp_counter += 1
	return fmt.tprintf("__%s_%d", prefix, ctx.tmp_counter)
}

@(private)
write_indent :: proc(sb: ^strings.Builder, indent: int) {
	for _ in 0 ..< indent {
		strings.write_byte(sb, ' ')
	}
}

@(private)
clone_locals :: proc(locals: ^map[string]Local_Info) -> map[string]Local_Info {
	out := make(map[string]Local_Info)
	for k, v in locals^ {
		out[k] = v
	}
	return out
}

@(private)
sorted_mut_vars :: proc(locals: ^map[string]Local_Info) -> []string {
	vars: [dynamic]string
	for k, v in locals^ {
		if v.is_mut {
			append(&vars, k)
		}
	}
	slice.sort(vars[:])
	return vars[:]
}

@(private)
tuple_of_vars :: proc(locals: ^map[string]Local_Info, vars: []string) -> string {
	if len(vars) == 0 { return "()" }
	mapped := make([]string, len(vars))
	for v, i in vars {
		mapped[i] = local_lean_name(locals, v)
	}
	if len(vars) == 1 { return mapped[0] }
	return fmt.tprintf("(%s)", strings.join(mapped, ", "))
}

@(private)
tuple_of_var_types :: proc(locals: ^map[string]Local_Info, vars: []string) -> string {
	if len(vars) == 0 { return "Unit" }
	if len(vars) == 1 { return lean_type_name(locals[vars[0]].type) }
	parts := make([]string, len(vars))
	for v, i in vars {
		parts[i] = lean_type_name(locals[v].type)
	}
	return fmt.tprintf("(%s)", strings.join(parts, " × "))
}

Unpack_Mode :: enum {
	AS_ASSIGN,
	AS_LET,
	AS_LET_MUT,
}

@(private)
emit_unpack_state :: proc(sb: ^strings.Builder, indent: int, st_name: string, locals: ^map[string]Local_Info, vars: []string, mode: Unpack_Mode) {
	if len(vars) == 0 {
		return
	}
	if len(vars) == 1 {
		v := vars[0]
		vl := local_lean_name(locals, v)
		write_indent(sb, indent)
		switch mode {
		case .AS_LET_MUT:
			fmt.sbprintf(sb, "let mut %s : %s := %s\n", vl, lean_type_name(locals[v].type), st_name)
		case .AS_LET:
			fmt.sbprintf(sb, "let %s : %s := %s\n", vl, lean_type_name(locals[v].type), st_name)
		case .AS_ASSIGN:
			fmt.sbprintf(sb, "%s := %s\n", vl, st_name)
		}
		return
	}
	tmp_names := make([]string, len(vars))
	for v, i in vars {
		tmp_names[i] = fmt.tprintf("%s_%s", st_name, local_lean_name(locals, v))
	}
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let (%s) := %s\n", strings.join(tmp_names, ", "), st_name)
	for v, i in vars {
		vl := local_lean_name(locals, v)
		write_indent(sb, indent)
		switch mode {
		case .AS_LET_MUT:
			fmt.sbprintf(sb, "let mut %s : %s := %s\n", vl, lean_type_name(locals[v].type), tmp_names[i])
		case .AS_LET:
			fmt.sbprintf(sb, "let %s : %s := %s\n", vl, lean_type_name(locals[v].type), tmp_names[i])
		case .AS_ASSIGN:
			fmt.sbprintf(sb, "%s := %s\n", vl, tmp_names[i])
		}
	}
}

@(private)
translate_block_stmts :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	stmts: []^ast.Stmt,
	indent: int,
	loop_depth: int,
	loop_mut_vars: []string,
	sb: ^strings.Builder,
	is_proc_body: bool = false,
) -> string {
	for s, si in stmts {
		if is_proc_body && loop_depth == 0 {
			if base_var, field_name, dok := is_pure_dyn_delete_stmt(ctx, pinfo, locals, s); dok {
				is_named_ret := false
				for rn in pinfo.named_ret_names {
					if rn == base_var { is_named_ret = true; break }
				}
				if !is_named_ret &&
				   !stmts_ref_dyn_target(stmts[si + 1:], base_var, field_name) &&
				   !stmts_ref_dyn_target(pinfo.defers[:], base_var, field_name) {
					continue
				}
				return pos_err(s.pos, "delete of dynamic array followed by subsequent use is unsupported (fail-closed)")
			}
		}
		if err := translate_stmt(ctx, pinfo, locals, s, indent, loop_depth, loop_mut_vars, sb); err != "" {
			return err
		}
	}
	return ""
}

@(private)
block_has_defer :: proc(stmts: []^ast.Stmt) -> bool {
	for s in stmts {
		if s == nil { continue }
		#partial switch st in s.derived {
		case ^ast.Defer_Stmt:
			return true
		case ^ast.Block_Stmt:
			if block_has_defer(st.stmts) { return true }
		case ^ast.When_Stmt:
			if st.body != nil {
				if blk, ok := st.body.derived.(^ast.Block_Stmt); ok && block_has_defer(blk.stmts) { return true }
				if _, ok := st.body.derived.(^ast.Defer_Stmt); ok { return true }
			}
			if st.else_stmt != nil {
				if blk, ok := st.else_stmt.derived.(^ast.Block_Stmt); ok && block_has_defer(blk.stmts) { return true }
				if _, ok := st.else_stmt.derived.(^ast.Defer_Stmt); ok { return true }
			}
		}
	}
	return false
}

@(private)
translate_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	stmt: ^ast.Stmt,
	indent: int,
	loop_depth: int,
	loop_mut_vars: []string,
	sb: ^strings.Builder,
) -> string {
	if stmt == nil {
		return ""
	}
	if .No_Bounds_Check in stmt.state_flags {
		record_no_bounds_check_site(ctx, pinfo.file_path, stmt.pos.line)
	}
	#partial switch s in stmt.derived {
	case ^ast.Empty_Stmt:
		return ""

	case ^ast.Block_Stmt:
		if indent == 2 && block_has_defer(s.stmts) {
			return pos_err(stmt.pos, "defer is only supported at top-level procedure scope")
		}
		return translate_block_stmts(ctx, pinfo, locals, s.stmts, indent, loop_depth, loop_mut_vars, sb)

	case ^ast.Return_Stmt:
		ret_val := ""
		if pinfo.local_inline_ret_expr != "" {
			if len(s.results) != 0 {
				return pos_err(stmt.pos, "local void procedure cannot return values")
			}
			write_indent(sb, indent)
			if loop_depth > 0 {
				fmt.sbprintf(sb, "return LoopStep.ret (%s)\n", pinfo.local_inline_ret_expr)
			} else {
				fmt.sbprintf(sb, "return %s\n", pinfo.local_inline_ret_expr)
			}
			return ""
		}
		if len(s.results) == 0 {
			if pinfo.is_void && pinfo.mut_param_name != "" && pinfo.mutates_heap {
				ret_val = fmt.tprintf("(%s, h)", lean_ident(pinfo.mut_param_name))
			} else if pinfo.is_void && pinfo.mut_param_name != "" {
				ret_val = lean_ident(pinfo.mut_param_name)
			} else if pinfo.is_void && pinfo.mutates_heap {
				ret_val = "h"
			} else if len(pinfo.named_ret_names) > 0 {
				ret_val = tuple_of_vars(locals, pinfo.named_ret_names)
				if !pinfo.is_void && pinfo.mut_param_name != "" {
					ret_val = fmt.tprintf("(%s, %s)", ret_val, lean_ident(pinfo.mut_param_name))
				}
				if pinfo.mutates_heap {
					ret_val = fmt.tprintf("(%s, h)", ret_val)
				}
			} else {
				return pos_err(stmt.pos, "bare return requires named return values")
			}
		} else if len(s.results) == 1 {
			expr_lean, _, err := hoist_mut_expr(ctx, pinfo, locals, s.results[0], pinfo.orig_ret_type, indent, sb)
			if err != "" { return err }
			if pinfo.uses_stack_alloc && pinfo.stack_slots > 0 {
				rtmp := next_tmp(ctx, "ret")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := %s\n", rtmp, lean_type_name(pinfo.orig_ret_type), expr_lean)
				expr_lean = rtmp
			}
			ret_val = expr_lean
			if !pinfo.is_void && pinfo.mut_param_name != "" {
				ret_val = fmt.tprintf("(%s, %s)", ret_val, lean_ident(pinfo.mut_param_name))
			}
			if pinfo.mutates_heap && !(pinfo.is_void && pinfo.mut_param_name == "") {
				ret_val = fmt.tprintf("(%s, h)", ret_val)
			}
		} else {
			if pinfo.orig_ret_type.kind != .TUPLE || len(pinfo.orig_ret_type.elems) != len(s.results) {
				return pos_err(stmt.pos, "return value count mismatch")
			}
			parts := make([]string, len(s.results))
			for r, i in s.results {
				el, _, err := hoist_mut_expr(ctx, pinfo, locals, r, pinfo.orig_ret_type.elems[i], indent, sb)
				if err != "" { return err }
				parts[i] = el
			}
			ret_val = fmt.tprintf("(%s)", strings.join(parts, ", "))
			if !pinfo.is_void && pinfo.mut_param_name != "" {
				ret_val = fmt.tprintf("(%s, %s)", ret_val, lean_ident(pinfo.mut_param_name))
			}
			if pinfo.mutates_heap && !(pinfo.is_void && pinfo.mut_param_name == "") {
				ret_val = fmt.tprintf("(%s, h)", ret_val)
			}
		}
		if derr := emit_defers(ctx, pinfo, locals, indent, loop_depth, loop_mut_vars, sb); derr != "" {
			return derr
		}
		emit_free_stack_slots(ctx, pinfo, indent, sb)
		write_indent(sb, indent)
		if loop_depth > 0 {
			if len(s.results) == 1 && pinfo.orig_ret_type.kind == .BOOL && pinfo.mut_param_name == "" && !pinfo.mutates_heap {
				if rbin, rbin_ok := ast.unparen_expr(s.results[0]).derived.(^ast.Binary_Expr); rbin_ok &&
					(rbin.op.kind == .Lt || rbin.op.kind == .Lt_Eq || rbin.op.kind == .Gt || rbin.op.kind == .Gt_Eq) {
					ret_val = fmt.tprintf("decide (%s)", ret_val)
				}
			}
			fmt.sbprintf(sb, "return LoopStep.ret (%s)\n", ret_val)
		} else {
			fmt.sbprintf(sb, "return %s\n", ret_val)
		}
		return ""

	case ^ast.Defer_Stmt:
		if pinfo.local_inline_ret_expr != "" {
			return pos_err(stmt.pos, "defer inside local procedure is unsupported")
		}
		if indent > 2 || loop_depth > 0 {
			return pos_err(stmt.pos, "defer is only supported at top-level procedure scope")
		}
		// Stage 23: `defer delete(x)` on a local pure-value `OdinString` is a memory-free no-op.
		if es, es_ok := s.stmt.derived.(^ast.Expr_Stmt); es_ok {
			if call, c_ok := ast.unparen_expr(es.expr).derived.(^ast.Call_Expr); c_ok {
				if cid, cid_ok := ast.unparen_expr(call.expr).derived.(^ast.Ident); cid_ok && cid.name == "delete" && len(call.args) == 1 {
					if aid, aid_ok := ast.unparen_expr(call.args[0]).derived.(^ast.Ident); aid_ok {
						if li, li_ok := locals[aid.name]; li_ok && li.type.kind == .STRING {
							return ""
						}
					}
				}
			}
		}
		if is_builder_destroy_stmt(locals, s.stmt) {
			return ""
		}
		if _, _, dok := is_pure_dyn_delete_stmt(ctx, pinfo, locals, s.stmt); dok {
			return ""
		}
		append(&pinfo.defers, s.stmt)
		return ""

	case ^ast.Branch_Stmt:
		if loop_depth == 0 {
			return pos_err(stmt.pos, "break/continue outside loop")
		}
		if s.label != nil {
			if s.tok.kind != .Break {
				return pos_err(stmt.pos, "labeled continue/fallthrough is unsupported")
			}
			lbl_id, lbl_ok := s.label.derived.(^ast.Ident)
			if !lbl_ok {
				return pos_err(s.label.pos, "unsupported break label")
			}
			target_idx := -1
			for i := len(pinfo.loop_labels) - 1; i >= 0; i -= 1 {
				if pinfo.loop_labels[i].label == lbl_id.name {
					target_idx = i
					break
				}
			}
			if target_idx < 0 {
				return pos_err(s.label.pos, "unknown or out-of-scope break label '%s'", lbl_id.name)
			}
			entry := pinfo.loop_labels[target_idx]
			if entry.depth < loop_depth {
				if entry.brk_var == "" {
					return pos_err(stmt.pos, "internal: missing break flag for label '%s'", lbl_id.name)
				}
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := true\n", entry.brk_var)
			}
			write_indent(sb, indent)
			fmt.sbprintf(sb, "return LoopStep.brk %s\n", tuple_of_vars(locals, loop_mut_vars))
			return ""
		}
		if s.tok.kind == .Continue {
			if pinfo.cur_loop_post != nil {
				post_stmt := pinfo.cur_loop_post
				pinfo.cur_loop_post = nil
				perr := translate_stmt(ctx, pinfo, locals, post_stmt, indent, loop_depth, loop_mut_vars, sb)
				pinfo.cur_loop_post = post_stmt
				if perr != "" { return perr }
			}
			write_indent(sb, indent)
			fmt.sbprintf(sb, "return LoopStep.cont %s\n", tuple_of_vars(locals, loop_mut_vars))
			return ""
		}
		if s.tok.kind == .Break {
			write_indent(sb, indent)
			fmt.sbprintf(sb, "return LoopStep.brk %s\n", tuple_of_vars(locals, loop_mut_vars))
			return ""
		}
		return pos_err(stmt.pos, "unsupported branch statement '%s'", s.tok.text)

	case ^ast.If_Stmt:
		if_locals := clone_locals(locals)
		if s.init != nil {
			if ierr := translate_stmt(ctx, pinfo, &if_locals, s.init, indent, loop_depth, loop_mut_vars, sb); ierr != "" {
				return ierr
			}
		}
		cond_lean, _, cerr := hoist_mut_expr(ctx, pinfo, &if_locals, s.cond, Odin_Type{kind = .BOOL}, indent, sb)
		if cerr != "" { return cerr }
		has_sa := ctx.sep_heap && stmt_has_stack_alloc(ctx, pinfo, s.body)
		saved_guard := pinfo.cur_guard
		if has_sa {
			gvar := next_tmp(ctx, "cond")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : OdinBool := %s\n", gvar, cond_lean)
			cond_lean = gvar
			pinfo.cur_guard = gvar
		}
		write_indent(sb, indent)
		fmt.sbprintf(sb, "if %s then do\n", cond_lean)
		then_locals := clone_locals(&if_locals)
		if berr := translate_stmt(ctx, pinfo, &then_locals, s.body, indent + 2, loop_depth, loop_mut_vars, sb); berr != "" {
			pinfo.cur_guard = saved_guard
			return berr
		}
		pinfo.cur_guard = saved_guard
		if s.else_stmt != nil {
			write_indent(sb, indent)
			strings.write_string(sb, "else do\n")
			else_locals := clone_locals(&if_locals)
			if eerr := translate_stmt(ctx, pinfo, &else_locals, s.else_stmt, indent + 2, loop_depth, loop_mut_vars, sb); eerr != "" {
				return eerr
			}
		}
		return ""

	case ^ast.When_Stmt:
		cond, cerr := eval_when_cond(ctx, s.cond)
		if cerr != "" { return cerr }
		branch := cond ? s.body : s.else_stmt
		if branch == nil { return "" }
		if blk, is_blk := branch.derived.(^ast.Block_Stmt); is_blk {
			// Odin `when` blocks do not introduce a new lexical scope.
			return translate_block_stmts(ctx, pinfo, locals, blk.stmts, indent, loop_depth, loop_mut_vars, sb)
		}
		return translate_stmt(ctx, pinfo, locals, branch, indent, loop_depth, loop_mut_vars, sb)

	case ^ast.Switch_Stmt:
		return translate_switch(ctx, pinfo, locals, s, indent, loop_depth, loop_mut_vars, sb)

	case ^ast.For_Stmt:
		return translate_for_stmt(ctx, pinfo, locals, s, indent, loop_depth, loop_mut_vars, sb)

	case ^ast.Range_Stmt:
		return translate_range_stmt(ctx, pinfo, locals, s, indent, loop_depth, loop_mut_vars, sb)

	case ^ast.Value_Decl:
		return translate_local_decl(ctx, pinfo, locals, s, indent, sb)

	case ^ast.Assign_Stmt:
		return translate_assign_stmt(ctx, pinfo, locals, s, indent, sb)

	case ^ast.Expr_Stmt:
		return translate_expr_stmt(ctx, pinfo, locals, s, indent, sb)
	}
	return pos_err(stmt.pos, "unsupported statement %T", stmt.derived)
}

@(private)
stmt_has_nested_labeled_break :: proc(stmt: ^ast.Stmt, label: string, nested_depth: int) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts {
			if stmt_has_nested_labeled_break(st, label, nested_depth) { return true }
		}
	case ^ast.If_Stmt:
		if stmt_has_nested_labeled_break(s.body, label, nested_depth) { return true }
		if stmt_has_nested_labeled_break(s.else_stmt, label, nested_depth) { return true }
	case ^ast.Switch_Stmt:
		return stmt_has_nested_labeled_break(s.body, label, nested_depth)
	case ^ast.Case_Clause:
		for st in s.body {
			if stmt_has_nested_labeled_break(st, label, nested_depth) { return true }
		}
	case ^ast.For_Stmt:
		return stmt_has_nested_labeled_break(s.body, label, nested_depth + 1)
	case ^ast.Range_Stmt:
		return stmt_has_nested_labeled_break(s.body, label, nested_depth + 1)
	case ^ast.Branch_Stmt:
		if s.tok.kind == .Break && s.label != nil && nested_depth > 0 {
			if lid, ok := s.label.derived.(^ast.Ident); ok && lid.name == label {
				return true
			}
		}
	}
	return false
}

@(private)
emit_loop_match_tail :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	sb: ^strings.Builder,
	indent: int,
	loop_depth: int,
	locals: ^map[string]Local_Info,
	mut_vars: []string,
	outer_loop_mut_vars: []string,
) {
	ret_tmp := next_tmp(ctx, "lret")
	done_tmp := next_tmp(ctx, "ldone")
	write_indent(sb, indent)
	if loop_depth > 0 {
		fmt.sbprintf(sb, "| .ret %s => return LoopStep.ret %s\n", ret_tmp, ret_tmp)
	} else {
		fmt.sbprintf(sb, "| .ret %s => return %s\n", ret_tmp, ret_tmp)
	}
	write_indent(sb, indent)
	if len(mut_vars) == 0 {
		strings.write_string(sb, "| .done _ => pure ()\n")
	} else {
		fmt.sbprintf(sb, "| .done %s => do\n", done_tmp)
		emit_unpack_state(sb, indent + 2, done_tmp, locals, mut_vars, .AS_ASSIGN)
	}
	if loop_depth > 0 {
		for entry in pinfo.loop_labels {
			if entry.brk_var != "" && entry.depth <= loop_depth {
				write_indent(sb, indent)
				fmt.sbprintf(sb, "if %s then do\n", entry.brk_var)
				write_indent(sb, indent + 2)
				fmt.sbprintf(sb, "return LoopStep.brk %s\n", tuple_of_vars(locals, outer_loop_mut_vars))
			}
		}
	}
}

Total_Fold_Kind :: enum {
	NONE,
	DESC,
	WINDOW,
	ASC_LT,
}

@(private)
parse_int_literal :: proc(expr: ^ast.Expr) -> (i64, bool) {
	lit, ok := ast.unparen_expr(expr).derived.(^ast.Basic_Lit)
	if !ok || lit.tok.kind != .Integer { return 0, false }
	v, vok := strconv.parse_i64(lit.tok.text)
	return v, vok
}

@(private)
ident_expr_name :: proc(expr: ^ast.Expr) -> (string, bool) {
	id, ok := ast.unparen_expr(expr).derived.(^ast.Ident)
	if !ok { return "", false }
	return id.name, true
}

@(private)
parse_step_assign :: proc(stmt: ^ast.Stmt, name: string) -> (tokenizer.Token_Kind, i64, bool) {
	asgn, ok := stmt.derived.(^ast.Assign_Stmt)
	if !ok || len(asgn.lhs) != 1 || len(asgn.rhs) != 1 { return .Eq, 0, false }
	lname, lok := ident_expr_name(asgn.lhs[0])
	if !lok || lname != name { return .Eq, 0, false }
	if asgn.op.kind == .Add_Eq || asgn.op.kind == .Sub_Eq {
		val, vok := parse_int_literal(asgn.rhs[0])
		return asgn.op.kind, val, vok
	}
	if asgn.op.kind == .Eq {
		if bin, bok := ast.unparen_expr(asgn.rhs[0]).derived.(^ast.Binary_Expr); bok && (bin.op.kind == .Add || bin.op.kind == .Sub) {
			if rname, rok := ident_expr_name(bin.left); rok && rname == name {
				if val, vok := parse_int_literal(bin.right); vok {
					return (bin.op.kind == .Add) ? .Add_Eq : .Sub_Eq, val, true
				}
			}
		}
	}
	return .Eq, 0, false
}

@(private)
count_assigns_to :: proc(stmt: ^ast.Stmt, name: string) -> int {
	if stmt == nil { return 0 }
	count := 0
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts { count += count_assigns_to(st, name) }
	case ^ast.If_Stmt:
		count += count_assigns_to(s.init, name)
		count += count_assigns_to(s.body, name)
		count += count_assigns_to(s.else_stmt, name)
	case ^ast.Switch_Stmt:
		count += count_assigns_to(s.init, name)
		count += count_assigns_to(s.body, name)
	case ^ast.Case_Clause:
		for st in s.body { count += count_assigns_to(st, name) }
	case ^ast.For_Stmt:
		count += count_assigns_to(s.init, name)
		count += count_assigns_to(s.body, name)
		count += count_assigns_to(s.post, name)
	case ^ast.Range_Stmt:
		count += count_assigns_to(s.init, name)
		count += count_assigns_to(s.body, name)
	case ^ast.Value_Decl:
		for nm in s.names {
			if id, id_ok := nm.derived.(^ast.Ident); id_ok && id.name == name { count += 1 }
		}
	case ^ast.Assign_Stmt:
		for lhs in s.lhs {
			if root_name, _, pok := unwrap_place(lhs); pok && root_name == name { count += 1 }
		}
	}
	return count
}

@(private)
recognize_total_fold :: proc(locals: ^map[string]Local_Info, fs: ^ast.For_Stmt) -> (Total_Fold_Kind, string, ^ast.Expr, ^ast.Expr, i64, i64) {
	// Descending-by-1: `for i := hi; i >= lo; i -= 1`
	if fs.init != nil && fs.post != nil && fs.cond != nil {
		if vd, vd_ok := fs.init.derived.(^ast.Value_Decl); vd_ok && vd.is_mutable && len(vd.names) == 1 && len(vd.values) == 1 {
			if id, id_ok := vd.names[0].derived.(^ast.Ident); id_ok && id.name != "_" {
				if li, lok := locals[id.name]; lok && li.type.kind == .I64 {
					if sop, sval, sok := parse_step_assign(fs.post, id.name); sok && sop == .Sub_Eq && sval == 1 {
						if bin, bok := ast.unparen_expr(fs.cond).derived.(^ast.Binary_Expr); bok && bin.op.kind == .Gt_Eq {
							if ln, ln_ok := ident_expr_name(bin.left); ln_ok && ln == id.name && count_assigns_to(fs.body, id.name) == 0 {
								return .DESC, id.name, vd.values[0], bin.right, 0, 0
							}
						}
					}
				}
			}
		}
	}
	// Windowed positive-stride: `for k + W <= hi { ...; k += S }`
	if fs.init == nil && fs.post == nil && fs.cond != nil && fs.body != nil {
		if blk, blk_ok := fs.body.derived.(^ast.Block_Stmt); blk_ok && len(blk.stmts) > 0 {
			if bin, bok := ast.unparen_expr(fs.cond).derived.(^ast.Binary_Expr); bok && bin.op.kind == .Lt_Eq {
				if lbin, lb_ok := ast.unparen_expr(bin.left).derived.(^ast.Binary_Expr); lb_ok && lbin.op.kind == .Add {
					if kname, k_ok := ident_expr_name(lbin.left); k_ok {
						if wv, w_ok := parse_int_literal(lbin.right); w_ok && wv >= 0 {
							if li, lok := locals[kname]; lok && li.type.kind == .I64 {
								last := blk.stmts[len(blk.stmts) - 1]
								if sop, sval, sok := parse_step_assign(last, kname); sok && sop == .Add_Eq && sval > 0 && count_assigns_to(fs.body, kname) == 1 {
									return .WINDOW, kname, bin.right, nil, wv, sval
								}
							}
						}
					}
				}
			}
		}
	}
	// Ascending-by-1: `for ; k < hi; k += 1`
	if fs.init == nil && fs.post != nil && fs.cond != nil {
		if bin, bok := ast.unparen_expr(fs.cond).derived.(^ast.Binary_Expr); bok && bin.op.kind == .Lt {
			if kname, k_ok := ident_expr_name(bin.left); k_ok {
				if li, lok := locals[kname]; lok && li.type.kind == .I64 {
					if sop, sval, sok := parse_step_assign(fs.post, kname); sok && sop == .Add_Eq && sval == 1 && count_assigns_to(fs.body, kname) == 0 {
						return .ASC_LT, kname, bin.right, nil, 0, 1
					}
				}
			}
		}
	}
	return .NONE, "", nil, nil, 0, 0
}

@(private)
translate_for_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	fs: ^ast.For_Stmt,
	indent: int,
	loop_depth: int,
	loop_mut_vars: []string,
	sb: ^strings.Builder,
) -> string {
	for_locals := clone_locals(locals)
	if fs.init != nil {
		if ierr := translate_stmt(ctx, pinfo, &for_locals, fs.init, indent, loop_depth, loop_mut_vars, sb); ierr != "" {
			return ierr
		}
	}
	pushed_label := false
	if fs.label != nil {
		lid, lok := fs.label.derived.(^ast.Ident)
		if !lok {
			return pos_err(fs.label.pos, "unsupported loop label")
		}
		for existing in pinfo.loop_labels {
			if existing.label == lid.name {
				return pos_err(fs.label.pos, "duplicate loop label '%s' is unsupported", lid.name)
			}
		}
		brk_var := ""
		if stmt_has_nested_labeled_break(fs.body, lid.name, 0) {
			brk_var = next_tmp(ctx, fmt.tprintf("brk_%s", lid.name))
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let mut %s : OdinBool := false\n", brk_var)
			for_locals[brk_var] = Local_Info{type = Odin_Type{kind = .BOOL}, is_mut = true}
		}
		append(&pinfo.loop_labels, Loop_Label_Info{label = lid.name, brk_var = brk_var, depth = loop_depth + 1})
		pushed_label = true
	}

	mut_vars := sorted_mut_vars(&for_locals)
	st_type := tuple_of_var_types(&for_locals, mut_vars)
	st_init := tuple_of_vars(&for_locals, mut_vars)

	fold_ok := false
	fold_head := ""
	fold_idx := "_step_idx"
	if ctx.total_folds {
		fkind, fidx_name, hi_expr, lo_expr, win_w, win_s := recognize_total_fold(&for_locals, fs)
		switch fkind {
		case .NONE:
		case .DESC:
			hi_s, _, herr := translate_expr(ctx, pinfo, &for_locals, hi_expr, Odin_Type{kind = .I64})
			if herr != "" { return herr }
			lo_s, _, lerr := translate_expr(ctx, pinfo, &for_locals, lo_expr, Odin_Type{kind = .I64})
			if lerr != "" { return lerr }
			fold_head = fmt.tprintf("rangeLoopDown (%s) (%s)", hi_s, lo_s)
			fold_idx = local_lean_name(&for_locals, fidx_name)
			fold_ok = true
		case .WINDOW:
			hi_s, _, herr := translate_expr(ctx, pinfo, &for_locals, hi_expr, Odin_Type{kind = .I64})
			if herr != "" { return herr }
			fold_head = fmt.tprintf("stepLoopWindow (%s) (%s) (%d : I64) (%d : I64)", local_lean_name(&for_locals, fidx_name), hi_s, win_w, win_s)
			fold_ok = true
		case .ASC_LT:
			hi_s, _, herr := translate_expr(ctx, pinfo, &for_locals, hi_expr, Odin_Type{kind = .I64})
			if herr != "" { return herr }
			fold_head = fmt.tprintf("stepLoopLt (%s) (%s) ((1 : I64))", local_lean_name(&for_locals, fidx_name), hi_s)
			fold_ok = true
		}
	}

	cond_st := next_tmp(ctx, "cst")
	cond_sb := strings.builder_make()
	emit_unpack_state(&cond_sb, indent + 4, cond_st, &for_locals, mut_vars, .AS_LET)
	cond_expr := "true"
	if fs.cond != nil {
		cond_locals := clone_locals(&for_locals)
		for mv in mut_vars {
			li := cond_locals[mv]
			li.is_mut = false
			cond_locals[mv] = li
		}
		cl, _, cerr := translate_expr(ctx, pinfo, &cond_locals, fs.cond, Odin_Type{kind = .BOOL})
		if cerr != "" { return cerr }
		cond_expr = cl
	}
	write_indent(&cond_sb, indent + 4)
	fmt.sbprintf(&cond_sb, "pure (%s)\n", cond_expr)

	body_st := next_tmp(ctx, "bst")
	body_sb := strings.builder_make()
	emit_unpack_state(&body_sb, indent + 4, body_st, &for_locals, mut_vars, .AS_LET_MUT)
	body_locals := clone_locals(&for_locals)
	saved_emitted := pinfo.emitted_mut_locals
	pinfo.emitted_mut_locals = fresh_emitted_mut_locals(&for_locals, mut_vars)
	saved_post := pinfo.cur_loop_post
	pinfo.cur_loop_post = fs.post
	if fs.body != nil {
		if berr := translate_stmt(ctx, pinfo, &body_locals, fs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
			pinfo.emitted_mut_locals = saved_emitted
			pinfo.cur_loop_post = saved_post
			if pushed_label { pop(&pinfo.loop_labels) }
			return berr
		}
	}
	pinfo.cur_loop_post = saved_post
	if fs.post != nil {
		if perr := translate_stmt(ctx, pinfo, &body_locals, fs.post, indent + 4, loop_depth + 1, mut_vars, &body_sb); perr != "" {
			pinfo.emitted_mut_locals = saved_emitted
			if pushed_label { pop(&pinfo.loop_labels) }
			return perr
		}
	}
	pinfo.emitted_mut_locals = saved_emitted
	if pushed_label { pop(&pinfo.loop_labels) }
	write_indent(&body_sb, indent + 4)
	fmt.sbprintf(&body_sb, "return LoopStep.cont %s\n", st_init)

	if fold_ok {
		write_indent(sb, indent)
		fmt.sbprintf(sb, "match ← %s %s\n", fold_head, st_init)
		write_indent(sb, indent + 2)
		fmt.sbprintf(sb, "(fun (%s : I64) (%s : %s) => do\n", fold_idx, body_st, st_type)
		strings.write_string(sb, strings.to_string(body_sb))
		write_indent(sb, indent + 2)
		strings.write_string(sb, ") with\n")
		emit_loop_match_tail(ctx, pinfo, sb, indent, loop_depth, &for_locals, mut_vars, loop_mut_vars)
		return ""
	}
	pinfo.needs_fuel = true
	write_indent(sb, indent)
	fmt.sbprintf(sb, "match ← whileLoop fuel\n")
	write_indent(sb, indent + 2)
	fmt.sbprintf(sb, "(fun (%s : %s) => do\n", cond_st, st_type)
	strings.write_string(sb, strings.to_string(cond_sb))
	write_indent(sb, indent + 2)
	strings.write_string(sb, ")\n")
	write_indent(sb, indent + 2)
	fmt.sbprintf(sb, "(fun (%s : %s) => do\n", body_st, st_type)
	strings.write_string(sb, strings.to_string(body_sb))
	write_indent(sb, indent + 2)
	fmt.sbprintf(sb, ") %s with\n", st_init)
	emit_loop_match_tail(ctx, pinfo, sb, indent, loop_depth, &for_locals, mut_vars, loop_mut_vars)
	return ""
}

@(private)
translate_range_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	rs: ^ast.Range_Stmt,
	indent: int,
	loop_depth: int,
	loop_mut_vars: []string,
	sb: ^strings.Builder,
) -> string {
	if rs.reverse {
		return pos_err(rs.pos, "reverse range loops are unsupported")
	}
	range_locals := clone_locals(locals)
	if rs.init != nil {
		if ierr := translate_stmt(ctx, pinfo, &range_locals, rs.init, indent, loop_depth, loop_mut_vars, sb); ierr != "" {
			return ierr
		}
	}
	pushed_label := false
	if rs.label != nil {
		lid, lok := rs.label.derived.(^ast.Ident)
		if !lok {
			return pos_err(rs.label.pos, "unsupported loop label")
		}
		for existing in pinfo.loop_labels {
			if existing.label == lid.name {
				return pos_err(rs.label.pos, "duplicate loop label '%s' is unsupported", lid.name)
			}
		}
		brk_var := ""
		if stmt_has_nested_labeled_break(rs.body, lid.name, 0) {
			brk_var = next_tmp(ctx, fmt.tprintf("brk_%s", lid.name))
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let mut %s : OdinBool := false\n", brk_var)
			range_locals[brk_var] = Local_Info{type = Odin_Type{kind = .BOOL}, is_mut = true}
		}
		append(&pinfo.loop_labels, Loop_Label_Info{label = lid.name, brk_var = brk_var, depth = loop_depth + 1})
		pushed_label = true
	}

	mut_vars := sorted_mut_vars(&range_locals)
	st_type := tuple_of_var_types(&range_locals, mut_vars)
	st_init := tuple_of_vars(&range_locals, mut_vars)

	rexpr := ast.unparen_expr(rs.expr)
	if be, is_bin := rexpr.derived.(^ast.Binary_Expr); is_bin && (be.op.kind == .Range_Half || be.op.kind == .Range_Full) {
		if len(rs.vals) > 1 {
			return pos_err(rs.pos, "integer range loop expects at most 1 loop variable")
		}
		idx_name := next_tmp(ctx, "idx")
		if len(rs.vals) == 1 {
			id, id_ok := rs.vals[0].derived.(^ast.Ident)
			if !id_ok { return pos_err(rs.vals[0].pos, "unsupported range variable") }
			if id.name != "_" { idx_name = id.name }
		}
		range_t := Odin_Type{kind = .I64}
		if lt, lok := infer_expr_type(ctx, pinfo, &range_locals, be.left); lok && (lt.kind == .U64 || lt.kind == .U8) {
			range_t = Odin_Type{kind = lt.kind}
		} else if ht, hok := infer_expr_type(ctx, pinfo, &range_locals, be.right); hok && (ht.kind == .U64 || ht.kind == .U8) {
			range_t = Odin_Type{kind = ht.kind}
		}
		lo_s, lo_t, lerr := translate_expr(ctx, pinfo, &range_locals, be.left, range_t)
		if lerr != "" { return lerr }
		hi_s, hi_t, herr := translate_expr(ctx, pinfo, &range_locals, be.right, range_t)
		if herr != "" { return herr }
		if lo_t.kind != range_t.kind || hi_t.kind != range_t.kind {
			if pushed_label { pop(&pinfo.loop_labels) }
			return pos_err(rexpr.pos, "mismatched integer range bound types")
		}

		body_st := next_tmp(ctx, "bst")
		body_sb := strings.builder_make()
		emit_unpack_state(&body_sb, indent + 4, body_st, &range_locals, mut_vars, .AS_LET_MUT)
		body_locals := clone_locals(&range_locals)
		body_locals[idx_name] = Local_Info{type = range_t, is_mut = false}
		saved_emitted := pinfo.emitted_mut_locals
		pinfo.emitted_mut_locals = fresh_emitted_mut_locals(&range_locals, mut_vars)
		saved_post := pinfo.cur_loop_post
		pinfo.cur_loop_post = nil
		if berr := translate_stmt(ctx, pinfo, &body_locals, rs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
			pinfo.emitted_mut_locals = saved_emitted
			pinfo.cur_loop_post = saved_post
			if pushed_label { pop(&pinfo.loop_labels) }
			return berr
		}
		pinfo.emitted_mut_locals = saved_emitted
		pinfo.cur_loop_post = saved_post
		if pushed_label { pop(&pinfo.loop_labels) }
		write_indent(&body_sb, indent + 4)
		fmt.sbprintf(&body_sb, "return LoopStep.cont %s\n", st_init)

		fn_name := ""
		if range_t.kind == .U64 {
			fn_name = be.op.kind == .Range_Half ? "rangeLoopU64" : "rangeLoopU64Incl"
		} else if range_t.kind == .U8 {
			fn_name = be.op.kind == .Range_Half ? "rangeLoopU8" : "rangeLoopU8Incl"
		} else {
			fn_name = be.op.kind == .Range_Half ? "rangeLoop" : "rangeLoopIncl"
		}
		write_indent(sb, indent)
		fmt.sbprintf(sb, "match ← %s (%s) (%s) %s\n", fn_name, lo_s, hi_s, st_init)
		write_indent(sb, indent + 2)
		fmt.sbprintf(sb, "(fun (%s : %s) (%s : %s) => do\n", lean_ident(idx_name), lean_type_name(range_t), body_st, st_type)
		strings.write_string(sb, strings.to_string(body_sb))
		write_indent(sb, indent + 2)
		strings.write_string(sb, ") with\n")
		emit_loop_match_tail(ctx, pinfo, sb, indent, loop_depth, &range_locals, mut_vars, loop_mut_vars)
		return ""
	}

	// By-ref fixed-array iteration (`!ctx.sep_heap`): `for &w in p^` or `for &w in arr`
	if len(rs.vals) >= 1 {
		if un0, is_and0 := ast.unparen_expr(rs.vals[0]).derived.(^ast.Unary_Expr); is_and0 && un0.op.kind == .And {
			if ctx.sep_heap {
				if pushed_label { pop(&pinfo.loop_labels) }
				return pos_err(rs.vals[0].pos, "by-ref range loop is unsupported in sep-heap mode")
			}
			if len(rs.vals) > 2 {
				if pushed_label { pop(&pinfo.loop_labels) }
				return pos_err(rs.pos, "range loop supports at most 2 variables")
			}
			elem_id, elem_ok := ast.unparen_expr(un0.expr).derived.(^ast.Ident)
			if !elem_ok || elem_id.name == "_" {
				if pushed_label { pop(&pinfo.loop_labels) }
				return pos_err(rs.vals[0].pos, "unsupported by-ref range element variable")
			}
			elem_name := elem_id.name
			loop_idx := next_tmp(ctx, "idx")
			idx_name := ""
			if len(rs.vals) == 2 {
				id1, ok1 := rs.vals[1].derived.(^ast.Ident)
				if !ok1 {
					if pushed_label { pop(&pinfo.loop_labels) }
					return pos_err(rs.vals[1].pos, "unsupported range index variable")
				}
				if id1.name != "_" { idx_name = id1.name }
			}
			base_name := ""
			is_ptr_deref := false
			arr_t := Odin_Type{}
			if dref, is_deref := rexpr.derived.(^ast.Deref_Expr); is_deref {
				if bid, bok := ast.unparen_expr(dref.expr).derived.(^ast.Ident); bok {
					if bli, lok := range_locals[bid.name]; lok && bli.is_mut && bli.type.kind == .PTR && bli.type.elem != nil && bli.type.elem.kind == .ARRAY && bli.type.elem.elem != nil {
						base_name = bid.name
						is_ptr_deref = true
						arr_t = bli.type.elem^
					}
				}
			} else if bid, bok := rexpr.derived.(^ast.Ident); bok {
				if bli, lok := range_locals[bid.name]; lok && bli.is_mut && bli.type.kind == .ARRAY && bli.type.elem != nil {
					base_name = bid.name
					is_ptr_deref = false
					arr_t = bli.type
				}
			}
			if base_name == "" || arr_t.arr_len < 0 {
				if pushed_label { pop(&pinfo.loop_labels) }
				return pos_err(rexpr.pos, "by-ref range loop only supports mutable fixed arrays or pointers to fixed arrays")
			}
			if elem_name == base_name || (idx_name != "" && (idx_name == base_name || elem_name == idx_name)) {
				if pushed_label { pop(&pinfo.loop_labels) }
				return pos_err(rs.pos, "by-ref range loop variable shadows base array")
			}
			if _, shadows := range_locals[elem_name]; shadows {
				if pushed_label { pop(&pinfo.loop_labels) }
				return pos_err(rs.vals[0].pos, "by-ref range element variable shadows existing local")
			}
			if idx_name != "" {
				if _, shadows := range_locals[idx_name]; shadows {
					if pushed_label { pop(&pinfo.loop_labels) }
					return pos_err(rs.vals[1].pos, "by-ref range index variable shadows existing local")
				}
			}
			if !stmt_ok_for_byref_range(rs.body, base_name, elem_name, idx_name) {
				if pushed_label { pop(&pinfo.loop_labels) }
				return pos_err(rs.body.pos, "by-ref range loop body contains unsupported control flow, base-array aliasing, or address-of element")
			}
			base_lean := local_lean_name(&range_locals, base_name)
			arr_lean_t := lean_type_name(arr_t)
			elem_t := arr_t.elem^
			if is_ptr_deref {
				chk_tmp := next_tmp(ctx, "deref")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", chk_tmp, arr_lean_t, base_lean)
			}
			body_st := next_tmp(ctx, "bst")
			arr_tmp := next_tmp(ctx, "arr")
			set_tmp := next_tmp(ctx, "set")
			body_sb := strings.builder_make()
			emit_unpack_state(&body_sb, indent + 4, body_st, &range_locals, mut_vars, .AS_LET_MUT)
			if is_ptr_deref {
				write_indent(&body_sb, indent + 4)
				fmt.sbprintf(&body_sb, "let %s : %s := (← derefMut (%s))\n", arr_tmp, arr_lean_t, base_lean)
			} else {
				arr_tmp = base_lean
			}
			if idx_name != "" {
				write_indent(&body_sb, indent + 4)
				fmt.sbprintf(&body_sb, "let %s : I64 := %s\n", lean_ident(idx_name), loop_idx)
			}
			write_indent(&body_sb, indent + 4)
			fmt.sbprintf(&body_sb, "let mut %s : %s := (← fixedGetI64 (%s) (%s))\n", lean_ident(elem_name), lean_type_name(elem_t), arr_tmp, loop_idx)
			body_locals := clone_locals(&range_locals)
			body_locals[elem_name] = Local_Info{type = elem_t, is_mut = true}
			if idx_name != "" {
				body_locals[idx_name] = Local_Info{type = Odin_Type{kind = .I64}, is_mut = false}
			}
			saved_emitted := pinfo.emitted_mut_locals
			pinfo.emitted_mut_locals = fresh_emitted_mut_locals(&range_locals, mut_vars)
			pinfo.emitted_mut_locals[elem_name] = true
			saved_post := pinfo.cur_loop_post
			pinfo.cur_loop_post = nil
			if berr := translate_stmt(ctx, pinfo, &body_locals, rs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
				pinfo.emitted_mut_locals = saved_emitted
				pinfo.cur_loop_post = saved_post
				if pushed_label { pop(&pinfo.loop_labels) }
				return berr
			}
			pinfo.emitted_mut_locals = saved_emitted
			pinfo.cur_loop_post = saved_post
			if pushed_label { pop(&pinfo.loop_labels) }
			write_indent(&body_sb, indent + 4)
			fmt.sbprintf(&body_sb, "let %s : %s := (← fixedSetI64 (%s) (%s) (%s))\n", set_tmp, arr_lean_t, arr_tmp, loop_idx, lean_ident(elem_name))
			write_indent(&body_sb, indent + 4)
			if is_ptr_deref {
				fmt.sbprintf(&body_sb, "%s := (some (%s))\n", base_lean, set_tmp)
			} else {
				fmt.sbprintf(&body_sb, "%s := %s\n", base_lean, set_tmp)
			}
			write_indent(&body_sb, indent + 4)
			fmt.sbprintf(&body_sb, "return LoopStep.cont %s\n", st_init)

			write_indent(sb, indent)
			fmt.sbprintf(sb, "match ← rangeLoop ((0 : I64)) ((%d : I64)) %s\n", arr_t.arr_len, st_init)
			write_indent(sb, indent + 2)
			fmt.sbprintf(sb, "(fun (%s : I64) (%s : %s) => do\n", loop_idx, body_st, st_type)
			strings.write_string(sb, strings.to_string(body_sb))
			write_indent(sb, indent + 2)
			strings.write_string(sb, ") with\n")
			emit_loop_match_tail(ctx, pinfo, sb, indent, loop_depth, &range_locals, mut_vars, loop_mut_vars)
			return ""
		}
	}

	// Slice / string iteration: `for elem in s` or `for elem, idx in s`
	inferred, iok := infer_expr_type(ctx, pinfo, &range_locals, rexpr)
	if !iok {
		if pushed_label { pop(&pinfo.loop_labels) }
		return pos_err(rexpr.pos, "cannot infer range expression type")
	}
	sl_s, sl_t, serr := translate_expr(ctx, pinfo, &range_locals, rexpr, inferred)
	if serr != "" {
		if pushed_label { pop(&pinfo.loop_labels) }
		return serr
	}
	if sl_t.kind != .SLICE && sl_t.kind != .STRING && sl_t.kind != .ARRAY {
		if pushed_label { pop(&pinfo.loop_labels) }
		return pos_err(rexpr.pos, "range loop only supports slices, strings, fixed arrays, and integer ranges")
	}
	if (sl_t.kind == .SLICE || sl_t.kind == .ARRAY) && sl_t.elem == nil {
		if pushed_label { pop(&pinfo.loop_labels) }
		return pos_err(rexpr.pos, "internal: missing element type for range expression")
	}
	elem_t := sl_t.kind == .STRING ? Odin_Type{kind = .U8} : sl_t.elem^

	elem_name := next_tmp(ctx, "elem")
	idx_name := next_tmp(ctx, "idx")
	if len(rs.vals) >= 1 {
		id0, ok0 := rs.vals[0].derived.(^ast.Ident)
		if !ok0 {
			if pushed_label { pop(&pinfo.loop_labels) }
			return pos_err(rs.vals[0].pos, "unsupported range element variable")
		}
		if id0.name != "_" { elem_name = id0.name }
	}
	if len(rs.vals) >= 2 {
		id1, ok1 := rs.vals[1].derived.(^ast.Ident)
		if !ok1 {
			if pushed_label { pop(&pinfo.loop_labels) }
			return pos_err(rs.vals[1].pos, "unsupported range index variable")
		}
		if id1.name != "_" { idx_name = id1.name }
	}
	if len(rs.vals) > 2 {
		if pushed_label { pop(&pinfo.loop_labels) }
		return pos_err(rs.pos, "range loop supports at most 2 variables")
	}

	body_st := next_tmp(ctx, "bst")
	body_sb := strings.builder_make()
	emit_unpack_state(&body_sb, indent + 4, body_st, &range_locals, mut_vars, .AS_LET_MUT)
	body_locals := clone_locals(&range_locals)
	body_locals[elem_name] = Local_Info{type = elem_t, is_mut = false}
	body_locals[idx_name] = Local_Info{type = Odin_Type{kind = .I64}, is_mut = false}
	saved_emitted := pinfo.emitted_mut_locals
	pinfo.emitted_mut_locals = fresh_emitted_mut_locals(&range_locals, mut_vars)
	saved_post := pinfo.cur_loop_post
	pinfo.cur_loop_post = nil
	if berr := translate_stmt(ctx, pinfo, &body_locals, rs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
		pinfo.emitted_mut_locals = saved_emitted
		pinfo.cur_loop_post = saved_post
		if pushed_label { pop(&pinfo.loop_labels) }
		return berr
	}
	pinfo.emitted_mut_locals = saved_emitted
	pinfo.cur_loop_post = saved_post
	if pushed_label { pop(&pinfo.loop_labels) }
	write_indent(&body_sb, indent + 4)
	fmt.sbprintf(&body_sb, "return LoopStep.cont %s\n", st_init)

	sl_expr := sl_t.kind == .ARRAY ? fmt.tprintf("(%s).toArray", sl_s) : sl_s
	write_indent(sb, indent)
	fmt.sbprintf(sb, "match ← sliceLoop (%s) %s\n", sl_expr, st_init)
	write_indent(sb, indent + 2)
	fmt.sbprintf(sb, "(fun (%s : %s) (%s : I64) (%s : %s) => do\n", lean_ident(elem_name), lean_type_name(elem_t), lean_ident(idx_name), body_st, st_type)
	strings.write_string(sb, strings.to_string(body_sb))
	write_indent(sb, indent + 2)
	strings.write_string(sb, ") with\n")
	emit_loop_match_tail(ctx, pinfo, sb, indent, loop_depth, &range_locals, mut_vars, loop_mut_vars)
	return ""
}

@(private)
is_builtin_strings_proc :: proc(ctx: ^Capture_Ctx, name: string) -> bool {
	switch name {
	case "compare", "index_byte", "last_index_byte", "index", "last_index",
		"contains", "contains_any", "clone", "to_upper", "to_lower", "join", "concatenate",
		"builder_make", "builder_make_len_cap", "to_string",
		"trim_left", "trim_right", "trim_space", "trim_right_space", "replace_all", "equal_fold",
		"fields_iterator", "write_byte", "write_string", "write_bytes", "write_i64":
		return true
	case "has_prefix":
		_, has_extra := ctx.procs[canonical_key(ctx, Sym_Key{pkg = "strings", name = "has_prefix"})]
		return !has_extra
	}
	return false
}

@(private)
try_resolve_mut_user_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	expr: ^ast.Expr,
) -> (callee: ^Proc_Info, call: ^ast.Call_Expr, ok: bool, err: string) {
	e := ast.unparen_expr(expr)
	call_expr, is_call := e.derived.(^ast.Call_Expr)
	if !is_call { return nil, nil, false, "" }
	call = call_expr
	ce := ast.unparen_expr(call.expr)
	key := Sym_Key{}
	found := false
	if id, id_ok := ce.derived.(^ast.Ident); id_ok {
		if _, is_lpp := pinfo.local_pure_procs[id.name]; is_lpp {
			return nil, call, false, ""
		}
		key = canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
		_, found = ctx.procs[key]
	} else if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
		pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
		if !pok { return nil, call, false, "" }
		if pid.name == "strings" && (is_builtin_strings_proc(ctx, sel.field.name) || sel.field.name == "builder_destroy") {
			return nil, call, false, ""
		}
		if pid.name == "slice" && (sel.field.name == "contains" || sel.field.name == "binary_search" || sel.field.name == "linear_search") {
			return nil, call, false, ""
		}
		if pid.name == "fmt" && (sel.field.name == "tprintf" || sel.field.name == "aprintf") {
			return nil, call, false, ""
		}
		tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
		key = canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
		_, found = ctx.procs[key]
	}
	if !found { return nil, call, false, "" }
	if rerr := resolve_proc(ctx, key); rerr != "" { return nil, call, false, rerr }
	target := ctx.procs[key]
	if target.mut_param_name == "" && !target.mutates_heap { return nil, call, false, "" }
	return target, call, true, ""
}

@(private)
is_context_alloc_expr :: proc(expr: ^ast.Expr) -> bool {
	s, sok := ast.unparen_expr(expr).derived.(^ast.Selector_Expr)
	if !sok { return false }
	if imp, iok := ast.unparen_expr(s.expr).derived.(^ast.Implicit); iok && imp.tok.kind == .Context {
		return s.field.name == "allocator" || s.field.name == "temp_allocator"
	}
	if cid, cok := ast.unparen_expr(s.expr).derived.(^ast.Ident); cok && cid.name == "context" {
		return s.field.name == "allocator" || s.field.name == "temp_allocator"
	}
	return false
}

@(private)
is_erased_alloc_arg :: proc(pinfo: ^Proc_Info, expr: ^ast.Expr) -> bool {
	if is_context_alloc_expr(expr) { return true }
	if pinfo != nil {
		if id, iok := ast.unparen_expr(expr).derived.(^ast.Ident); iok {
			for nm in pinfo.erased_alloc_param_names {
				if nm == id.name { return true }
			}
		}
	}
	return false
}

@(private)
is_erased_alloc_param_idx :: proc(info: ^Proc_Info, orig_idx: int) -> bool {
	for ei in info.erased_alloc_param_indices {
		if ei == orig_idx { return true }
	}
	return false
}

@(private)
proc_total_arity :: proc(info: ^Proc_Info) -> int {
	return len(info.params) + len(info.mono_param_indices) + len(info.erased_alloc_param_indices)
}

@(private)
is_mono_param_idx :: proc(info: ^Proc_Info, orig_idx: int) -> bool {
	for mi in info.mono_param_indices {
		if mi == orig_idx { return true }
	}
	return false
}

@(private)
runtime_to_orig_idx :: proc(info: ^Proc_Info, runtime_idx: int) -> int {
	ri := 0
	for oi in 0 ..< proc_total_arity(info) {
		if is_mono_param_idx(info, oi) || is_erased_alloc_param_idx(info, oi) { continue }
		if ri == runtime_idx { return oi }
		ri += 1
	}
	return -1
}

@(private)
proc_min_arity :: proc(callee: ^Proc_Info) -> int {
	total := proc_total_arity(callee)
	ri_map := make([]int, total)
	ri := 0
	for oi in 0 ..< total {
		if is_mono_param_idx(callee, oi) || is_erased_alloc_param_idx(callee, oi) {
			ri_map[oi] = -1
		} else {
			ri_map[oi] = ri
			ri += 1
		}
	}
	min_a := total
	for min_a > 0 {
		oi := min_a - 1
		if is_erased_alloc_param_idx(callee, oi) {
			min_a -= 1
			continue
		}
		if ri_map[oi] >= 0 {
			prm := callee.params[ri_map[oi]]
			if prm.default_nil || prm.default_expr != nil || prm.is_variadic {
				min_a -= 1
				continue
			}
		}
		break
	}
	return min_a
}

@(private)
verify_mono_call_args :: proc(ctx: ^Capture_Ctx, caller: ^Proc_Info, callee: ^Proc_Info, args: []^ast.Expr, pos: tokenizer.Pos) -> string {
	total := proc_total_arity(callee)
	min_a := proc_min_arity(callee)
	has_var := len(callee.params) > 0 && callee.params[len(callee.params) - 1].is_variadic
	if len(args) < min_a || (!has_var && len(args) > total) {
		return pos_err(pos, "wrong argument count in call to '%s'", callee.odin_name)
	}
	for ei in callee.erased_alloc_param_indices {
		if ei < len(args) {
			if !is_erased_alloc_arg(caller, args[ei]) {
				return pos_err(args[ei].pos, "allocator argument in call to '%s' must be context.allocator, context.temp_allocator, or an erased allocator parameter", callee.odin_name)
			}
		}
	}
	for mi, k in callee.mono_param_indices {
		if k >= len(callee.mono_param_names) {
			return pos_err(pos, "internal: missing monomorphic parameter name for call to '%s'", callee.odin_name)
		}
		pname := callee.mono_param_names[k]
		arg := args[mi]
		ae := ast.unparen_expr(arg)
		if bv, is_bool := ctx.mono_bools[pname]; is_bool {
			if id, is_id := ae.derived.(^ast.Ident); is_id {
				if id.name == pname { continue }
				if id.name == "true" && bv { continue }
				if id.name == "false" && !bv { continue }
				if ov, is_ob := ctx.mono_bools[id.name]; is_ob && ov == bv { continue }
			}
			return pos_err(arg.pos, "compile-time bool argument for '$%s' in call to '%s' must match --mono binding", pname, callee.odin_name)
		}
		if bt, is_type := ctx.mono_types[pname]; is_type {
			if at, aerr := resolve_type_expr(ctx, callee.pkg, ae); aerr == "" && types_equal(at, bt) {
				continue
			}
			return pos_err(arg.pos, "compile-time type argument for '$%s' in call to '%s' must match --mono binding", pname, callee.odin_name)
		}
		return pos_err(arg.pos, "unbound polymorphic parameter '$%s' in call to '%s'", pname, callee.odin_name)
	}
	return ""
}

@(private)
build_user_call_str_pre :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	callee: ^Proc_Info,
	arg_strs: []string,
	pos: tokenizer.Pos,
) -> (string, string) {
	if len(arg_strs) != len(callee.params) {
		return "", pos_err(pos, "wrong argument count in call to '%s'", callee.odin_name)
	}
	parts: [dynamic]string
	if callee.needs_fuel {
		pinfo.needs_fuel = true
		append(&parts, "fuel")
	}
	if callee.uses_heap {
		li, lok := locals["h"]
		if !lok || li.type.kind != .SEP_HEAP {
			return "", pos_err(pos, "call to heap-using procedure '%s' requires a SepHeap local 'h'", callee.odin_name)
		}
		append(&parts, "h")
	}
	if callee.uses_stack_alloc {
		append(&parts, fmt.tprintf("(stackBase + %d)", pinfo.stack_slots))
	}
	for a in arg_strs {
		append(&parts, fmt.tprintf("(%s)", a))
	}
	if len(parts) == 0 {
		return fmt.tprintf("(← %s)", callee.lean_name), ""
	}
	return fmt.tprintf("(← %s %s)", callee.lean_name, strings.join(parts[:], " ")), ""
}

@(private)
build_user_call_str :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	callee: ^Proc_Info,
	args: []^ast.Expr,
	pos: tokenizer.Pos,
) -> (string, string) {
	if verr := verify_mono_call_args(ctx, pinfo, callee, args, pos); verr != "" {
		return "", verr
	}
	arg_strs: [dynamic]string
	has_var := len(callee.params) > 0 && callee.params[len(callee.params) - 1].is_variadic
	if has_var {
		if callee.mut_param_name != "" || callee.mutates_heap {
			return "", pos_err(pos, "mutating variadic call to '%s' is unsupported (fail-closed)", callee.odin_name)
		}
		var_ri := len(callee.params) - 1
		var_param := callee.params[var_ri]
		if var_param.type.kind != .SLICE || var_param.type.elem == nil {
			return "", pos_err(pos, "internal: malformed variadic parameter in '%s'", callee.odin_name)
		}
		elem_t := var_param.type.elem^
		ri := 0
		vparts: [dynamic]string
		for orig_idx in 0 ..< len(args) {
			if is_mono_param_idx(callee, orig_idx) || is_erased_alloc_param_idx(callee, orig_idx) { continue }
			arg := args[orig_idx]
			u := ast.unparen_expr(arg)
			if _, is_fv := u.derived.(^ast.Field_Value); is_fv {
				return "", pos_err(arg.pos, "named arguments are unsupported in variadic call to '%s'", callee.odin_name)
			}
			if _, is_ell := u.derived.(^ast.Ellipsis); is_ell {
				return "", pos_err(arg.pos, "variadic spread '..' argument is unsupported in call to '%s'", callee.odin_name)
			}
			if un, is_un := u.derived.(^ast.Unary_Expr); is_un && un.op.kind == .Ellipsis {
				return "", pos_err(arg.pos, "variadic spread '..' argument is unsupported in call to '%s'", callee.odin_name)
			}
			if ri < var_ri {
				pt := callee.params[ri].type
				as, at, aerr := translate_expr(ctx, pinfo, locals, arg, pt)
				if aerr != "" { return "", aerr }
				if pt.kind == .HEAP_STRUCT_PTR && pt.nullable && at.kind == .HEAP_STRUCT_PTR && !at.nullable {
					as = fmt.tprintf("(some %s)", as)
				} else if !types_equal(at, pt) {
					return "", pos_err(arg.pos, "argument type mismatch in call to '%s'", callee.odin_name)
				}
				append(&arg_strs, as)
				ri += 1
			} else {
				vs, vt, verr2 := translate_expr(ctx, pinfo, locals, arg, elem_t)
				if verr2 != "" { return "", verr2 }
				if !types_equal(vt, elem_t) {
					return "", pos_err(arg.pos, "variadic argument type mismatch in call to '%s'", callee.odin_name)
				}
				append(&vparts, vs)
			}
		}
		if ri < var_ri {
			return "", pos_err(pos, "missing required argument in call to '%s'", callee.odin_name)
		}
		packed := ""
		if len(vparts) == 0 {
			packed = fmt.tprintf("(#[] : %s)", lean_type_name(var_param.type))
		} else {
			packed = fmt.tprintf("(#[%s] : %s)", strings.join(vparts[:], ", "), lean_type_name(var_param.type))
		}
		append(&arg_strs, packed)
		return build_user_call_str_pre(ctx, pinfo, locals, callee, arg_strs[:], pos)
	}
	ri := 0
	for orig_idx in 0 ..< len(args) {
		if is_mono_param_idx(callee, orig_idx) || is_erased_alloc_param_idx(callee, orig_idx) { continue }
		arg := args[orig_idx]
		pt := callee.params[ri].type
		if !ctx.sep_heap && pt.kind == .PTR && pt.elem != nil {
			if local_nm, is_addr := extract_addr_of_mut_local(locals, arg, pt); is_addr {
				append(&arg_strs, fmt.tprintf("(some %s)", local_lean_name(locals, local_nm)))
				ri += 1
				continue
			}
		}
		as, at, aerr := translate_expr(ctx, pinfo, locals, arg, pt)
		if aerr != "" { return "", aerr }
		if pt.kind == .HEAP_STRUCT_PTR && pt.nullable && at.kind == .HEAP_STRUCT_PTR && !at.nullable {
			as = fmt.tprintf("(some %s)", as)
		}
		append(&arg_strs, as)
		ri += 1
	}
	for ri < len(callee.params) {
		if callee.params[ri].default_nil {
			append(&arg_strs, fmt.tprintf("(none : %s)", lean_type_name(callee.params[ri].type)))
		} else if callee.params[ri].default_expr != nil {
			ds, _, dok := resolve_default_param_expr(ctx, callee.pkg, callee.params[ri].default_expr)
			if !dok {
				return "", pos_err(pos, "failed to resolve default argument in call to '%s'", callee.odin_name)
			}
			append(&arg_strs, ds)
		} else {
			return "", pos_err(pos, "missing required argument in call to '%s'", callee.odin_name)
		}
		ri += 1
	}
	return build_user_call_str_pre(ctx, pinfo, locals, callee, arg_strs[:], pos)
}

@(private)
emit_mut_user_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	callee: ^Proc_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
	tmp_prefix: string,
	pre_arg_strs: []string,
) -> (string, string) {
	mut_arg_name := ""
	mut_arg_is_addr_local := false
	mut_heap_arr_ptr := ""
	mut_heap_arr_len := 0
	if callee.mut_param_name != "" {
		orig_mut_idx := runtime_to_orig_idx(callee, callee.mut_param_idx)
		if callee.mut_param_idx < 0 || orig_mut_idx < 0 || orig_mut_idx >= len(call.args) {
			return "", pos_err(call.pos, "mutating procedure '%s' argument must be a mutable local variable", callee.odin_name)
		}
		arg_expr := call.args[orig_mut_idx]
		if arg_id, id_ok := ast.unparen_expr(arg_expr).derived.(^ast.Ident); id_ok {
			li, lok := locals[arg_id.name]
			if !lok || !li.is_mut {
				return "", pos_err(arg_expr.pos, "argument to mutating procedure '%s' must be a mutable local variable", callee.odin_name)
			}
			mut_arg_name = arg_id.name
		} else if !ctx.sep_heap && callee.mut_param_type.kind == .PTR && callee.mut_param_type.elem != nil {
			if local_nm, is_addr := extract_addr_of_mut_local(locals, arg_expr, callee.mut_param_type); is_addr {
				mut_arg_name = local_nm
				mut_arg_is_addr_local = true
			} else {
				return "", pos_err(arg_expr.pos, "argument to mutating procedure '%s' must be a mutable local variable", callee.odin_name)
			}
		} else if ctx.sep_heap && callee.mut_param_type.kind == .SLICE {
			if hp, ht, hok := extract_heap_arr_slice_ptr(locals, arg_expr); hok && ht.elem != nil && ht.elem.kind == .U8 {
				mut_heap_arr_ptr = hp
				mut_heap_arr_len = ht.arr_len
			} else {
				return "", pos_err(arg_expr.pos, "argument to mutating procedure '%s' must be a mutable local variable", callee.odin_name)
			}
		} else {
			return "", pos_err(arg_expr.pos, "argument to mutating procedure '%s' must be a mutable local variable", callee.odin_name)
		}
	}
	if callee.mutates_heap {
		li, lok := locals["h"]
		if !lok || li.type.kind != .SEP_HEAP || !li.is_mut {
			return "", pos_err(call.pos, "heap-mutating procedure '%s' requires a mutable SepHeap local 'h'", callee.odin_name)
		}
	}
	call_lean := ""
	cerr := ""
	if pre_arg_strs != nil {
		call_lean, cerr = build_user_call_str_pre(ctx, pinfo, locals, callee, pre_arg_strs, call.pos)
	} else {
		call_lean, cerr = build_user_call_str(ctx, pinfo, locals, callee, call.args, call.pos)
	}
	if cerr != "" { return "", cerr }
	tmp := next_tmp(ctx, tmp_prefix)
	write_indent(sb, indent)
	if callee.mutates_heap && callee.mut_param_name == "" && callee.is_void {
		fmt.sbprintf(sb, "let %s : SepHeap := %s\n", tmp, call_lean)
	} else {
		fmt.sbprintf(sb, "let %s := %s\n", tmp, call_lean)
	}
	if callee.mutates_heap && callee.mut_param_name != "" {
		// Return type is `(mut_param, SepHeap)` if void, else `((orig_ret, mut_param), SepHeap)`
		mut_val := callee.is_void ? fmt.tprintf("%s.1", tmp) : fmt.tprintf("%s.1.2", tmp)
		write_indent(sb, indent)
		fmt.sbprintf(sb, "h := %s.2\n", tmp)
		if mut_heap_arr_ptr != "" {
			wtmp := next_tmp(ctx, "hst")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : SepHeap := (← writeBytesSlice h (%s) %d (0 : I64) (%d : I64) (%s))\n", wtmp, mut_heap_arr_ptr, mut_heap_arr_len, mut_heap_arr_len, mut_val)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "h := %s\n", wtmp)
		} else {
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := %s\n", local_lean_name(locals, mut_arg_name), mut_val)
		}
	} else if callee.mutates_heap {
		write_indent(sb, indent)
		if callee.is_void {
			fmt.sbprintf(sb, "h := %s\n", tmp)
		} else {
			fmt.sbprintf(sb, "h := %s.2\n", tmp)
		}
	} else if callee.is_void {
		write_indent(sb, indent)
		if mut_arg_is_addr_local {
			fmt.sbprintf(sb, "%s := (← derefMut (%s))\n", local_lean_name(locals, mut_arg_name), tmp)
		} else {
			fmt.sbprintf(sb, "%s := %s\n", local_lean_name(locals, mut_arg_name), tmp)
		}
	} else {
		write_indent(sb, indent)
		if mut_arg_is_addr_local {
			fmt.sbprintf(sb, "%s := (← derefMut (%s.2))\n", local_lean_name(locals, mut_arg_name), tmp)
		} else {
			fmt.sbprintf(sb, "%s := %s.2\n", local_lean_name(locals, mut_arg_name), tmp)
		}
	}
	return tmp, ""
}

@(private)
try_emit_fields_iterator :: proc(
	ctx: ^Capture_Ctx,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
	indent: int,
	sb: ^strings.Builder,
) -> (string, Odin_Type, bool, string) {
	e := ast.unparen_expr(expr)
	call, cok := e.derived.(^ast.Call_Expr)
	if !cok { return "", Odin_Type{}, false, "" }
	sel, sok := ast.unparen_expr(call.expr).derived.(^ast.Selector_Expr)
	if !sok { return "", Odin_Type{}, false, "" }
	pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
	if !pok || pid.name != "strings" || sel.field.name != "fields_iterator" {
		return "", Odin_Type{}, false, ""
	}
	if len(call.args) != 1 {
		return "", Odin_Type{}, true, pos_err(call.pos, "strings.fields_iterator expects exactly 1 argument (&local)")
	}
	uarg, uok := ast.unparen_expr(call.args[0]).derived.(^ast.Unary_Expr)
	if !uok || uarg.op.kind != .And {
		return "", Odin_Type{}, true, pos_err(call.args[0].pos, "strings.fields_iterator argument must be &local")
	}
	sid, sid_ok := ast.unparen_expr(uarg.expr).derived.(^ast.Ident)
	if !sid_ok {
		return "", Odin_Type{}, true, pos_err(call.args[0].pos, "strings.fields_iterator argument must be &ident")
	}
	li, lok := locals[sid.name]
	if !lok || !li.is_mut || li.type.kind != .STRING {
		return "", Odin_Type{}, true, pos_err(call.args[0].pos, "strings.fields_iterator target '%s' must be a mutable string local", sid.name)
	}
	sl := local_lean_name(locals, sid.name)
	tmp := next_tmp(ctx, "fi")
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s := odinStringFieldsIterator (%s)\n", tmp, sl)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "%s := %s.2.2\n", sl, tmp)
	elems := make([]Odin_Type, 2)
	elems[0] = Odin_Type{kind = .STRING}
	elems[1] = Odin_Type{kind = .BOOL}
	return fmt.tprintf("(%s.1, %s.2.1)", tmp, tmp), Odin_Type{kind = .TUPLE, elems = elems}, true, ""
}

@(private)
hoist_mut_expr :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
	expected: Odin_Type,
	indent: int,
	sb: ^strings.Builder,
) -> (string, Odin_Type, string) {
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Call_Expr:
		ce := ast.unparen_expr(n.expr)
		if id, id_ok := ce.derived.(^ast.Ident); id_ok {
			to_t := Odin_Type{}
			is_cast := false
			if id.name == "bool" {
				to_t = Odin_Type{kind = .BOOL}; is_cast = true
			} else if id.name == "f64" {
				to_t = Odin_Type{kind = .F64}; is_cast = true
			} else if kt, kok := scalar_int_kind_by_name(id.name); kok {
				to_t = Odin_Type{kind = kt}; is_cast = true
			}
			if is_cast && len(n.args) == 1 {
				inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
				inner, from_t, ierr := hoist_mut_expr(ctx, pinfo, locals, n.args[0], iok ? inferred : to_t, indent, sb)
				if ierr != "" { return "", Odin_Type{}, ierr }
				if from_t.kind == .ENUM {
					l_inner, l_t, l_err := lower_enum_cast_source(ctx, from_t, to_t, inner, n.pos)
					if l_err != "" { return "", Odin_Type{}, l_err }
					inner, from_t = l_inner, l_t
				}
				if from_t.kind == .F64 || to_t.kind == .F64 { pinfo.uses_f64 = true }
				casted, cerr := emit_scalar_cast(from_t, to_t, inner, n.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				return casted, to_t, ""
			}
			ekey := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
			if einfo, is_enum := ctx.enums[ekey]; is_enum && einfo.is_backed && len(n.args) == 1 {
				rinfo, rerr := resolve_enum(ctx, ekey, n.pos)
				if rerr != "" { return "", Odin_Type{}, rerr }
				inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
				inner, from_t, ierr := hoist_mut_expr(ctx, pinfo, locals, n.args[0], iok ? inferred : rinfo.backing_type, indent, sb)
				if ierr != "" { return "", Odin_Type{}, ierr }
				casted, cerr := emit_scalar_cast(from_t, rinfo.backing_type, inner, n.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				et := Odin_Type{kind = .ENUM, name = rinfo.lean_name, pkg = rinfo.pkg}
				return fmt.tprintf("({{ raw := (%s) }} : %s)", casted, rinfo.lean_name), et, ""
			}
		}
		callee, mcall, is_mut, merr := try_resolve_mut_user_call(ctx, pinfo, expr)
		if merr != "" { return "", Odin_Type{}, merr }
		if is_mut && !callee.is_void {
			if verr := verify_mono_call_args(ctx, pinfo, callee, mcall.args, mcall.pos); verr != "" {
				return "", Odin_Type{}, verr
			}
			arg_strs: [dynamic]string
			ri := 0
			for orig_idx in 0 ..< len(mcall.args) {
				if is_mono_param_idx(callee, orig_idx) || is_erased_alloc_param_idx(callee, orig_idx) { continue }
				arg := mcall.args[orig_idx]
				pt := callee.params[ri].type
				if !ctx.sep_heap && pt.kind == .PTR && pt.elem != nil {
					if local_nm, is_addr := extract_addr_of_mut_local(locals, arg, pt); is_addr {
						append(&arg_strs, fmt.tprintf("(some %s)", local_lean_name(locals, local_nm)))
						ri += 1
						continue
					}
				}
				hs, ht, herr := hoist_mut_expr(ctx, pinfo, locals, arg, pt, indent, sb)
				if herr != "" { return "", Odin_Type{}, herr }
				if pt.kind == .HEAP_STRUCT_PTR && pt.nullable && ht.kind == .HEAP_STRUCT_PTR && !ht.nullable {
					hs = fmt.tprintf("(some %s)", hs)
				}
				append(&arg_strs, hs)
				ri += 1
			}
			for ri < len(callee.params) {
				if callee.params[ri].default_nil {
					append(&arg_strs, fmt.tprintf("(none : %s)", lean_type_name(callee.params[ri].type)))
				} else if callee.params[ri].default_expr != nil {
					ds, _, dok := resolve_default_param_expr(ctx, callee.pkg, callee.params[ri].default_expr)
					if !dok {
						return "", Odin_Type{}, pos_err(mcall.pos, "failed to resolve default argument in call to '%s'", callee.odin_name)
					}
					append(&arg_strs, ds)
				} else {
					return "", Odin_Type{}, pos_err(mcall.pos, "missing required argument in call to '%s'", callee.odin_name)
				}
				ri += 1
			}
			tmp, uerr := emit_mut_user_call(ctx, pinfo, locals, callee, mcall, indent, sb, "mcall", arg_strs[:])
			if uerr != "" { return "", Odin_Type{}, uerr }
			ret_proj := (callee.mutates_heap && callee.mut_param_name != "") ? fmt.tprintf("%s.1.1", tmp) : fmt.tprintf("%s.1", tmp)
			return ret_proj, callee.orig_ret_type, ""
		}
		last_mut := -1
		for a, ai in n.args {
			if expr_has_mut_call(ctx, pinfo, a) {
				last_mut = ai
			}
		}
		if last_mut >= 0 {
			new_args := make([]^ast.Expr, len(n.args))
			tmp_names: [dynamic]string
			for a, ai in n.args {
				if ai <= last_mut {
					inferred, _ := infer_expr_type(ctx, pinfo, locals, a)
					hs, ht, herr := hoist_mut_expr(ctx, pinfo, locals, a, inferred, indent, sb)
					if herr != "" {
						for tn in tmp_names { delete_key(locals, tn) }
						return "", Odin_Type{}, herr
					}
					atmp := next_tmp(ctx, "marg")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : %s := %s\n", atmp, lean_type_name(ht), hs)
					locals[atmp] = Local_Info{type = ht, is_mut = false}
					append(&tmp_names, atmp)
					id := new(ast.Ident)
					id.name = atmp
					id.pos = a.pos
					id.derived = id
					new_args[ai] = id
				} else {
					new_args[ai] = a
				}
			}
			syn := n^
			syn.args = new_args
			syn.derived = &syn
			res_s, res_t, rerr := translate_expr(ctx, pinfo, locals, &syn, expected)
			for tn in tmp_names { delete_key(locals, tn) }
			return res_s, res_t, rerr
		}
	case ^ast.Selector_Expr:
		if expr_has_mut_call(ctx, pinfo, n.expr) {
			bs, bt, berr := hoist_mut_expr(ctx, pinfo, locals, n.expr, Odin_Type{}, indent, sb)
			if berr != "" { return "", Odin_Type{}, berr }
			stmp := next_tmp(ctx, "msel")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := %s\n", stmp, lean_type_name(bt), bs)
			locals[stmp] = Local_Info{type = bt, is_mut = false}
			id := new(ast.Ident)
			id.name = stmp
			id.pos = n.expr.pos
			id.derived = id
			syn := n^
			syn.expr = id
			syn.derived = &syn
			res_s, res_t, rerr := translate_expr(ctx, pinfo, locals, &syn, expected)
			delete_key(locals, stmp)
			return res_s, res_t, rerr
		}
	case ^ast.Binary_Expr:
		if (n.op.kind == .Cmp_And || n.op.kind == .Cmp_Or) && expr_has_mut_call(ctx, pinfo, n.right) {
			return "", Odin_Type{}, pos_err(n.op.pos, "short-circuit '%s' with mutating RHS call is unsupported", n.op.text)
		}
		if expr_has_mut_call(ctx, pinfo, n.left) || expr_has_mut_call(ctx, pinfo, n.right) {
			left_e := n.left
			right_e := n.right
			tmp_names: [dynamic]string
			if expr_has_mut_call(ctx, pinfo, n.left) {
				ls, lt, lerr := hoist_mut_expr(ctx, pinfo, locals, n.left, Odin_Type{}, indent, sb)
				if lerr != "" { return "", Odin_Type{}, lerr }
				ltmp := next_tmp(ctx, "mbin")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := %s\n", ltmp, lean_type_name(lt), ls)
				locals[ltmp] = Local_Info{type = lt, is_mut = false}
				append(&tmp_names, ltmp)
				id := new(ast.Ident)
				id.name = ltmp
				id.pos = n.left.pos
				id.derived = id
				left_e = id
			}
			if expr_has_mut_call(ctx, pinfo, n.right) {
				rs, rt, rerr := hoist_mut_expr(ctx, pinfo, locals, n.right, Odin_Type{}, indent, sb)
				if rerr != "" { return "", Odin_Type{}, rerr }
				rtmp := next_tmp(ctx, "mbin")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := %s\n", rtmp, lean_type_name(rt), rs)
				locals[rtmp] = Local_Info{type = rt, is_mut = false}
				append(&tmp_names, rtmp)
				id := new(ast.Ident)
				id.name = rtmp
				id.pos = n.right.pos
				id.derived = id
				right_e = id
			}
			syn := n^
			syn.left = left_e
			syn.right = right_e
			syn.derived = &syn
			res_s, res_t, rerr := translate_expr(ctx, pinfo, locals, &syn, expected)
			for tn in tmp_names { delete_key(locals, tn) }
			return res_s, res_t, rerr
		}
	case ^ast.Unary_Expr:
		if n.op.kind == .Not && expr_has_mut_call(ctx, pinfo, n.expr) {
			inner, t, ierr := hoist_mut_expr(ctx, pinfo, locals, n.expr, Odin_Type{kind = .BOOL}, indent, sb)
			if ierr != "" { return "", Odin_Type{}, ierr }
			return fmt.tprintf("(!(%s))", inner), t, ""
		}
	case ^ast.Type_Cast:
		if n.tok.kind != .Transmute {
			to_t, terr := resolve_type_expr(ctx, pinfo.pkg, n.type)
			if terr != "" { return "", Odin_Type{}, terr }
			if is_int_kind(to_t.kind) || to_t.kind == .BOOL || to_t.kind == .F64 {
				inferred, iok := infer_expr_type(ctx, pinfo, locals, n.expr)
				inner, from_t, ierr := hoist_mut_expr(ctx, pinfo, locals, n.expr, iok ? inferred : to_t, indent, sb)
				if ierr != "" { return "", Odin_Type{}, ierr }
				if from_t.kind == .ENUM {
					l_inner, l_t, l_err := lower_enum_cast_source(ctx, from_t, to_t, inner, n.pos)
					if l_err != "" { return "", Odin_Type{}, l_err }
					inner, from_t = l_inner, l_t
				}
				if from_t.kind == .F64 || to_t.kind == .F64 { pinfo.uses_f64 = true }
				casted, cerr := emit_scalar_cast(from_t, to_t, inner, n.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				return casted, to_t, ""
			}
		}
	}
	return translate_expr(ctx, pinfo, locals, expr, expected)
}

@(private)
translate_copy_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if len(call.args) != 2 {
		return pos_err(call.pos, "copy() expects 2 arguments")
	}
	dst_expr := call.args[0]
	src_expr := call.args[1]
	dst_un := ast.unparen_expr(dst_expr)
	buf_name := ""
	lo := ""
	hi := ""
	dst_slice_t := Odin_Type{}
	if id, is_id := dst_un.derived.(^ast.Ident); is_id {
		buf_name = id.name
		li, lok := locals[buf_name]
		if !lok || !li.is_mut || li.type.kind != .SLICE {
			return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
		}
		dst_slice_t = li.type
		lo = "(0 : I64)"
		hi = fmt.tprintf("(← sliceLen (%s))", local_lean_name(locals, buf_name))
	} else if sl, is_slice := dst_un.derived.(^ast.Slice_Expr); is_slice {
		if sl.interval.kind != .Colon {
			return pos_err(dst_expr.pos, "copy() destination slice interval is unsupported")
		}
		base_id, base_ok := ast.unparen_expr(sl.expr).derived.(^ast.Ident)
		if !base_ok {
			return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
		}
		buf_name = base_id.name
		li, lok := locals[buf_name]
		if !lok || !li.is_mut || li.type.kind != .SLICE {
			return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
		}
		dst_slice_t = li.type
		if sl.low == nil {
			lo = "(0 : I64)"
		} else {
			ls, _, lerr := translate_expr(ctx, pinfo, locals, sl.low, Odin_Type{kind = .I64})
			if lerr != "" { return lerr }
			lo = ls
		}
		if sl.high == nil {
			hi = fmt.tprintf("(← sliceLen (%s))", local_lean_name(locals, buf_name))
		} else {
			hs, _, herr := translate_expr(ctx, pinfo, locals, sl.high, Odin_Type{kind = .I64})
			if herr != "" { return herr }
			hi = hs
		}
	} else {
		return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
	}
	if dst_slice_t.elem == nil {
		return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
	}
	inferred, iok := infer_expr_type(ctx, pinfo, locals, src_expr)
	if !iok {
		return pos_err(src_expr.pos, "cannot infer copy() source type")
	}
	src_ok := false
	if inferred.kind == .SLICE && inferred.elem != nil && types_equal(dst_slice_t.elem^, inferred.elem^) {
		src_ok = true
	} else if inferred.kind == .STRING && dst_slice_t.elem^.kind == .U8 {
		src_ok = true
	}
	if !src_ok {
		return pos_err(src_expr.pos, "copy() source type mismatch")
	}
	src_lean, _, serr := translate_expr(ctx, pinfo, locals, src_expr, inferred)
	if serr != "" { return serr }
	tmp := next_tmp(ctx, "copy")
	buf_lean := local_lean_name(locals, buf_name)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : %s := (← sliceCopyInto (%s) (%s) (%s) (%s))\n", tmp, lean_type_name(dst_slice_t), buf_lean, lo, hi, src_lean)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "%s := %s\n", buf_lean, tmp)
	return ""
}

@(private)
emit_unaligned_store_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> (bool, string) {
	ce := ast.unparen_expr(call.expr)
	sel, is_sel := ce.derived.(^ast.Selector_Expr)
	if !is_sel { return false, "" }
	pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
	if !pok || pid.name != "intrinsics" || sel.field.name != "unaligned_store" { return false, "" }
	if !ctx.sep_heap {
		return true, pos_err(call.pos, "intrinsics.unaligned_store is only supported in sep-heap mode")
	}
	if len(call.args) != 2 {
		return true, pos_err(call.pos, "intrinsics.unaligned_store expects 2 arguments")
	}
	elem_t, ptr_inner, cok := heap_ptr_cast_elem(ctx, pinfo, call.args[0])
	if !cok {
		return true, pos_err(call.args[0].pos, "intrinsics.unaligned_store requires a (^T)(ptr) first argument")
	}
	write_fn, wok := heap_write_fn(elem_t.kind)
	if !wok {
		return true, pos_err(call.args[0].pos, "unsupported heap store element type %v", elem_t.kind)
	}
	li, lok := locals["h"]
	if !lok || li.type.kind != .SEP_HEAP || !li.is_mut {
		return true, pos_err(call.pos, "intrinsics.unaligned_store requires a mutable SepHeap local 'h'")
	}
	ps, pt, perr := translate_expr(ctx, pinfo, locals, ptr_inner, Odin_Type{kind = .RAWPTR})
	if perr != "" { return true, perr }
	if pt.kind != .RAWPTR {
		return true, pos_err(ptr_inner.pos, "heap store pointer must have type rawptr")
	}
	vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], elem_t)
	if verr != "" { return true, verr }
	if !types_equal(elem_t, vt) {
		return true, pos_err(call.args[1].pos, "heap store value type mismatch")
	}
	tmp := next_tmp(ctx, "hst")
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : SepHeap := (← %s h (%s) (%s))\n", tmp, write_fn, ps, vs)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "h := %s\n", tmp)
	return true, ""
}

@(private)
expr_has_mut_call :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, expr: ^ast.Expr) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Call_Expr:
		callee, _, is_mut, merr := try_resolve_mut_user_call(ctx, pinfo, expr)
		if merr == "" && is_mut && !callee.is_void {
			return true
		}
		for a in n.args {
			if expr_has_mut_call(ctx, pinfo, a) { return true }
		}
	case ^ast.Binary_Expr:
		return expr_has_mut_call(ctx, pinfo, n.left) || expr_has_mut_call(ctx, pinfo, n.right)
	case ^ast.Unary_Expr:
		return expr_has_mut_call(ctx, pinfo, n.expr)
	case ^ast.Type_Cast:
		return expr_has_mut_call(ctx, pinfo, n.expr)
	case ^ast.Selector_Expr:
		return expr_has_mut_call(ctx, pinfo, n.expr)
	}
	return false
}

@(private)
extract_heap_struct_addr_ptr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> (string, Odin_Type, bool) {
	e := ast.unparen_expr(expr)
	if un, is_un := e.derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
		if id, is_id := ast.unparen_expr(un.expr).derived.(^ast.Ident); is_id {
			if li, ok := locals[id.name]; ok && li.type.kind == .HEAP_STRUCT_PTR {
				return local_lean_name(locals, id.name), li.type, true
			}
		}
	}
	if id, is_id := e.derived.(^ast.Ident); is_id {
		if li, ok := locals[id.name]; ok && li.type.kind == .HEAP_STRUCT_PTR {
			return local_lean_name(locals, id.name), li.type, true
		}
	}
	return "", Odin_Type{}, false
}

@(private)
heap_arr_byte_size :: proc(t: Odin_Type) -> (int, bool) {
	if t.kind != .HEAP_ARR_PTR || t.elem == nil { return 0, false }
	if t.elem.kind == .U8 { return t.arr_len, true }
	if t.elem.kind == .U32 { return t.arr_len * 4, true }
	if t.elem.kind == .U64 { return t.arr_len * 8, true }
	return 0, false
}

@(private)
extract_heap_arr_slice_ptr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> (string, Odin_Type, bool) {
	e := ast.unparen_expr(expr)
	if sl, is_sl := e.derived.(^ast.Slice_Expr); is_sl && sl.low == nil && sl.high == nil {
		if id, is_id := ast.unparen_expr(sl.expr).derived.(^ast.Ident); is_id {
			if li, ok := locals[id.name]; ok && li.type.kind == .HEAP_ARR_PTR {
				return local_lean_name(locals, id.name), li.type, true
			}
		}
	}
	return "", Odin_Type{}, false
}

@(private)
extract_heap_arr_addr_ptr_ctx :: proc(ctx: ^Capture_Ctx, locals: ^map[string]Local_Info, expr: ^ast.Expr) -> (string, Odin_Type, bool) {
	e := ast.unparen_expr(expr)
	if un, is_un := e.derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
		inner := ast.unparen_expr(un.expr)
		if id, is_id := inner.derived.(^ast.Ident); is_id {
			if li, ok := locals[id.name]; ok && li.type.kind == .HEAP_ARR_PTR {
				return local_lean_name(locals, id.name), li.type, true
			}
		}
		if sel, is_sel := inner.derived.(^ast.Selector_Expr); is_sel {
			if sid, is_sid := ast.unparen_expr(sel.expr).derived.(^ast.Ident); is_sid {
				if li, ok := locals[sid.name]; ok && li.type.kind == .HEAP_STRUCT_PTR && !li.type.nullable {
					if sinfo, sok := find_struct_info(ctx, li.type); sok && sinfo.is_heap_struct {
						for fld in sinfo.fields {
							if fld.name == sel.field.name && is_heap_arr_type(fld.type) {
								ec := new(Odin_Type)
								ec^ = fld.type.elem^
								ft := Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = fld.type.arr_len}
								return fmt.tprintf("(%s).%s", local_lean_name(locals, sid.name), lean_ident(fld.name)), ft, true
							}
						}
					}
				}
			}
		}
	}
	if id, is_id := e.derived.(^ast.Ident); is_id {
		if li, ok := locals[id.name]; ok && li.type.kind == .HEAP_ARR_PTR {
			return local_lean_name(locals, id.name), li.type, true
		}
	}
	return "", Odin_Type{}, false
}

@(private)
extract_heap_arr_addr_ptr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> (string, Odin_Type, bool) {
	e := ast.unparen_expr(expr)
	if un, is_un := e.derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
		if id, is_id := ast.unparen_expr(un.expr).derived.(^ast.Ident); is_id {
			if li, ok := locals[id.name]; ok && li.type.kind == .HEAP_ARR_PTR {
				return local_lean_name(locals, id.name), li.type, true
			}
		}
	}
	if id, is_id := e.derived.(^ast.Ident); is_id {
		if li, ok := locals[id.name]; ok && li.type.kind == .HEAP_ARR_PTR {
			return local_lean_name(locals, id.name), li.type, true
		}
	}
	return "", Odin_Type{}, false
}

@(private)
id_is_heap_clear_or_copy :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> bool {
	ce := ast.unparen_expr(call.expr)
	name := ""
	pkg := ""
	if id, id_ok := ce.derived.(^ast.Ident); id_ok {
		name = id.name
	} else if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
		if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
			pkg = pid.name
			name = sel.field.name
		}
	}
	// copy_slice(dst[:], src[:]) on [N]u8 HEAP_ARR_PTRs, or copy_slice/copy(heap_arr[lo:hi], slice)
	if pkg == "" && (name == "copy_slice" || name == "copy") && len(call.args) == 2 {
		dp, dt, dok := extract_heap_arr_slice_ptr(locals, call.args[0])
		sp, st, sok := extract_heap_arr_slice_ptr(locals, call.args[1])
		if name == "copy_slice" && dok && sok && dt.elem != nil && st.elem != nil && dt.elem.kind == .U8 && st.elem.kind == .U8 && dt.arr_len == st.arr_len {
			tmp := next_tmp(ctx, "hst")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : SepHeap := (← copyBytes h (%s) (%s) %d)\n", tmp, dp, sp, dt.arr_len)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "h := %s\n", tmp)
			return true
		}
		if sl, is_sl := ast.unparen_expr(call.args[0]).derived.(^ast.Slice_Expr); is_sl && sl.interval.kind == .Colon {
			bs, bt, berr := translate_expr(ctx, pinfo, locals, sl.expr, Odin_Type{})
			if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
				lo := "(0 : I64)"
				if sl.low != nil {
					ls, _, lerr := translate_expr(ctx, pinfo, locals, sl.low, Odin_Type{kind = .I64})
					if lerr != "" { return false }
					lo = ls
				}
				hi := fmt.tprintf("(%d : I64)", bt.arr_len)
				if sl.high != nil {
					hs, _, herr := translate_expr(ctx, pinfo, locals, sl.high, Odin_Type{kind = .I64})
					if herr != "" { return false }
					hi = hs
				}
				ss, sst, serr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .SLICE})
				if serr == "" && sst.kind == .SLICE && sst.elem != nil && sst.elem.kind == .U8 {
					tmp := next_tmp(ctx, "hst")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : SepHeap := (← writeBytesSlice h (%s) %d (%s) (%s) (%s))\n", tmp, bs, bt.arr_len, lo, hi, ss)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "h := %s\n", tmp)
					return true
				}
			}
		}
	}
	// zero_explicit(&arr, size_of(...)) or fe_clear(&arr) or zero_explicit(&struct, size_of(...))
	if ((pkg == "" || pkg == "crypto") && name == "zero_explicit" && len(call.args) == 2) ||
	   (name == "fe_clear" && len(call.args) == 1) {
		if ptr, pt, pok := extract_heap_arr_addr_ptr_ctx(ctx, locals, call.args[0]); pok {
			if nbytes, nok := heap_arr_byte_size(pt); nok {
				tmp := next_tmp(ctx, "hst")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : SepHeap := (← zeroBytes h (%s) %d)\n", tmp, ptr, nbytes)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "h := %s\n", tmp)
				return true
			}
		}
		if sptr, st, sok := extract_heap_struct_addr_ptr(locals, call.args[0]); sok {
			if sinfo, ok := find_struct_info(ctx, st); ok && sinfo.is_heap_struct {
				base_s := sptr
				if st.nullable {
					utmp := next_tmp(ctx, "unw")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : %s := (← match %s with | some __s => .ok __s | none => .ub \"nil pointer dereference\")\n", utmp, sinfo.lean_name, sptr)
					base_s = utmp
				}
				for fld in sinfo.fields {
					nbytes, nok := heap_struct_field_byte_size(fld.type)
					if !nok { return false }
					tmp := next_tmp(ctx, "hst")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : SepHeap := (← zeroBytes h ((%s).%s) %d)\n", tmp, base_s, lean_ident(fld.name), nbytes)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "h := %s\n", tmp)
				}
				return true
			}
		}
	}
	// fe_clear_vec([]^T{&x1, &x2, ...})
	if name == "fe_clear_vec" && len(call.args) == 1 {
		if comp, cok := ast.unparen_expr(call.args[0]).derived.(^ast.Comp_Lit); cok && len(comp.elems) > 0 {
			ptrs: [dynamic]string
			sizes: [dynamic]int
			for el in comp.elems {
				ptr, pt, pok := extract_heap_arr_addr_ptr(locals, el)
				if !pok { return false }
				nbytes, nok := heap_arr_byte_size(pt)
				if !nok { return false }
				append(&ptrs, ptr)
				append(&sizes, nbytes)
			}
			for pi in 0 ..< len(ptrs) {
				tmp := next_tmp(ctx, "hst")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : SepHeap := (← zeroBytes h (%s) %d)\n", tmp, ptrs[pi], sizes[pi])
				write_indent(sb, indent)
				fmt.sbprintf(sb, "h := %s\n", tmp)
			}
			return true
		}
	}
	_ = pinfo
	return false
}

@(private)
translate_expr_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	es: ^ast.Expr_Stmt,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	e := ast.unparen_expr(es.expr)
	call, is_call := e.derived.(^ast.Call_Expr)
	if !is_call {
		return pos_err(es.pos, "unsupported expression statement (only copy() and void mutating procedure calls are supported)")
	}
	ce := ast.unparen_expr(call.expr)
	if bd, bd_ok := ce.derived.(^ast.Basic_Directive); bd_ok && bd.name == "assert" && len(call.args) >= 1 {
		ok_val, cerr := eval_when_cond(ctx, call.args[0])
		if cerr != "" { return cerr }
		if !ok_val {
			return pos_err(es.pos, "compile-time #assert evaluated to false")
		}
		return ""
	}
	if id, id_ok := ce.derived.(^ast.Ident); id_ok && (id.name == "panic" || id.name == "panic_contextless") {
		write_indent(sb, indent)
		strings.write_string(sb, "let _ ← (Result.ub \"panic\" : Result PUnit)\n")
		return ""
	}
	if id, id_ok := ce.derived.(^ast.Ident); id_ok && (id.name == "ensure" || id.name == "ensure_contextless") && len(call.args) >= 1 {
		cond_s, _, cerr := translate_expr(ctx, pinfo, locals, call.args[0], Odin_Type{kind = .BOOL})
		if cerr != "" { return cerr }
		write_indent(sb, indent)
		fmt.sbprintf(sb, "if !(%s) then do\n", cond_s)
		write_indent(sb, indent + 2)
		strings.write_string(sb, "let _ ← (Result.ub \"ensure failed\" : Result PUnit)\n")
		return ""
	}
	if ctx.sep_heap && id_is_heap_clear_or_copy(ctx, pinfo, locals, call, indent, sb) {
		return ""
	}
	if id, id_ok := ce.derived.(^ast.Ident); id_ok && id.name == "copy" {
		return translate_copy_call(ctx, pinfo, locals, call, indent, sb)
	}
	// Stage 24/25: pure value-mode `append(target, ...)` on local/[dynamic]T ptr/struct-field dynamic arrays
	if !ctx.sep_heap {
		if id, id_ok := ce.derived.(^ast.Ident); id_ok && id.name == "append" {
			if len(call.args) < 2 {
				return pos_err(call.pos, "append requires at least 2 arguments (fail-closed)")
			}
			Append_Target_Kind :: enum { LOCAL_DYN, LOCAL_STRUCT_FIELD, PTR_DYN, PTR_STRUCT_FIELD }
			tkind: Append_Target_Kind
			var_lean := ""
			fld_lean := ""
			sinfo: Struct_Info
			elem_t: Odin_Type
			arg0_u := ast.unparen_expr(call.args[0])
			if uarg, uok := arg0_u.derived.(^ast.Unary_Expr); uok && uarg.op.kind == .And {
				target_u := ast.unparen_expr(uarg.expr)
				if vid, vid_ok := target_u.derived.(^ast.Ident); vid_ok {
					li, lok := locals[vid.name]
					if !lok || !li.is_mut || is_proc_param(pinfo, vid.name) || li.type.kind != .SLICE || !li.type.is_dyn || li.type.elem == nil {
						return pos_err(call.args[0].pos, "append target '%s' must be a mutable local [dynamic]T variable", vid.name)
					}
					tkind = .LOCAL_DYN
					var_lean = local_lean_name(locals, vid.name)
					elem_t = li.type.elem^
				} else if sel, sel_ok := target_u.derived.(^ast.Selector_Expr); sel_ok {
					sid, sid_ok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
					if !sid_ok {
						return pos_err(call.args[0].pos, "append struct target must be &local.field or &ptr.field (fail-closed)")
					}
					li, lok := locals[sid.name]
					struct_t := Odin_Type{}
					if lok && li.is_mut && !is_proc_param(pinfo, sid.name) && li.type.kind == .STRUCT {
						tkind = .LOCAL_STRUCT_FIELD
						struct_t = li.type
					} else if lok && li.is_mut && li.type.kind == .PTR && li.type.elem != nil && li.type.elem.kind == .STRUCT {
						tkind = .PTR_STRUCT_FIELD
						struct_t = li.type.elem^
					} else {
						return pos_err(call.args[0].pos, "append struct target '%s' must be a mutable local struct or struct pointer", sid.name)
					}
					si, sok := find_struct_info(ctx, struct_t)
					if !sok {
						return pos_err(call.args[0].pos, "missing struct info for append target '%s'", sid.name)
					}
					sinfo = si^
					fld_t := Odin_Type{}
					found := false
					for f in sinfo.fields {
						if f.name == sel.field.name { fld_t = f.type; found = true; break }
					}
					if !found || fld_t.kind != .SLICE || !fld_t.readonly_dyn || fld_t.elem == nil {
						return pos_err(call.args[0].pos, "append field '%s.%s' must be a [dynamic]T struct field", sid.name, sel.field.name)
					}
					var_lean = local_lean_name(locals, sid.name)
					fld_lean = lean_ident(sel.field.name)
					elem_t = fld_t.elem^
				} else {
					return pos_err(call.args[0].pos, "unsupported append target (only &local, &local.field, ptr, or &ptr.field supported)")
				}
			} else if pid, pid_ok := arg0_u.derived.(^ast.Ident); pid_ok {
				li, lok := locals[pid.name]
				if !lok || !li.is_mut || li.type.kind != .PTR || li.type.elem == nil || li.type.elem.kind != .SLICE || !li.type.elem.is_dyn || li.type.elem.elem == nil {
					return pos_err(call.args[0].pos, "append pointer target '%s' must be a mutable ^[dynamic]T pointer", pid.name)
				}
				tkind = .PTR_DYN
				var_lean = local_lean_name(locals, pid.name)
				elem_t = li.type.elem.elem^
			} else {
				return pos_err(call.args[0].pos, "append first argument must be &target or ^[dynamic]T pointer (fail-closed)")
			}

			// Check for spread `..slice` (strictly 2-arg form only, non-nullable matching slice)
			extract_spread_expr :: proc(a: ^ast.Expr) -> (^ast.Expr, bool) {
				ua := ast.unparen_expr(a)
				if ell, is_ell := ua.derived.(^ast.Ellipsis); is_ell && ell.expr != nil {
					return ell.expr, true
				}
				if vu, vu_ok := ua.derived.(^ast.Unary_Expr); vu_ok && vu.op.kind == .Ellipsis && vu.expr != nil {
					return vu.expr, true
				}
				return nil, false
			}
			has_spread := call.ellipsis.kind != .Invalid
			if !has_spread {
				for a in call.args[1:] {
					if _, sok := extract_spread_expr(a); sok {
						has_spread = true
						break
					}
				}
			}
			if has_spread {
				if len(call.args) != 2 {
					return pos_err(call.pos, "append spread '..slice' only supports 2-argument form (fail-closed)")
				}
				spread_inner := call.args[1]
				if si, sok := extract_spread_expr(call.args[1]); sok {
					spread_inner = si
				}
				elem_copy := new(Odin_Type)
				elem_copy^ = elem_t
				exp_slice := Odin_Type{kind = .SLICE, elem = elem_copy}
				vs, vt, verr := translate_expr(ctx, pinfo, locals, spread_inner, exp_slice)
				if verr != "" { return verr }
				if vt.kind != .SLICE || vt.nullable || vt.elem == nil || !types_equal(vt.elem^, elem_t) {
					return pos_err(call.args[1].pos, "append spread '..slice' requires a non-nullable slice with matching element type (fail-closed)")
				}
				switch tkind {
				case .LOCAL_DYN:
					write_indent(sb, indent)
					fmt.sbprintf(sb, "%s := ((%s) ++ (%s))\n", var_lean, var_lean, vs)
				case .LOCAL_STRUCT_FIELD:
					write_indent(sb, indent)
					fmt.sbprintf(sb, "%s := (%c %s with %s := (((%s).%s) ++ (%s)) } : %s)\n", var_lean, '{', var_lean, fld_lean, var_lean, fld_lean, vs, sinfo.lean_name)
				case .PTR_DYN:
					vtmp := next_tmp(ctx, "appv")
					dtmp := next_tmp(ctx, "appd")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : %s := (%s)\n", vtmp, lean_type_name(exp_slice), vs)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, lean_type_name(exp_slice), var_lean)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "%s := (some (((%s) ++ (%s))))\n", var_lean, dtmp, vtmp)
				case .PTR_STRUCT_FIELD:
					vtmp := next_tmp(ctx, "appv")
					dtmp := next_tmp(ctx, "appd")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : %s := (%s)\n", vtmp, lean_type_name(exp_slice), vs)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, sinfo.lean_name, var_lean)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "%s := (some ((%c %s with %s := (((%s).%s) ++ (%s)) } : %s)))\n", var_lean, '{', dtmp, fld_lean, dtmp, fld_lean, vtmp, sinfo.lean_name)
				}
				return ""
			}

			// Single- or multi-element append: translate all element arguments left-to-right
			val_strs := make([dynamic]string, 0, len(call.args) - 1)
			for a in call.args[1:] {
				vs, vt, verr := translate_expr(ctx, pinfo, locals, a, elem_t)
				if verr != "" { return verr }
				if !types_equal(vt, elem_t) {
					return pos_err(a.pos, "append element type mismatch")
				}
				append(&val_strs, vs)
			}
			// Preserve exact Stage 24 emission for 2-arg local forms (0-byte capture diff)
			if len(val_strs) == 1 && tkind == .LOCAL_DYN {
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := (%s).push (%s)\n", var_lean, var_lean, val_strs[0])
				return ""
			}
			if len(val_strs) == 1 && tkind == .LOCAL_STRUCT_FIELD {
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := (%c %s with %s := ((%s).%s).push (%s) } : %s)\n", var_lean, '{', var_lean, fld_lean, var_lean, fld_lean, val_strs[0], sinfo.lean_name)
				return ""
			}
			// Bind all element arguments left-to-right before mutating/dereferencing target
			el_lean_t := lean_type_name(elem_t)
			val_tmps := make([dynamic]string, 0, len(val_strs))
			for vs in val_strs {
				vt := next_tmp(ctx, "appv")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := (%s)\n", vt, el_lean_t, vs)
				append(&val_tmps, vt)
			}
			chain_pushes :: proc(base: string, tmps: []string) -> string {
				cur := base
				for t in tmps {
					cur = fmt.tprintf("(%s).push (%s)", cur, t)
				}
				return cur
			}
			switch tkind {
			case .LOCAL_DYN:
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := %s\n", var_lean, chain_pushes(var_lean, val_tmps[:]))
			case .LOCAL_STRUCT_FIELD:
				base := fmt.tprintf("(%s).%s", var_lean, fld_lean)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := (%c %s with %s := %s } : %s)\n", var_lean, '{', var_lean, fld_lean, chain_pushes(base, val_tmps[:]), sinfo.lean_name)
			case .PTR_DYN:
				elem_copy := new(Odin_Type)
				elem_copy^ = elem_t
				slice_lean_t := lean_type_name(Odin_Type{kind = .SLICE, elem = elem_copy})
				dtmp := next_tmp(ctx, "appd")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, slice_lean_t, var_lean)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := (some (%s))\n", var_lean, chain_pushes(dtmp, val_tmps[:]))
			case .PTR_STRUCT_FIELD:
				dtmp := next_tmp(ctx, "appd")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, sinfo.lean_name, var_lean)
				base := fmt.tprintf("(%s).%s", dtmp, fld_lean)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := (some ((%c %s with %s := %s } : %s)))\n", var_lean, '{', dtmp, fld_lean, chain_pushes(base, val_tmps[:]), sinfo.lean_name)
			}
			return ""
		}
	}
	// strings.write_byte / strings.write_string / strings.write_bytes / strings.write_i64
	if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok && len(call.args) == 2 {
		if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && pid.name == "strings" &&
		   (sel.field.name == "write_byte" || sel.field.name == "write_string" || sel.field.name == "write_bytes" || sel.field.name == "write_i64") {
			b_name := ""
			b_is_ptr := false
			arg0_u := ast.unparen_expr(call.args[0])
			if uarg, uok := arg0_u.derived.(^ast.Unary_Expr); uok && uarg.op.kind == .And {
				bid, bid_ok := ast.unparen_expr(uarg.expr).derived.(^ast.Ident)
				if !bid_ok {
					return pos_err(call.args[0].pos, "strings.%s first argument must be &ident or builder pointer", sel.field.name)
				}
				li, lok := locals[bid.name]
				if !lok || !li.is_mut || li.type.kind != .STRING_BUILDER {
					return pos_err(call.args[0].pos, "strings.%s target '%s' must be a mutable strings.Builder local", sel.field.name, bid.name)
				}
				b_name = bid.name
			} else if bid, bid_ok := arg0_u.derived.(^ast.Ident); bid_ok {
				li, lok := locals[bid.name]
				if !lok || !li.is_mut || li.type.kind != .PTR || li.type.elem == nil || li.type.elem.kind != .STRING_BUILDER {
					return pos_err(call.args[0].pos, "strings.%s target '%s' must be a mutable ^strings.Builder pointer", sel.field.name, bid.name)
				}
				b_name = bid.name
				b_is_ptr = true
			} else {
				return pos_err(call.args[0].pos, "strings.%s first argument must be &builder or ^strings.Builder", sel.field.name)
			}
			bl := local_lean_name(locals, b_name)
			emit_sb_update :: proc(ctx: ^Capture_Ctx, sb: ^strings.Builder, indent: int, bl: string, is_ptr: bool, suffix_op: string) {
				if is_ptr {
					dtmp := next_tmp(ctx, "sb")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : OdinString := (← derefMut (%s))\n", dtmp, bl)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "%s := (some (%s%s))\n", bl, dtmp, suffix_op)
				} else {
					write_indent(sb, indent)
					fmt.sbprintf(sb, "%s := %s%s\n", bl, bl, suffix_op)
				}
			}
			if sel.field.name == "write_byte" {
				vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .U8})
				if verr != "" { return verr }
				if vt.kind != .U8 {
					return pos_err(call.args[1].pos, "strings.write_byte value must have type u8")
				}
				emit_sb_update(ctx, sb, indent, bl, b_is_ptr, fmt.tprintf(".push (%s)", vs))
				return ""
			}
			if sel.field.name == "write_i64" {
				vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .I64})
				if verr != "" { return verr }
				if vt.kind != .I64 {
					return pos_err(call.args[1].pos, "strings.write_i64 value must have type i64/int")
				}
				emit_sb_update(ctx, sb, indent, bl, b_is_ptr, fmt.tprintf(" ++ (odinFormatI64 (%s))", vs))
				return ""
			}
			if sel.field.name == "write_bytes" {
				u8_elem := new(Odin_Type)
				u8_elem^ = Odin_Type{kind = .U8}
				vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .SLICE, elem = u8_elem})
				if verr != "" { return verr }
				if !is_slice_u8_or_string(vt) {
					return pos_err(call.args[1].pos, "strings.write_bytes value must have type []u8")
				}
				emit_sb_update(ctx, sb, indent, bl, b_is_ptr, fmt.tprintf(" ++ (%s)", vs))
				return ""
			}
			vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .STRING})
			if verr != "" { return verr }
			if vt.kind != .STRING {
				return pos_err(call.args[1].pos, "strings.write_string value must have type string")
			}
			emit_sb_update(ctx, sb, indent, bl, b_is_ptr, fmt.tprintf(" ++ (%s)", vs))
			return ""
		}
	}
	// endian.unchecked_put_u64le / endian.unchecked_put_u32le
	if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok && len(call.args) == 2 {
		if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && pid.name == "endian" &&
		   (sel.field.name == "unchecked_put_u64le" || sel.field.name == "unchecked_put_u32le") {
			is_u64 := sel.field.name == "unchecked_put_u64le"
			val_t := Odin_Type{kind = is_u64 ? .U64 : .U32}
			nbytes := is_u64 ? 8 : 4
			vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], val_t)
			if verr != "" { return verr }
			if vt.kind != val_t.kind {
				return pos_err(call.args[1].pos, "endian.%s value type mismatch", sel.field.name)
			}
			dst_u := ast.unparen_expr(call.args[0])
			if sl, is_sl := dst_u.derived.(^ast.Slice_Expr); is_sl && sl.interval.kind == .Colon {
				if sl.high != nil {
					lo_c := 0
					if sl.low != nil {
						v, ok := eval_const_len(ctx, pinfo.pkg, sl.low)
						if !ok {
							return pos_err(sl.pos, "unsupported non-constant slice bounds in endian.%s", sel.field.name)
						}
						lo_c = v
					}
					hi_c, hok := eval_const_len(ctx, pinfo.pkg, sl.high)
					if !hok || hi_c < lo_c || hi_c - lo_c != nbytes {
						return pos_err(sl.pos, "unsupported or out-of-bounds slice high bound in endian.%s", sel.field.name)
					}
				}
				lo := "(0 : I64)"
				if sl.low != nil {
					ls, _, lerr := translate_expr(ctx, pinfo, locals, sl.low, Odin_Type{kind = .I64})
					if lerr != "" { return lerr }
					lo = ls
				}
				// Case 1: HEAP_ARR_PTR [N]u8
				if ctx.sep_heap {
					bs, bt, berr := translate_expr(ctx, pinfo, locals, sl.expr, Odin_Type{})
					if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
						wfn := is_u64 ? "writeU64LE" : "writeU32LE"
						ltmp := next_tmp(ctx, "off")
						ptmp := next_tmp(ctx, "ptr")
						htmp := next_tmp(ctx, "hst")
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : I64 := %s\n", ltmp, lo)
						write_indent(sb, indent)
						fmt.sbprintf(sb, "if (%s < (0 : I64) || (%s + (%d : I64)) > (%d : I64)) then do\n", ltmp, ltmp, nbytes, bt.arr_len)
						write_indent(sb, indent + 2)
						strings.write_string(sb, "let _ ← (Result.ub \"unchecked_put out of bounds\" : Result PUnit)\n")
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : Ptr := (← ptrAdd (%s) (%s))\n", ptmp, bs, ltmp)
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : SepHeap := (← %s h (%s) (%s))\n", htmp, wfn, ptmp, vs)
						write_indent(sb, indent)
						fmt.sbprintf(sb, "h := %s\n", htmp)
						return ""
					}
				}
				// Case 2: mutable OdinSlice U8
				if sid, is_sid := ast.unparen_expr(sl.expr).derived.(^ast.Ident); is_sid {
					if li, lok := locals[sid.name]; lok && li.is_mut && li.type.kind == .SLICE && li.type.elem != nil && li.type.elem.kind == .U8 {
						sfn := is_u64 ? "sliceStoreU64LE" : "sliceStoreU32LE"
						off_expr := lo
						if sid.name == pinfo.mut_param_name && pinfo.mut_slice_off_var != "" {
							off_expr = fmt.tprintf("(%s + %s)", pinfo.mut_slice_off_var, lo)
						}
						stmp := next_tmp(ctx, "sst")
						sl_name := local_lean_name(locals, sid.name)
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : (OdinSlice U8) := (← %s (%s) (%s) (%s))\n", stmp, sfn, sl_name, off_expr, vs)
						write_indent(sb, indent)
						fmt.sbprintf(sb, "%s := %s\n", sl_name, stmp)
						return ""
					}
				}
			}
			return pos_err(es.pos, "unsupported endian.%s destination", sel.field.name)
		}
	}
	if handled, herr := emit_unaligned_store_stmt(ctx, pinfo, locals, call, indent, sb); handled {
		return herr
	}
	if cid, cid_ok := ast.unparen_expr(call.expr).derived.(^ast.Ident); cid_ok {
		if lproc, lpok := pinfo.local_procs[cid.name]; lpok {
			return emit_local_void_proc_inline(ctx, pinfo, locals, cid.name, lproc, call, indent, sb)
		}
	}
	callee, mcall, is_mut, merr := try_resolve_mut_user_call(ctx, pinfo, es.expr)
	if merr != "" { return merr }
	if is_mut && callee.is_void && (callee.mut_param_name != "" || callee.mutates_heap) {
		if verr := verify_mono_call_args(ctx, pinfo, callee, mcall.args, mcall.pos); verr != "" {
			return verr
		}
		arg_strs: [dynamic]string
		ri := 0
		for orig_idx in 0 ..< len(mcall.args) {
			if is_mono_param_idx(callee, orig_idx) || is_erased_alloc_param_idx(callee, orig_idx) { continue }
			pt := callee.params[ri].type
			if !ctx.sep_heap && pt.kind == .PTR && pt.elem != nil {
				if local_nm, is_addr := extract_addr_of_mut_local(locals, mcall.args[orig_idx], pt); is_addr {
					append(&arg_strs, fmt.tprintf("(some %s)", local_lean_name(locals, local_nm)))
					ri += 1
					continue
				}
			}
			hs, ht, herr := hoist_mut_expr(ctx, pinfo, locals, mcall.args[orig_idx], pt, indent, sb)
			if herr != "" { return herr }
			if pt.kind == .HEAP_STRUCT_PTR && pt.nullable && ht.kind == .HEAP_STRUCT_PTR && !ht.nullable {
				hs = fmt.tprintf("(some %s)", hs)
			}
			append(&arg_strs, hs)
			ri += 1
		}
		for ri < len(callee.params) {
			if callee.params[ri].default_nil {
				append(&arg_strs, fmt.tprintf("(none : %s)", lean_type_name(callee.params[ri].type)))
			} else if callee.params[ri].default_expr != nil {
				ds, _, dok := resolve_default_param_expr(ctx, callee.pkg, callee.params[ri].default_expr)
				if !dok {
					return pos_err(mcall.pos, "failed to resolve default argument in call to '%s'", callee.odin_name)
				}
				append(&arg_strs, ds)
			} else {
				return pos_err(mcall.pos, "missing required argument in call to '%s'", callee.odin_name)
			}
			ri += 1
		}
		prefix := "mupd"
		if callee.mutates_heap { prefix = "hupd" }
		_, uerr := emit_mut_user_call(ctx, pinfo, locals, callee, mcall, indent, sb, prefix, arg_strs[:])
		return uerr
	}
	return pos_err(es.pos, "unsupported expression statement call (only copy() and void mutating procedure calls are supported)")
}

@(private)
translate_local_decl :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	vd: ^ast.Value_Decl,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if !vd.is_mutable {
		if len(vd.names) == 1 && len(vd.values) == 1 {
			if id, id_ok := vd.names[0].derived.(^ast.Ident); id_ok && id.name != "_" {
				if _, shadowed := locals[id.name]; shadowed {
					return pos_err(vd.names[0].pos, "local constant '%s' shadows a local variable (unsupported)", id.name)
				}
				if _, shadowed_lp := pinfo.local_procs[id.name]; shadowed_lp {
					return pos_err(vd.names[0].pos, "duplicate local procedure '%s'", id.name)
				}
				if _, shadowed_lpp := pinfo.local_pure_procs[id.name]; shadowed_lpp {
					return pos_err(vd.names[0].pos, "duplicate local procedure '%s'", id.name)
				}
				if plit, is_plit := ast.unparen_expr(vd.values[0]).derived.(^ast.Proc_Lit); is_plit {
					if vd.type != nil {
						return pos_err(vd.pos, "explicitly typed local procedure declaration is unsupported")
					}
					if plit.body == nil {
						return pos_err(vd.pos, "local procedure missing body")
					}
					if plit.type != nil && plit.type.results != nil && len(plit.type.results.list) > 0 {
						return resolve_local_pure_proc(ctx, pinfo, id.name, plit, vd.pos)
					}
					pinfo.local_procs[id.name] = plit
					return ""
				}
				if rhs_id, rid_ok := ast.unparen_expr(vd.values[0]).derived.(^ast.Ident); rid_ok {
					rkey := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = rhs_id.name})
					if rci, rcok := ctx.consts[rkey]; rcok {
						cinfo := new(Const_Info)
						cinfo^ = rci^
						cinfo.odin_name = id.name
						cinfo.lean_name = id.name
						if vd.type != nil {
							vt, verr := resolve_type_expr(ctx, pinfo.pkg, vd.type)
							if verr != "" { return verr }
							cinfo.type = vt
						}
						ctx.consts[Sym_Key{pkg = pinfo.pkg, name = id.name}] = cinfo
						return ""
					}
				}
				if _, sok := eval_const_string_bytes(ctx, pinfo.pkg, vd.values[0]); sok {
					cinfo := new(Const_Info)
					cinfo^ = Const_Info{
						pkg       = pinfo.pkg,
						odin_name = id.name,
						lean_name = id.name,
						type      = Odin_Type{kind = .STRING},
						is_string = true,
						expr      = vd.values[0],
					}
					ctx.consts[Sym_Key{pkg = pinfo.pkg, name = id.name}] = cinfo
					return ""
				}
				ct, uv, iv, hu, hi, cok := parse_const_int_expr(vd.values[0])
				if cok {
					if vd.type != nil {
						vt, verr := resolve_type_expr(ctx, pinfo.pkg, vd.type)
						if verr != "" { return verr }
						ct = vt
					}
					cinfo := new(Const_Info)
					cinfo^ = Const_Info{
						pkg       = pinfo.pkg,
						odin_name = id.name,
						lean_name = id.name,
						type      = ct,
						val_u64   = uv,
						has_u64   = hu,
						val_i64   = iv,
						has_i64   = hi,
						expr      = vd.values[0],
					}
					ctx.consts[Sym_Key{pkg = pinfo.pkg, name = id.name}] = cinfo
					return ""
				}
			}
		}
		return pos_err(vd.pos, "local constant declarations inside procs are unsupported")
	}
	explicit_t := Odin_Type{}
	if vd.type != nil {
		t, err := resolve_type_expr(ctx, pinfo.pkg, vd.type)
		if err != "" { return err }
		explicit_t = t
	}
	for nm in vd.names {
		if id, id_ok := nm.derived.(^ast.Ident); id_ok {
			if id.name == "h" {
				if li, lok := locals["h"]; lok && li.type.kind == .SEP_HEAP {
					return pos_err(nm.pos, "local named 'h' shadows the SepHeap parameter")
				}
			}
			if _, is_lp := pinfo.local_procs[id.name]; is_lp {
				return pos_err(nm.pos, "local variable '%s' shadows a local procedure", id.name)
			}
			if _, is_lpp := pinfo.local_pure_procs[id.name]; is_lpp {
				return pos_err(nm.pos, "local variable '%s' shadows a local procedure", id.name)
			}
		}
	}

	// Stack-allocated local fixed array(s) under sep-heap:
	//   `tmp1: [32]byte = ---`, `x1, x2: Tight_Field_Element = ---, ---`, `tmp1: Tight_Field_Element`
	if ctx.sep_heap && is_stack_arr_decl(explicit_t, vd.values) {
		all_undef := len(vd.values) == 0
		if !all_undef && len(vd.values) == len(vd.names) {
			all_undef = true
			for v in vd.values {
				if _, is_u := ast.unparen_expr(v).derived.(^ast.Undef); !is_u {
					all_undef = false
					break
				}
			}
		}
		if all_undef {
			elem_bytes := 1
			if explicit_t.elem.kind == .U64 { elem_bytes = 8 } else if explicit_t.elem.kind == .U32 { elem_bytes = 4 }
			total_bytes := explicit_t.arr_len * elem_bytes
			for nm in vd.names {
				id, id_ok := nm.derived.(^ast.Ident)
				if !id_ok || id.name == "_" { return pos_err(nm.pos, "unsupported stack array variable name") }
				slot := pinfo.stack_slots
				pinfo.stack_slots += 1
				if pinfo.cur_guard != "" {
					pinfo.slot_guards[slot] = pinfo.cur_guard
				}
				atmp := next_tmp(ctx, "alloc")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : SepHeap := (← allocBlock h (stackBase + %d) %d)\n", atmp, slot, total_bytes)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "h := %s\n", atmp)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : Ptr := %c alloc := stackBase + %d, offset := (0 : I64) }\n", lean_ident(id.name), '{', slot)
				ec := new(Odin_Type)
				ec^ = explicit_t.elem^
				locals[id.name] = Local_Info{type = Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = explicit_t.arr_len}, is_mut = false}
			}
			return ""
		}
	}

	// Stack-allocated local heap struct(s) under sep-heap: `tmp: Group_Element = ---`
	if ctx.sep_heap {
		if sinfo, is_hs := is_heap_struct_type(ctx, explicit_t); is_hs {
			all_undef := len(vd.values) == 0
			if !all_undef && len(vd.values) == len(vd.names) {
				all_undef = true
				for v in vd.values {
					if _, is_u := ast.unparen_expr(v).derived.(^ast.Undef); !is_u {
						all_undef = false
						break
					}
				}
			}
			if all_undef {
				for nm in vd.names {
					id, id_ok := nm.derived.(^ast.Ident)
					if !id_ok || id.name == "_" { return pos_err(nm.pos, "unsupported stack struct variable name") }
					fparts := make([]string, len(sinfo.fields))
					for fld, fi in sinfo.fields {
						total_bytes, bok := heap_struct_field_byte_size(fld.type)
						if !bok { return pos_err(nm.pos, "unsupported heap struct field type in '%s'", sinfo.odin_name) }
						slot := pinfo.stack_slots
						pinfo.stack_slots += 1
						if pinfo.cur_guard != "" {
							pinfo.slot_guards[slot] = pinfo.cur_guard
						}
						atmp := next_tmp(ctx, "alloc")
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : SepHeap := (← allocBlock h (stackBase + %d) %d)\n", atmp, slot, total_bytes)
						write_indent(sb, indent)
						fmt.sbprintf(sb, "h := %s\n", atmp)
						fparts[fi] = fmt.tprintf("%s := %c alloc := stackBase + %d, offset := (0 : I64) }", lean_ident(fld.name), '{', slot)
					}
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : %s := %c %s }\n", lean_ident(id.name), sinfo.lean_name, '{', strings.join(fparts, ", "))
					locals[id.name] = Local_Info{type = Odin_Type{kind = .HEAP_STRUCT_PTR, name = sinfo.lean_name, pkg = sinfo.pkg}, is_mut = false}
				}
				return ""
			}
		}
	}

	// Zero-initialized variable(s): `ord: int`
	if len(vd.values) == 0 {
		if explicit_t.kind == .INVALID {
			return pos_err(vd.pos, "local declaration without value requires explicit type")
		}
		if type_contains_f64(ctx, explicit_t) { pinfo.uses_f64 = true }
		for nm in vd.names {
			id, id_ok := nm.derived.(^ast.Ident)
			if !id_ok { return pos_err(nm.pos, "unsupported variable name") }
			ln := alloc_mut_local_lean_name(ctx, pinfo, locals, id.name)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let mut %s : %s := %s\n", ln, lean_type_name(explicit_t), zero_value_lean(explicit_t))
			locals[id.name] = Local_Info{type = explicit_t, is_mut = true, lean_name = ln}
		}
		return ""
	}

	// Multi-return destructuring: `res, over := intrinsics.overflow_mul(a, b)`
	if len(vd.names) > 1 && len(vd.values) == 1 {
		rhs_lean := ""
		rhs_t := Odin_Type{}
		mcallee, mcall, mis_mut, merr := try_resolve_mut_user_call(ctx, pinfo, vd.values[0])
		if merr != "" { return merr }
		handled_fi := false
		if len(vd.names) == 2 {
			if fi_s, fi_t, fi_ok, fi_err := try_emit_fields_iterator(ctx, locals, vd.values[0], indent, sb); fi_ok {
				if fi_err != "" { return fi_err }
				rhs_lean = fi_s
				rhs_t = fi_t
				handled_fi = true
			}
		}
		if handled_fi {
			// already emitted above
		} else if mis_mut && !mcallee.is_void && (mcallee.mut_param_name != "" || mcallee.mutates_heap) {
			mut_tmp, uerr := emit_mut_user_call(ctx, pinfo, locals, mcallee, mcall, indent, sb, "mcall", nil)
			if uerr != "" { return uerr }
			rhs_lean = fmt.tprintf("%s.1", mut_tmp)
			rhs_t = mcallee.orig_ret_type
		} else {
			rl, rt, rerr := translate_expr(ctx, pinfo, locals, vd.values[0], Odin_Type{})
			if rerr != "" { return rerr }
			rhs_lean = rl
			rhs_t = rt
		}
		if rhs_t.kind != .TUPLE || len(rhs_t.elems) != len(vd.names) {
			return pos_err(vd.pos, "multi-value declaration arity mismatch")
		}
		tup_tmp := next_tmp(ctx, "tup")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s := %s\n", tup_tmp, rhs_lean)
		for nm, i in vd.names {
			id, id_ok := nm.derived.(^ast.Ident)
			if !id_ok { return pos_err(nm.pos, "unsupported variable name") }
			et := rhs_t.elems[i]
			if id.name != "_" {
				proj := tuple_proj_str(tup_tmp, i, len(vd.names))
				ln := alloc_mut_local_lean_name(ctx, pinfo, locals, id.name)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let mut %s : %s := %s\n", ln, lean_type_name(et), proj)
				locals[id.name] = Local_Info{type = et, is_mut = true, lean_name = ln}
			}
		}
		return ""
	}

	if len(vd.names) != len(vd.values) {
		return pos_err(vd.pos, "local declaration name/value count mismatch")
	}

	if handled, lerr := try_translate_local_enum_table_decl(ctx, pinfo, locals, vd, indent, sb); handled {
		return lerr
	}

	tmps := make([]string, len(vd.names))
	types := make([]Odin_Type, len(vd.names))
	for i in 0 ..< len(vd.names) {
		rhs_lean := ""
		rhs_t := Odin_Type{}
		mcallee, mcall, mis_mut, merr := try_resolve_mut_user_call(ctx, pinfo, vd.values[i])
		if merr != "" { return merr }
		if mis_mut && !mcallee.is_void && (mcallee.mut_param_name != "" || mcallee.mutates_heap) {
			mut_tmp, uerr := emit_mut_user_call(ctx, pinfo, locals, mcallee, mcall, indent, sb, "mcall", nil)
			if uerr != "" { return uerr }
			rhs_lean = fmt.tprintf("%s.1", mut_tmp)
			rhs_t = mcallee.orig_ret_type
		} else {
			expected := explicit_t
			if expected.kind == .INVALID {
				if inferred, ok := infer_expr_type(ctx, pinfo, locals, vd.values[i]); ok {
					expected = inferred
				}
			}
			rl, rt, rerr := hoist_mut_expr(ctx, pinfo, locals, vd.values[i], expected, indent, sb)
			if rerr != "" { return rerr }
			rhs_lean = rl
			rhs_t = rt
		}
		if explicit_t.kind != .INVALID && !types_equal(explicit_t, rhs_t) {
			return pos_err(vd.values[i].pos, "type mismatch in local variable initialization")
		}
		if type_contains_f64(ctx, rhs_t) { pinfo.uses_f64 = true }
		tmps[i] = next_tmp(ctx, "init")
		types[i] = rhs_t
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := %s\n", tmps[i], lean_type_name(rhs_t), rhs_lean)
	}
	for nm, i in vd.names {
		id, id_ok := nm.derived.(^ast.Ident)
		if !id_ok { return pos_err(nm.pos, "unsupported variable name") }
		if id.name != "_" {
			// Skip shadowing `mut_param := mut_param` so mutations still update the returned mut param.
			if id.name == pinfo.mut_param_name {
				if vid, vok := ast.unparen_expr(vd.values[i]).derived.(^ast.Ident); vok && vid.name == id.name {
					continue
				}
			}
			ln := alloc_mut_local_lean_name(ctx, pinfo, locals, id.name)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let mut %s : %s := %s\n", ln, lean_type_name(types[i]), tmps[i])
			locals[id.name] = Local_Info{type = types[i], is_mut = true, lean_name = ln}
		}
	}
	return ""
}

Place_Kind :: enum {
	DEREF,
	FIELD,
	INDEX,
}

Place_Frame :: struct {
	kind:       Place_Kind,
	field:      string,
	index_expr: ^ast.Expr,
}

@(private)
unwrap_place :: proc(expr: ^ast.Expr) -> (root_name: string, frames: []Place_Frame, ok: bool) {
	rev: [dynamic]Place_Frame
	cur := ast.unparen_expr(expr)
	for cur != nil {
		#partial switch n in cur.derived {
		case ^ast.Ident:
			ordered := make([]Place_Frame, len(rev))
			for i in 0 ..< len(rev) {
				ordered[i] = rev[len(rev) - 1 - i]
			}
			return n.name, ordered, true
		case ^ast.Deref_Expr:
			append(&rev, Place_Frame{kind = .DEREF})
			cur = ast.unparen_expr(n.expr)
		case ^ast.Selector_Expr:
			append(&rev, Place_Frame{kind = .FIELD, field = n.field.name})
			cur = ast.unparen_expr(n.expr)
		case ^ast.Index_Expr:
			append(&rev, Place_Frame{kind = .INDEX, index_expr = n.index})
			cur = ast.unparen_expr(n.expr)
		case:
			return "", nil, false
		}
	}
	return "", nil, false
}

@(private)
compound_assign_op_str :: proc(kind: tokenizer.Token_Kind) -> (string, bool) {
	#partial switch kind {
	case .Add_Eq: return "+", true
	case .Sub_Eq: return "-", true
	case .Mul_Eq: return "*", true
	case .Or_Eq:  return "|||", true
	case .And_Eq: return "&&&", true
	case .Xor_Eq: return "^^^", true
	}
	return "", false
}

@(private)
update_place_frames :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	cur_expr: string,
	cur_t: Odin_Type,
	frames: []Place_Frame,
	op: tokenizer.Token_Kind,
	rhs_val: string,
	indent: int,
	pos: tokenizer.Pos,
	sb: ^strings.Builder,
) -> (string, string) {
	if cur_t.readonly_dyn {
		return "", pos_err(pos, "cannot mutate read-only [dynamic] field")
	}
	if len(frames) == 0 {
		if cur_t.kind == .OPAQUE {
			return "", pos_err(pos, "cannot assign opaque map/dynamic-array field")
		}
		if op == .Eq {
			return rhs_val, ""
		}
		if op == .Shl_Eq || op == .Shr_Eq {
			shift_s, serr := emit_shift_op(cur_t, op == .Shl_Eq, cur_expr, rhs_val, pos)
			if serr != "" { return "", serr }
			upd := next_tmp(ctx, "upd")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := %s\n", upd, lean_type_name(cur_t), shift_s)
			return upd, ""
		}
		op_s, op_ok := compound_assign_op_str(op)
		if !op_ok {
			return "", pos_err(pos, "unsupported compound assignment operator")
		}
		upd := next_tmp(ctx, "upd")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (%s %s %s)\n", upd, lean_type_name(cur_t), cur_expr, op_s, rhs_val)
		return upd, ""
	}

	fr := frames[0]
	if cur_t.kind == .PTR && fr.kind != .DEREF {
		if cur_t.elem == nil {
			return "", pos_err(pos, "invalid pointer element type")
		}
		dtmp := next_tmp(ctx, "deref")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, lean_type_name(cur_t.elem^), cur_expr)
		inner_new, err := update_place_frames(ctx, pinfo, locals, dtmp, cur_t.elem^, frames, op, rhs_val, indent, pos, sb)
		if err != "" { return "", err }
		return fmt.tprintf("(some (%s))", inner_new), ""
	}

	switch fr.kind {
	case .DEREF:
		if cur_t.kind != .PTR || cur_t.elem == nil {
			return "", pos_err(pos, "dereference assignment on non-pointer type")
		}
		dtmp := next_tmp(ctx, "deref")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, lean_type_name(cur_t.elem^), cur_expr)
		inner_new, err := update_place_frames(ctx, pinfo, locals, dtmp, cur_t.elem^, frames[1:], op, rhs_val, indent, pos, sb)
		if err != "" { return "", err }
		return fmt.tprintf("(some (%s))", inner_new), ""

	case .FIELD:
		if cur_t.kind != .STRUCT {
			return "", pos_err(pos, "field assignment '.%s' on non-struct type", fr.field)
		}
		sinfo, sok := find_struct_info(ctx, cur_t)
		if !sok {
			return "", pos_err(pos, "missing struct info for field '%s'", fr.field)
		}
		fld_t := Odin_Type{}
		found := false
		for f in sinfo.fields {
			if f.name == fr.field { fld_t = f.type; found = true; break }
		}
		if !found {
			return "", pos_err(pos, "struct '%s' has no field '%s'", sinfo.odin_name, fr.field)
		}
		if fld_t.kind == .OPAQUE {
			return "", pos_err(pos, "cannot write opaque field '%s.%s' (unsupported map/dynamic array)", sinfo.odin_name, fr.field)
		}
		if fld_t.readonly_dyn {
			return "", pos_err(pos, "cannot mutate read-only [dynamic] field '%s.%s'", sinfo.odin_name, fr.field)
		}
		old_fld := ""
		if len(frames) > 1 || op != .Eq {
			old_fld = next_tmp(ctx, "fld")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := (%s).%s\n", old_fld, lean_type_name(fld_t), cur_expr, lean_ident(fr.field))
		}
		inner_new, err := update_place_frames(ctx, pinfo, locals, old_fld, fld_t, frames[1:], op, rhs_val, indent, pos, sb)
		if err != "" { return "", err }
		return fmt.tprintf("(%c %s with %s := %s } : %s)", '{', cur_expr, lean_ident(fr.field), inner_new, sinfo.lean_name), ""

	case .INDEX:
		if (cur_t.kind != .ARRAY && cur_t.kind != .SLICE) || cur_t.elem == nil {
			return "", pos_err(pos, "index assignment is only supported on fixed arrays and slices")
		}
		inferred, iok := infer_expr_type(ctx, pinfo, locals, fr.index_expr)
		if !iok { inferred = Odin_Type{kind = .I64} }
		idx_s, actual_idx_t, ierr := translate_expr(ctx, pinfo, locals, fr.index_expr, inferred)
		if ierr != "" { return "", ierr }
		if actual_idx_t.kind == .U8 || actual_idx_t.kind == .U16 || actual_idx_t.kind == .U32 {
			casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .U64}, idx_s, fr.index_expr.pos)
			if cerr != "" { return "", cerr }
			idx_s = casted
			actual_idx_t = Odin_Type{kind = .U64}
		}
		if actual_idx_t.kind != .U64 && actual_idx_t.kind != .I64 {
			return "", pos_err(fr.index_expr.pos, "array index must be int/i64/uint/u64")
		}
		idx_tmp := next_tmp(ctx, "idx")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := %s\n", idx_tmp, lean_type_name(actual_idx_t), idx_s)
		get_fn := ""
		set_fn := ""
		if cur_t.kind == .SLICE {
			get_fn = actual_idx_t.kind == .U64 ? "sliceGetU64" : "sliceGet"
			set_fn = actual_idx_t.kind == .U64 ? "sliceSetU64" : "sliceSet"
		} else {
			get_fn = actual_idx_t.kind == .U64 ? "fixedGet" : "fixedGetI64"
			set_fn = actual_idx_t.kind == .U64 ? "fixedSet" : "fixedSetI64"
		}

		old_elem := ""
		if len(frames) > 1 || op != .Eq {
			old_elem = next_tmp(ctx, "get")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := (← %s (%s) (%s))\n", old_elem, lean_type_name(cur_t.elem^), get_fn, cur_expr, idx_tmp)
		}
		inner_new, err := update_place_frames(ctx, pinfo, locals, old_elem, cur_t.elem^, frames[1:], op, rhs_val, indent, pos, sb)
		if err != "" { return "", err }
		set_tmp := next_tmp(ctx, "set")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (← %s (%s) (%s) (%s))\n", set_tmp, lean_type_name(cur_t), set_fn, cur_expr, idx_tmp, inner_new)
		return set_tmp, ""
	}
	return "", pos_err(pos, "unsupported assignment place frame")
}

@(private)
find_enum_by_lean :: proc(ctx: ^Capture_Ctx, lean_name: string) -> (^Enum_Info, bool) {
	for einfo in ctx.ordered_enums {
		if einfo.lean_name == lean_name { return einfo, true }
	}
	for _, einfo in ctx.enums {
		if einfo.lean_name == lean_name { return einfo, true }
	}
	return nil, false
}

@(private)
lower_enum_cast_source :: proc(
	ctx: ^Capture_Ctx,
	from_t: Odin_Type,
	to_t: Odin_Type,
	inner: string,
	pos: tokenizer.Pos,
) -> (string, Odin_Type, string) {
	einfo, eok := find_enum_by_lean(ctx, from_t.name)
	if !eok {
		return inner, from_t, ""
	}
	if einfo.is_backed {
		return fmt.tprintf("((%s).raw)", inner), einfo.backing_type, ""
	}
	if !is_int_kind(to_t.kind) || einfo.backed_err != "" || len(einfo.variants) == 0 {
		return inner, from_t, ""
	}
	sb: strings.Builder
	strings.builder_init(&sb)
	defer strings.builder_destroy(&sb)
	fmt.sbprintf(&sb, "(match (%s) with", inner)
	for v, vi in einfo.variants {
		if v == "" {
			return "", Odin_Type{}, pos_err(pos, "enum '%s' has non-sequential variant values (unsupported cast)", einfo.odin_name)
		}
		fmt.sbprintf(&sb, " | %s.%s => (%d : I64)", einfo.lean_name, v, vi)
	}
	strings.write_byte(&sb, ')')
	return strings.clone(strings.to_string(sb)), Odin_Type{kind = .I64}, ""
}

@(private)
tuple_proj_str :: proc(base: string, idx: int, total: int) -> string {
	sb := strings.builder_make()
	strings.write_string(&sb, base)
	for k := 0; k < idx; k += 1 {
		strings.write_string(&sb, ".2")
	}
	if idx < total - 1 {
		strings.write_string(&sb, ".1")
	}
	return strings.to_string(sb)
}

@(private)
translate_assign_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	asgn: ^ast.Assign_Stmt,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	// Multi-return tuple assignment: `x0, x4, x8, x12 = quarter_round(...)` or `lo, c = bits.add_u64(...)`
	if len(asgn.lhs) > 1 && len(asgn.rhs) == 1 && asgn.op.kind == .Eq {
		rl := ""
		rt := Odin_Type{}
		handled_fi := false
		if len(asgn.lhs) == 2 {
			if fi_s, fi_t, fi_ok, fi_err := try_emit_fields_iterator(ctx, locals, asgn.rhs[0], indent, sb); fi_ok {
				if fi_err != "" { return fi_err }
				rl = fi_s
				rt = fi_t
				handled_fi = true
			}
		}
		if !handled_fi {
			hrl, hrt, rerr := hoist_mut_expr(ctx, pinfo, locals, asgn.rhs[0], Odin_Type{}, indent, sb)
			if rerr != "" { return rerr }
			rl = hrl
			rt = hrt
		}
		if rt.kind != .TUPLE || len(rt.elems) != len(asgn.lhs) {
			return pos_err(asgn.pos, "multi-value assignment arity mismatch")
		}
		tup_tmp := next_tmp(ctx, "tup")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s := %s\n", tup_tmp, rl)
		for lhs, i in asgn.lhs {
			lhs_u := ast.unparen_expr(lhs)
			if lid, lok := lhs_u.derived.(^ast.Ident); lok && lid.name == "_" {
				continue
			}
			root_name, frames, pok := unwrap_place(lhs_u)
			if !pok {
				return pos_err(lhs_u.pos, "unsupported assignment target %T", lhs_u.derived)
			}
			li, ok := locals[root_name]
			if !ok || !li.is_mut {
				return pos_err(lhs_u.pos, "cannot assign to immutable parameter or unknown variable '%s'", root_name)
			}
			proj := tuple_proj_str(tup_tmp, i, len(asgn.lhs))
			rl_name := local_lean_name(locals, root_name)
			new_root, uerr := update_place_frames(ctx, pinfo, locals, rl_name, li.type, frames, .Eq, proj, indent, lhs_u.pos, sb)
			if uerr != "" { return uerr }
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := %s\n", rl_name, new_root)
		}
		return ""
	}
	if len(asgn.lhs) != len(asgn.rhs) {
		return pos_err(asgn.pos, "assignment lhs/rhs count mismatch")
	}
	// Re-slicing mutated slice parameter: `dst = dst[k:]` advances `dst__off` while keeping earlier bytes intact.
	if len(asgn.lhs) == 1 && asgn.op.kind == .Eq && pinfo.mut_slice_off_var != "" {
		if lid, lok := ast.unparen_expr(asgn.lhs[0]).derived.(^ast.Ident); lok && lid.name == pinfo.mut_param_name {
			if sl, sok := ast.unparen_expr(asgn.rhs[0]).derived.(^ast.Slice_Expr); sok && sl.high == nil {
				if sid, id_ok := ast.unparen_expr(sl.expr).derived.(^ast.Ident); id_ok && sid.name == lid.name {
					lo := "(0 : I64)"
					if sl.low != nil {
						ls, _, lerr := translate_expr(ctx, pinfo, locals, sl.low, Odin_Type{kind = .I64})
						if lerr != "" { return lerr }
						lo = ls
					}
					ktmp := next_tmp(ctx, "adv")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : I64 := %s\n", ktmp, lo)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "if (%s < (0 : I64) || (%s + %s) > (← sliceLen (%s))) then do\n", ktmp, pinfo.mut_slice_off_var, ktmp, lean_ident(lid.name))
					write_indent(sb, indent + 2)
					strings.write_string(sb, "let _ ← (Result.ub \"slice advance out of bounds\" : Result PUnit)\n")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "%s := (%s + %s)\n", pinfo.mut_slice_off_var, pinfo.mut_slice_off_var, ktmp)
					return ""
				}
			}
		}
	}
	if len(asgn.lhs) == 1 && asgn.op.kind == .Eq {
		if id0, is_id0 := ast.unparen_expr(asgn.lhs[0]).derived.(^ast.Ident); is_id0 && id0.name == "_" {
			mcallee, mcall, mis_mut, merr := try_resolve_mut_user_call(ctx, pinfo, asgn.rhs[0])
			if merr != "" { return merr }
			if mis_mut && (mcallee.mut_param_name != "" || mcallee.mutates_heap) {
				_, uerr := emit_mut_user_call(ctx, pinfo, locals, mcallee, mcall, indent, sb, "disc", nil)
				return uerr
			}
		}
	}
	if asgn.op.kind != .Eq && asgn.op.kind != .Shl_Eq && asgn.op.kind != .Shr_Eq {
		if _, ok := compound_assign_op_str(asgn.op.kind); !ok {
			return pos_err(asgn.pos, "unsupported assignment operator '%s'", asgn.op.text)
		}
	}

	if ctx.sep_heap && len(asgn.lhs) == 1 {
		lhs_e := ast.unparen_expr(asgn.lhs[0])
		if deref, is_deref := lhs_e.derived.(^ast.Deref_Expr); is_deref {
			if elem_t, ptr_inner, is_heap := heap_ptr_cast_elem(ctx, pinfo, deref.expr); is_heap {
				if asgn.op.kind != .Eq {
					return pos_err(asgn.pos, "compound heap assignment is unsupported")
				}
				write_fn, wok := heap_write_fn(elem_t.kind)
				if !wok {
					return pos_err(lhs_e.pos, "unsupported heap store element type %v", elem_t.kind)
				}
				li, lok := locals["h"]
				if !lok || li.type.kind != .SEP_HEAP || !li.is_mut {
					return pos_err(lhs_e.pos, "heap assignment requires a mutable SepHeap local 'h'")
				}
				rhs_lean, rhs_t, rerr := translate_expr(ctx, pinfo, locals, asgn.rhs[0], elem_t)
				if rerr != "" { return rerr }
				if !types_equal(elem_t, rhs_t) {
					return pos_err(asgn.rhs[0].pos, "heap assignment type mismatch")
				}
				ps, pt, perr := translate_expr(ctx, pinfo, locals, ptr_inner, Odin_Type{kind = .RAWPTR})
				if perr != "" { return perr }
				if pt.kind != .RAWPTR {
					return pos_err(ptr_inner.pos, "heap assignment pointer must have type rawptr")
				}
				tmp := next_tmp(ctx, "hst")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : SepHeap := (← %s h (%s) (%s))\n", tmp, write_fn, ps, rhs_lean)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "h := %s\n", tmp)
				return ""
			}
		}
	}

	rhs_tmps := make([]string, len(asgn.lhs))
	for i in 0 ..< len(asgn.lhs) {
		lhs_e := ast.unparen_expr(asgn.lhs[i])
		lhs_t, lok := infer_expr_type(ctx, pinfo, locals, lhs_e)
		if !lok {
			return pos_err(lhs_e.pos, "unknown assignment target")
		}
		rhs_expected := lhs_t
		if asgn.op.kind == .Shl_Eq || asgn.op.kind == .Shr_Eq {
			if ri_t, ri_ok := infer_expr_type(ctx, pinfo, locals, asgn.rhs[i]); ri_ok {
				rhs_expected = ri_t
			}
		}
		rhs_lean, rhs_t, rerr := hoist_mut_expr(ctx, pinfo, locals, asgn.rhs[i], rhs_expected, indent, sb)
		if rerr != "" { return rerr }
		if (asgn.op.kind == .Shl_Eq || asgn.op.kind == .Shr_Eq) && !types_equal(lhs_t, rhs_t) {
			casted, cerr := emit_scalar_cast(rhs_t, lhs_t, rhs_lean, asgn.rhs[i].pos)
			if cerr != "" { return cerr }
			rhs_lean = casted
			rhs_t = lhs_t
		}
		if lhs_t.kind == .HEAP_STRUCT_PTR && lhs_t.nullable && rhs_t.kind == .HEAP_STRUCT_PTR && !rhs_t.nullable && lhs_t.name == rhs_t.name {
			rhs_lean = fmt.tprintf("(some %s)", rhs_lean)
			rhs_t = lhs_t
		}
		if lhs_t.kind == .SLICE && lhs_t.nullable && rhs_t.kind == .SLICE && !rhs_t.nullable && lhs_t.elem != nil && rhs_t.elem != nil && types_equal(lhs_t.elem^, rhs_t.elem^) {
			rhs_lean = fmt.tprintf("(some %s)", rhs_lean)
			rhs_t = lhs_t
		}
		if !types_equal(lhs_t, rhs_t) {
			return pos_err(asgn.rhs[i].pos, "assignment type mismatch")
		}
		if len(asgn.lhs) == 1 && asgn.op.kind == .Eq && ctx.sep_heap {
			if idx, is_idx := lhs_e.derived.(^ast.Index_Expr); is_idx {
				if id, is_id := ast.unparen_expr(idx.expr).derived.(^ast.Ident); is_id {
					if li_ptr, pok := locals[id.name]; pok && li_ptr.type.kind == .HEAP_ARR_PTR && li_ptr.type.elem != nil {
						rhs_tmps[i] = rhs_lean
						continue
					}
				}
			}
		}
		rhs_tmps[i] = next_tmp(ctx, "asgn")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := %s\n", rhs_tmps[i], lean_type_name(lhs_t), rhs_lean)
	}

	assign_loop: for i in 0 ..< len(asgn.lhs) {
		lhs_e := ast.unparen_expr(asgn.lhs[i])
		if ctx.sep_heap {
			if sel, is_sel := lhs_e.derived.(^ast.Selector_Expr); is_sel {
				bs, bt, berr := translate_expr(ctx, pinfo, locals, sel.expr, Odin_Type{})
				if berr == "" && bt.kind == .HEAP_STRUCT_PTR && !bt.nullable {
					if sinfo, sok := find_struct_info(ctx, bt); sok && sinfo.is_heap_struct {
						for fld in sinfo.fields {
							if fld.name == sel.field.name && is_heap_struct_scalar_field(fld.type) {
								li_h, lok_h := locals["h"]
								if !lok_h || li_h.type.kind != .SEP_HEAP || !li_h.is_mut {
									return pos_err(lhs_e.pos, "heap struct field assignment requires a mutable SepHeap local 'h'")
								}
								ptr_expr := fmt.tprintf("(%s).%s", bs, lean_ident(fld.name))
								if fld.type.kind == .ENUM {
									if asgn.op.kind != .Eq {
										return pos_err(asgn.pos, "compound enum assignment is unsupported")
									}
									einfo, eok := find_enum_by_lean(ctx, fld.type.name)
									if !eok { return pos_err(lhs_e.pos, "missing enum info for '%s'", fld.type.name) }
									if einfo.is_backed {
										return pos_err(lhs_e.pos, "backed enum '%s' is unsupported in sep-heap struct fields", fld.type.name)
									}
									ms := strings.builder_make()
									fmt.sbprintf(&ms, "(match %s with", rhs_tmps[i])
									for v, vi in einfo.variants {
										fmt.sbprintf(&ms, " | %s.%s => (%d : U8)", einfo.lean_name, v, vi)
									}
									strings.write_string(&ms, ")")
									tmp := next_tmp(ctx, "hst")
									write_indent(sb, indent)
									fmt.sbprintf(sb, "let %s : SepHeap := (← writeByte h %s %s)\n", tmp, ptr_expr, strings.to_string(ms))
									write_indent(sb, indent)
									fmt.sbprintf(sb, "h := %s\n", tmp)
									continue assign_loop
								}
								rfn, rok := heap_read_fn(fld.type.kind)
								wfn, wok := heap_write_fn(fld.type.kind)
								if !rok || !wok {
									return pos_err(lhs_e.pos, "unsupported heap struct field type %v", fld.type.kind)
								}
								val_s := rhs_tmps[i]
								if asgn.op.kind != .Eq {
									op_s, op_ok := compound_assign_op_str(asgn.op.kind)
									if !op_ok { return pos_err(asgn.pos, "unsupported compound heap field assignment '%s'", asgn.op.text) }
									old_tmp := next_tmp(ctx, "hold")
									write_indent(sb, indent)
									fmt.sbprintf(sb, "let %s : %s := (← %s h %s)\n", old_tmp, lean_type_name(fld.type), rfn, ptr_expr)
									val_s = fmt.tprintf("(%s %s %s)", old_tmp, op_s, rhs_tmps[i])
								}
								tmp := next_tmp(ctx, "hst")
								write_indent(sb, indent)
								fmt.sbprintf(sb, "let %s : SepHeap := (← %s h %s (%s))\n", tmp, wfn, ptr_expr, val_s)
								write_indent(sb, indent)
								fmt.sbprintf(sb, "h := %s\n", tmp)
								continue assign_loop
							}
						}
					}
				}
			}
			if idx, is_idx := lhs_e.derived.(^ast.Index_Expr); is_idx {
				bs, bt, berr := translate_expr(ctx, pinfo, locals, idx.expr, Odin_Type{})
				if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil {
					li_h, lok_h := locals["h"]
					if !lok_h || li_h.type.kind != .SEP_HEAP || !li_h.is_mut {
						return pos_err(lhs_e.pos, "heap array assignment requires a mutable SepHeap local 'h'")
					}
					elem_t := bt.elem^
					read_fn := ""
					write_fn := ""
					if elem_t.kind == .U64 {
						read_fn = "readArrU64LE"
						write_fn = "writeArrU64LE"
					} else if elem_t.kind == .U32 {
						read_fn = "readArrU32LE"
						write_fn = "writeArrU32LE"
					} else if elem_t.kind == .U8 {
						read_fn = "readArrByte"
						write_fn = "writeArrByte"
					} else {
						return pos_err(lhs_e.pos, "unsupported heap array store element type %v", elem_t.kind)
					}
					idx_t, iok := infer_expr_type(ctx, pinfo, locals, idx.index)
					if !iok { idx_t = Odin_Type{kind = .I64} }
					idx_s, actual_idx_t, ierr := translate_expr(ctx, pinfo, locals, idx.index, idx_t)
					if ierr != "" { return ierr }
					if actual_idx_t.kind != .I64 {
						casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .I64}, idx_s, idx.index.pos)
						if cerr != "" { return cerr }
						idx_s = casted
					}
					val_s := rhs_tmps[i]
					if asgn.op.kind != .Eq {
						op_s, op_ok := compound_assign_op_str(asgn.op.kind)
						if !op_ok { return pos_err(asgn.pos, "unsupported compound heap array assignment '%s'", asgn.op.text) }
						old_tmp := next_tmp(ctx, "hold")
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : %s := (← %s h (%s) %d (%s))\n", old_tmp, lean_type_name(elem_t), read_fn, bs, bt.arr_len, idx_s)
						val_s = fmt.tprintf("(%s %s %s)", old_tmp, op_s, rhs_tmps[i])
					}
					tmp := next_tmp(ctx, "hst")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : SepHeap := (← %s h (%s) %d (%s) (%s))\n", tmp, write_fn, bs, bt.arr_len, idx_s, val_s)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "h := %s\n", tmp)
					continue
				}
				if berr == "" && bt.kind == .HEAP_I64_SLICE {
					li_h, lok_h := locals["h"]
					if !lok_h || li_h.type.kind != .SEP_HEAP || !li_h.is_mut {
						return pos_err(lhs_e.pos, "heap i64 slice assignment requires a mutable SepHeap local 'h'")
					}
					idx_t, iok := infer_expr_type(ctx, pinfo, locals, idx.index)
					if !iok { idx_t = Odin_Type{kind = .I64} }
					idx_s, actual_idx_t, ierr := translate_expr(ctx, pinfo, locals, idx.index, idx_t)
					if ierr != "" { return ierr }
					if actual_idx_t.kind != .I64 {
						casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .I64}, idx_s, idx.index.pos)
						if cerr != "" { return cerr }
						idx_s = casted
					}
					val_s := rhs_tmps[i]
					if asgn.op.kind != .Eq {
						op_s, op_ok := compound_assign_op_str(asgn.op.kind)
						if !op_ok { return pos_err(asgn.pos, "unsupported compound assignment operator") }
						old_tmp := next_tmp(ctx, "hold")
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : I64 := (← readSliceI64LE h (%s).1 (%s).2 (%s))\n", old_tmp, bs, bs, idx_s)
						val_s = fmt.tprintf("(%s %s %s)", old_tmp, op_s, rhs_tmps[i])
					}
					tmp := next_tmp(ctx, "hst")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : SepHeap := (← writeSliceI64LE h (%s).1 (%s).2 (%s) (%s))\n", tmp, bs, bs, idx_s, val_s)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "h := %s\n", tmp)
					continue assign_loop
				}
			}
			if deref, is_deref := lhs_e.derived.(^ast.Deref_Expr); is_deref {
				ps, pt, perr := translate_expr(ctx, pinfo, locals, deref.expr, Odin_Type{})
				if perr == "" && pt.kind == .HEAP_SCALAR_PTR && pt.elem != nil {
					li_h, lok_h := locals["h"]
					if !lok_h || li_h.type.kind != .SEP_HEAP || !li_h.is_mut {
						return pos_err(lhs_e.pos, "heap scalar pointer assignment requires a mutable SepHeap local 'h'")
					}
					rfn, rok := heap_read_fn(pt.elem.kind)
					wfn, wok := heap_write_fn(pt.elem.kind)
					if !rok || !wok {
						return pos_err(lhs_e.pos, "unsupported heap scalar pointer element type %v", pt.elem.kind)
					}
					val_s := rhs_tmps[i]
					if asgn.op.kind != .Eq {
						op_s, op_ok := compound_assign_op_str(asgn.op.kind)
						if !op_ok { return pos_err(asgn.pos, "unsupported compound assignment operator") }
						old_tmp := next_tmp(ctx, "hold")
						write_indent(sb, indent)
						fmt.sbprintf(sb, "let %s : %s := (← %s h (%s))\n", old_tmp, lean_type_name(pt.elem^), rfn, ps)
						val_s = fmt.tprintf("(%s %s %s)", old_tmp, op_s, rhs_tmps[i])
					}
					tmp := next_tmp(ctx, "hst")
					write_indent(sb, indent)
					fmt.sbprintf(sb, "let %s : SepHeap := (← %s h (%s) (%s))\n", tmp, wfn, ps, val_s)
					write_indent(sb, indent)
					fmt.sbprintf(sb, "h := %s\n", tmp)
					continue assign_loop
				}
			}
		}
		{
			root_name, frames, pok := unwrap_place(lhs_e)
			if !pok {
				return pos_err(lhs_e.pos, "unsupported assignment target %T", lhs_e.derived)
			}
			li, ok := locals[root_name]
			if !ok || !li.is_mut {
				return pos_err(lhs_e.pos, "cannot assign to immutable parameter or unknown variable '%s'", root_name)
			}
			rl_name := local_lean_name(locals, root_name)
			new_root, uerr := update_place_frames(ctx, pinfo, locals, rl_name, li.type, frames, asgn.op.kind, rhs_tmps[i], indent, lhs_e.pos, sb)
			if uerr != "" { return uerr }
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := %s\n", rl_name, new_root)
		}
	}
	return ""
}

@(private)
translate_switch :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	sw: ^ast.Switch_Stmt,
	indent: int,
	loop_depth: int,
	loop_mut_vars: []string,
	sb: ^strings.Builder,
) -> string {
	if sw.init != nil {
		if err := translate_stmt(ctx, pinfo, locals, sw.init, indent, loop_depth, loop_mut_vars, sb); err != "" {
			return err
		}
	}
	has_cond := sw.cond != nil
	sw_var := ""
	sw_type := Odin_Type{kind = .BOOL}
	if has_cond {
		inferred, ok := infer_expr_type(ctx, pinfo, locals, sw.cond)
		if !ok {
			return pos_err(sw.cond.pos, "cannot infer switch condition type")
		}
		cond_lean, ct, cerr := translate_expr(ctx, pinfo, locals, sw.cond, inferred)
		if cerr != "" { return cerr }
		sw_type = ct
		sw_var = next_tmp(ctx, "sw")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := %s\n", sw_var, lean_type_name(ct), cond_lean)
	}

	blk, blk_ok := sw.body.derived.(^ast.Block_Stmt)
	if !blk_ok {
		return pos_err(sw.pos, "switch body must be a block")
	}

	clauses: [dynamic]^ast.Case_Clause
	default_clause: ^ast.Case_Clause = nil
	for st in blk.stmts {
		if _, is_empty := st.derived.(^ast.Empty_Stmt); is_empty { continue }
		cc, cc_ok := st.derived.(^ast.Case_Clause)
		if !cc_ok {
			return pos_err(st.pos, "expected case clause in switch")
		}
		if len(cc.list) == 0 {
			if default_clause != nil {
				return pos_err(cc.pos, "multiple default cases in switch")
			}
			default_clause = cc
		} else {
			append(&clauses, cc)
		}
	}

	if len(clauses) == 0 {
		if default_clause != nil {
			return translate_block_stmts(ctx, pinfo, locals, default_clause.body, indent, loop_depth, loop_mut_vars, sb)
		}
		return ""
	}

	for cc, idx in clauses {
		cond_parts := make([]string, len(cc.list))
		for ce, ci in cc.list {
			ce_lean, ce_t, cerr := translate_expr(ctx, pinfo, locals, ce, sw_type)
			if cerr != "" { return cerr }
			if !types_equal(sw_type, ce_t) {
				return pos_err(ce.pos, "switch case type mismatch")
			}
			if has_cond {
				is_backed_enum := false
				if sw_type.kind == .ENUM {
					if einfo, eok := find_enum_by_lean(ctx, sw_type.name); eok && einfo.is_backed {
						is_backed_enum = true
					}
				}
				if is_backed_enum {
					cond_parts[ci] = fmt.tprintf("((%s).raw == (%s).raw)", sw_var, ce_lean)
				} else {
					cond_parts[ci] = fmt.tprintf("(%s == %s)", sw_var, ce_lean)
				}
			} else {
				cond_parts[ci] = ce_lean
			}
		}
		cond_expr := strings.join(cond_parts, " || ")
		write_indent(sb, indent)
		if idx == 0 {
			fmt.sbprintf(sb, "if (%s) then do\n", cond_expr)
		} else {
			fmt.sbprintf(sb, "else if (%s) then do\n", cond_expr)
		}
		if len(cc.body) == 0 {
			write_indent(sb, indent + 2)
			strings.write_string(sb, "pure ()\n")
		} else {
			if berr := translate_block_stmts(ctx, pinfo, locals, cc.body, indent + 2, loop_depth, loop_mut_vars, sb); berr != "" {
				return berr
			}
		}
	}

	write_indent(sb, indent)
	if default_clause != nil {
		strings.write_string(sb, "else do\n")
		if len(default_clause.body) == 0 {
			write_indent(sb, indent + 2)
			strings.write_string(sb, "pure ()\n")
		} else {
			if derr := translate_block_stmts(ctx, pinfo, locals, default_clause.body, indent + 2, loop_depth, loop_mut_vars, sb); derr != "" {
				return derr
			}
		}
	} else {
		strings.write_string(sb, "else pure ()\n")
	}
	return ""
}

@(private)
types_equal :: proc(a, b: Odin_Type) -> bool {
	if a.kind != b.kind { return false }
	switch a.kind {
	case .ENUM, .STRUCT:
		return a.name == b.name
	case .HEAP_STRUCT_PTR:
		return a.name == b.name && a.nullable == b.nullable
	case .ARRAY:
		return a.arr_len == b.arr_len && a.elem != nil && b.elem != nil && types_equal(a.elem^, b.elem^)
	case .HEAP_ARR_PTR:
		return a.arr_len == b.arr_len && a.elem != nil && b.elem != nil && types_equal(a.elem^, b.elem^)
	case .SLICE, .PTR, .HEAP_SCALAR_PTR:
		return a.elem != nil && b.elem != nil && types_equal(a.elem^, b.elem^)
	case .ENUM_TABLE:
		return a.name == b.name && a.elem != nil && b.elem != nil && types_equal(a.elem^, b.elem^)
	case .TUPLE:
		if len(a.elems) != len(b.elems) { return false }
		for i in 0 ..< len(a.elems) {
			if !types_equal(a.elems[i], b.elems[i]) { return false }
		}
		return true
	case .INVALID, .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .F64, .STRING, .STRING_BUILDER, .RAWPTR, .HEAP_BYTE_SLICE, .HEAP_I64_SLICE, .SEP_HEAP, .OPAQUE:
		return true
	}
	return false
}

@(private)
is_int_kind :: proc(k: Type_Kind) -> bool {
	return k == .U8 || k == .I8 || k == .U16 || k == .I16 || k == .I32 || k == .U32 || k == .I64 || k == .U64 || k == .I128 || k == .U128
}

@(private)
find_struct_info :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> (^Struct_Info, bool) {
	if t.kind != .STRUCT && t.kind != .HEAP_STRUCT_PTR { return nil, false }
	for sinfo in ctx.ordered_structs {
		if sinfo.lean_name == t.name { return sinfo, true }
	}
	return nil, false
}

@(private)
load64_stack_array_name :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> (string, bool) {
	un, uok := ast.unparen_expr(expr).derived.(^ast.Unary_Expr)
	if !uok || un.op.kind != .And { return "", false }
	idx, iok := ast.unparen_expr(un.expr).derived.(^ast.Index_Expr)
	if !iok { return "", false }
	id, id_ok := ast.unparen_expr(idx.expr).derived.(^ast.Ident)
	if !id_ok { return "", false }
	li, lok := locals[id.name]
	if !lok || li.type.kind != .ARRAY || li.type.arr_len != 8 || li.type.elem == nil || li.type.elem.kind != .U8 {
		return "", false
	}
	if v, vok := parse_int_literal(idx.index); !vok || v != 0 { return "", false }
	return id.name, true
}

@(private)
infer_expr_type :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
) -> (Odin_Type, bool) {
	if expr == nil { return Odin_Type{}, false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		if n.name == "true" || n.name == "false" {
			return Odin_Type{kind = .BOOL}, true
		}
		if li, ok := locals[n.name]; ok {
			return li.type, true
		}
		if _, is_mono_bool := ctx.mono_bools[n.name]; is_mono_bool {
			return Odin_Type{kind = .BOOL}, true
		}
		key := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = n.name})
		if ci, cok := ctx.consts[key]; cok {
			return ci.type, true
		}
		if _, is_ro := ctx.ro_arrays[key]; is_ro {
			if ro, rerr := resolve_ro_array(ctx, key, n.pos); rerr == "" {
				return ro.type, true
			}
		}
		if _, is_et := ctx.enum_tables[key]; is_et {
			if et, eterr := resolve_enum_table(ctx, key, n.pos); eterr == "" {
				return et.type, true
			}
		}
		if _, is_rsg := ctx.ro_string_globals[key]; is_rsg {
			if rsg, rerr := resolve_ro_string_global(ctx, key, n.pos); rerr == "" {
				return rsg.type, true
			}
		}

	case ^ast.Selector_Expr:
		if base_id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok {
			if _, is_local := locals[base_id.name]; !is_local {
				tpkg := (base_id.name == ctx.primary_pkg_name) ? "" : base_id.name
				ckey := canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name})
				if ci, cok := ctx.consts[ckey]; cok {
					return ci.type, true
				}
				if _, is_ro := ctx.ro_arrays[ckey]; is_ro {
					if ro, rerr := resolve_ro_array(ctx, ckey, n.pos); rerr == "" {
						return ro.type, true
					}
				}
				if _, is_et := ctx.enum_tables[ckey]; is_et {
					if et, eterr := resolve_enum_table(ctx, ckey, n.pos); eterr == "" {
						return et.type, true
					}
				}
				if _, is_rsg := ctx.ro_string_globals[ckey]; is_rsg {
					if rsg, rerr := resolve_ro_string_global(ctx, ckey, n.pos); rerr == "" {
						return rsg.type, true
					}
				}
			}
		}
		bt, bok := infer_expr_type(ctx, pinfo, locals, n.expr)
		if bok && bt.kind == .HEAP_STRUCT_PTR {
			if sinfo, sok := find_struct_info(ctx, bt); sok && sinfo.is_heap_struct {
				for fld in sinfo.fields {
					if fld.name == n.field.name {
						if is_heap_arr_type(fld.type) {
							ec := new(Odin_Type)
							ec^ = fld.type.elem^
							return Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = fld.type.arr_len}, true
						}
						return fld.type, true
					}
				}
			}
		}
		if bok && bt.kind == .PTR && bt.elem != nil {
			bt = bt.elem^
		}
		if bok && bt.kind == .STRUCT {
			if sinfo, sok := find_struct_info(ctx, bt); sok {
				for fld in sinfo.fields {
					if fld.name == n.field.name { return fld.type, true }
				}
			}
		}

	case ^ast.Comp_Lit:
		if n.type != nil {
			t, err := resolve_comp_lit_type(ctx, pinfo.pkg, n)
			if err == "" { return t, true }
		}

	case ^ast.Deref_Expr:
		bt, bok := infer_expr_type(ctx, pinfo, locals, n.expr)
		if bok && (bt.kind == .PTR || bt.kind == .HEAP_SCALAR_PTR) && bt.elem != nil {
			return bt.elem^, true
		}

	case ^ast.Index_Expr:
		bt, bok := infer_expr_type(ctx, pinfo, locals, n.expr)
		if bok && bt.kind == .HEAP_ARR_PTR && bt.elem != nil {
			return bt.elem^, true
		}
		if bok && bt.kind == .HEAP_BYTE_SLICE {
			return Odin_Type{kind = .U8}, true
		}
		if bok && bt.kind == .HEAP_I64_SLICE {
			return Odin_Type{kind = .I64}, true
		}
		if bok && bt.kind == .PTR && bt.elem != nil {
			bt = bt.elem^
		}
		if bok && (bt.kind == .ARRAY || bt.kind == .SLICE || bt.kind == .ENUM_TABLE) && bt.elem != nil {
			return bt.elem^, true
		}
		if bok && bt.kind == .STRING {
			return Odin_Type{kind = .U8}, true
		}

	case ^ast.Type_Cast:
		t, err := resolve_type_expr(ctx, pinfo.pkg, n.type)
		if err == "" { return t, true }

	case ^ast.Basic_Lit:
		if n.tok.kind == .String {
			return Odin_Type{kind = .STRING}, true
		}
		if n.tok.kind == .Float {
			return Odin_Type{kind = .F64}, true
		}

	case ^ast.Slice_Expr:
		bt, bok := infer_expr_type(ctx, pinfo, locals, n.expr)
		if bok && (bt.kind == .SLICE || bt.kind == .STRING) {
			ret_t := bt
			ret_t.nullable = false
			return ret_t, true
		}
		if bok && bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
			ec := new(Odin_Type)
			ec^ = Odin_Type{kind = .U8}
			return Odin_Type{kind = .SLICE, elem = ec}, true
		}
		if bok && bt.kind == .ARRAY && bt.elem != nil {
			ec := new(Odin_Type)
			ec^ = bt.elem^
			return Odin_Type{kind = .SLICE, elem = ec}, true
		}

	case ^ast.Ternary_If_Expr:
		if xt, xok := infer_expr_type(ctx, pinfo, locals, n.x); xok { return xt, true }
		return infer_expr_type(ctx, pinfo, locals, n.y)

	case ^ast.Call_Expr:
		ce := ast.unparen_expr(n.expr)
		if id, ok := ce.derived.(^ast.Ident); ok {
			switch id.name {
			case "bool":        return Odin_Type{kind = .BOOL}, true
			case "u8", "byte":  return Odin_Type{kind = .U8}, true
			case "i8":          return Odin_Type{kind = .I8}, true
			case "u16":         return Odin_Type{kind = .U16}, true
			case "i16":         return Odin_Type{kind = .I16}, true
			case "i32", "rune": return Odin_Type{kind = .I32}, true
			case "u32":         return Odin_Type{kind = .U32}, true
			case "i64", "int":  return Odin_Type{kind = .I64}, true
			case "u64", "uint": return Odin_Type{kind = .U64}, true
			case "i128":        return Odin_Type{kind = .I128}, true
			case "u128":        return Odin_Type{kind = .U128}, true
			case "f64":         return Odin_Type{kind = .F64}, true
			case "rawptr":
				if ctx.sep_heap { return Odin_Type{kind = .RAWPTR}, true }
				return Odin_Type{}, false
			case "string":      return Odin_Type{kind = .STRING}, true
			case "len":         return Odin_Type{kind = .I64}, true
			case "min", "max":
				if len(n.args) == 1 {
					t, err := resolve_type_expr(ctx, pinfo.pkg, n.args[0])
					if err == "" { return t, true }
				} else if len(n.args) == 2 {
					if at, aok := infer_expr_type(ctx, pinfo, locals, n.args[0]); aok { return at, true }
					return infer_expr_type(ctx, pinfo, locals, n.args[1])
				}
			case "clamp", "abs":
				if len(n.args) >= 1 {
					return infer_expr_type(ctx, pinfo, locals, n.args[0])
				}
			case "load64":
				if ctx.sep_heap && len(n.args) == 1 {
					if _, is_stack := load64_stack_array_name(locals, n.args[0]); is_stack {
						return Odin_Type{kind = .U64}, true
					}
				}
			}
			if pinfo.inlining_procs[id.name] {
				return Odin_Type{}, false
			}
			if lpp, is_lpp := pinfo.local_pure_procs[id.name]; is_lpp {
				if _, is_loc := locals[id.name]; !is_loc {
					return lpp.orig_ret_type.kind != .INVALID ? lpp.orig_ret_type : lpp.ret_type, true
				}
			}
			key := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
			if target, found := ctx.procs[key]; found {
				if err := resolve_proc(ctx, key); err == "" {
					return target.orig_ret_type.kind != .INVALID ? target.orig_ret_type : target.ret_type, true
				}
			}
			if _, is_td := ctx.type_defs[key]; is_td {
				if td_t, td_err := resolve_named_type(ctx, pinfo.pkg, id.name, n.pos); td_err == "" {
					return td_t, true
				}
			}
			if einfo, is_enum := ctx.enums[key]; is_enum && einfo.is_backed && len(n.args) == 1 {
				return Odin_Type{kind = .ENUM, name = einfo.lean_name, pkg = einfo.pkg}, true
			}
		} else if sel, sok := ce.derived.(^ast.Selector_Expr); sok {
			if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
				if pid.name == "math" && sel.field.name == "is_nan" {
					return Odin_Type{kind = .BOOL}, true
				}
				if pid.name == "strings" && sel.field.name == "compare" {
					return Odin_Type{kind = .I64}, true
				}
				if pid.name == "strings" && (sel.field.name == "index_byte" || sel.field.name == "last_index_byte" || sel.field.name == "index" || sel.field.name == "last_index") {
					return Odin_Type{kind = .I64}, true
				}
				if pid.name == "strings" && (sel.field.name == "has_prefix" || sel.field.name == "contains" || sel.field.name == "contains_any" || sel.field.name == "equal_fold") {
					return Odin_Type{kind = .BOOL}, true
				}
				if pid.name == "slice" && sel.field.name == "contains" {
					return Odin_Type{kind = .BOOL}, true
				}
				if pid.name == "slice" && (sel.field.name == "binary_search" || sel.field.name == "linear_search") {
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .I64}
					elems[1] = Odin_Type{kind = .BOOL}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				if pid.name == "hex" && sel.field.name == "decode_sequence" {
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .U8}
					elems[1] = Odin_Type{kind = .BOOL}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				if pid.name == "strconv" && (sel.field.name == "parse_int" || sel.field.name == "parse_i64") {
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .I64}
					elems[1] = Odin_Type{kind = .BOOL}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				if pid.name == "strings" && (sel.field.name == "clone" || sel.field.name == "to_upper" || sel.field.name == "to_lower" || sel.field.name == "join" || sel.field.name == "concatenate" || sel.field.name == "trim_space" || sel.field.name == "trim_right_space" || sel.field.name == "trim_left" || sel.field.name == "trim_right" || sel.field.name == "to_string") {
					return Odin_Type{kind = .STRING}, true
				}
				if pid.name == "strings" && (sel.field.name == "replace_all" || sel.field.name == "fields_iterator") {
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .STRING}
					elems[1] = Odin_Type{kind = .BOOL}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				if pid.name == "fmt" && (sel.field.name == "tprintf" || sel.field.name == "aprintf") {
					return Odin_Type{kind = .STRING}, true
				}
				if pid.name == "strings" && (sel.field.name == "builder_make" || sel.field.name == "builder_make_len_cap") {
					return Odin_Type{kind = .STRING_BUILDER}, true
				}
				if pid.name == "strconv" && sel.field.name == "parse_u64" {
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .U64}
					elems[1] = Odin_Type{kind = .BOOL}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				if pid.name == "utf8" && sel.field.name == "encode_rune" {
					u8_elem := new(Odin_Type)
					u8_elem^ = Odin_Type{kind = .U8}
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .ARRAY, elem = u8_elem, arr_len = 4}
					elems[1] = Odin_Type{kind = .I64}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				if pid.name == "bits" && sel.field.name == "count_ones" {
					return Odin_Type{kind = .U64}, true
				}
				if pid.name == "bits" && sel.field.name == "count_trailing_zeros" && len(n.args) == 1 {
					if at, aok := infer_expr_type(ctx, pinfo, locals, n.args[0]); aok && (at.kind == .U32 || at.kind == .U64) {
						return at, true
					}
				}
				if pid.name == "bits" && sel.field.name == "rotate_left32" {
					return Odin_Type{kind = .U32}, true
				}
				if pid.name == "bits" && sel.field.name == "rotate_left64" {
					return Odin_Type{kind = .U64}, true
				}
				if pid.name == "bits" && (sel.field.name == "mul_u64" || sel.field.name == "add_u64") {
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .U64}
					elems[1] = Odin_Type{kind = .U64}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				if pid.name == "bits" && sel.field.name == "log2" && len(n.args) == 1 {
					return Odin_Type{kind = .U32}, true
				}
				if pid.name == "endian" && sel.field.name == "unchecked_get_u16le" {
					return Odin_Type{kind = .U16}, true
				}
				if pid.name == "endian" && (sel.field.name == "unchecked_get_u32be" || sel.field.name == "unchecked_get_u32le") {
					return Odin_Type{kind = .U32}, true
				}
				if pid.name == "endian" && sel.field.name == "unchecked_get_u64le" {
					return Odin_Type{kind = .U64}, true
				}
				if pid.name == "crypto" && sel.field.name == "compare_constant_time" {
					return Odin_Type{kind = .I64}, true
				}
				if pid.name == "intrinsics" && sel.field.name == "unaligned_load" && len(n.args) == 1 {
					if slice_expr, _, slice_pok := slice_unaligned_load_parts(ctx, pinfo, n.args[0]); slice_pok {
						if slice_t, slice_sok := infer_expr_type(ctx, pinfo, locals, slice_expr); slice_sok && is_slice_u8_or_string(slice_t) {
							return Odin_Type{kind = .U64}, true
						}
					}
					if ctx.sep_heap {
						if elem_t, _, cok := heap_ptr_cast_elem(ctx, pinfo, n.args[0]); cok {
							return elem_t, true
						}
					}
				}
				if pid.name == "intrinsics" && sel.field.name == "count_leading_zeros" && len(n.args) == 1 {
					if at, aok := infer_expr_type(ctx, pinfo, locals, n.args[0]); aok && (at.kind == .U8 || at.kind == .U32 || at.kind == .U64) {
						return at, true
					}
				}
				if pid.name == "intrinsics" && sel.field.name == "saturating_add" {
					return Odin_Type{kind = .I64}, true
				}
				if pid.name == "intrinsics" && sel.field.name == "overflow_mul" {
					elems := make([]Odin_Type, 2)
					elems[0] = Odin_Type{kind = .I64}
					elems[1] = Odin_Type{kind = .BOOL}
					return Odin_Type{kind = .TUPLE, elems = elems}, true
				}
				tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
				key := canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
				if target, found := ctx.procs[key]; found {
					if err := resolve_proc(ctx, key); err == "" {
						return target.orig_ret_type.kind != .INVALID ? target.orig_ret_type : target.ret_type, true
					}
				}
				if _, is_td := ctx.type_defs[key]; is_td {
					if td_t, td_err := resolve_named_type(ctx, tpkg, sel.field.name, n.pos); td_err == "" {
						return td_t, true
					}
				}
			}
		} else if _, is_pt := ce.derived.(^ast.Pointer_Type); is_pt && ctx.sep_heap && len(n.args) == 1 {
			if rt, rerr := resolve_type_expr(ctx, pinfo.pkg, ce); rerr == "" && rt.kind == .PTR && rt.elem != nil && is_heap_arr_type(rt.elem^) {
				ec := new(Odin_Type)
				ec^ = rt.elem.elem^
				return Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = rt.elem.arr_len}, true
			}
		}

	case ^ast.Binary_Expr:
		#partial switch n.op.kind {
		case .Cmp_Eq, .Not_Eq, .Lt, .Lt_Eq, .Gt, .Gt_Eq, .Cmp_And, .Cmp_Or:
			return Odin_Type{kind = .BOOL}, true
		case .Shl, .Shr:
			if lt, lok := infer_expr_type(ctx, pinfo, locals, n.left); lok {
				return lt, true
			}
			return Odin_Type{kind = .I64}, true
		case .Add, .Sub, .Mul, .Quo, .Mod, .And, .Or, .Xor:
			if lt, lok := infer_expr_type(ctx, pinfo, locals, n.left); lok {
				return lt, true
			}
			return infer_expr_type(ctx, pinfo, locals, n.right)
		}

	case ^ast.Unary_Expr:
		if n.op.kind == .Not { return Odin_Type{kind = .BOOL}, true }
		return infer_expr_type(ctx, pinfo, locals, n.expr)
	}
	return Odin_Type{}, false
}

@(private)
emit_scalar_cast :: proc(from_t, to_t: Odin_Type, inner: string, pos: tokenizer.Pos) -> (string, string) {
	if types_equal(from_t, to_t) {
		return inner, ""
	}
	if to_t.kind == .F64 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToF64 (%s))", inner), ""
	}
	if to_t.kind == .F64 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToF64 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .F64 {
		return fmt.tprintf("(f64ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U64 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToU64 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U8 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToU8 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .U8 {
		return fmt.tprintf("(u8ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U64 && from_t.kind == .U8 {
		return fmt.tprintf("(u8ToU64 (%s))", inner), ""
	}
	if to_t.kind == .U8 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToU8 (%s))", inner), ""
	}
	if to_t.kind == .I32 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToI32 (%s))", inner), ""
	}
	if to_t.kind == .I32 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToI32 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .I32 {
		return fmt.tprintf("(i32ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U32 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToU32 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .U32 {
		return fmt.tprintf("(u32ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U64 && from_t.kind == .U32 {
		return fmt.tprintf("(u32ToU64 (%s))", inner), ""
	}
	if to_t.kind == .U32 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToU32 (%s))", inner), ""
	}
	if to_t.kind == .U16 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToU16 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .U16 {
		return fmt.tprintf("(u16ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U32 && from_t.kind == .U16 {
		return fmt.tprintf("(u16ToU32 (%s))", inner), ""
	}
	if to_t.kind == .U8 && from_t.kind == .I32 {
		return fmt.tprintf("(i64ToU8 (i32ToI64 (%s)))", inner), ""
	}
	if to_t.kind == .U16 && from_t.kind == .U32 {
		return fmt.tprintf("(u32ToU16 (%s))", inner), ""
	}
	if to_t.kind == .U64 && from_t.kind == .U16 {
		return fmt.tprintf("(u16ToU64 (%s))", inner), ""
	}
	if to_t.kind == .U16 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToU16 (%s))", inner), ""
	}
	if to_t.kind == .U8 && from_t.kind == .U16 {
		return fmt.tprintf("(u16ToU8 (%s))", inner), ""
	}
	if to_t.kind == .U16 && from_t.kind == .U8 {
		return fmt.tprintf("(u8ToU16 (%s))", inner), ""
	}
	if to_t.kind == .U32 && from_t.kind == .U8 {
		return fmt.tprintf("(u8ToU32 (%s))", inner), ""
	}
	if to_t.kind == .U8 && from_t.kind == .U32 {
		return fmt.tprintf("(u32ToU8 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .BOOL {
		return fmt.tprintf("(boolToI64 (%s))", inner), ""
	}
	if to_t.kind == .U8 && from_t.kind == .BOOL {
		return fmt.tprintf("(boolToU8 (%s))", inner), ""
	}
	if to_t.kind == .U64 && from_t.kind == .BOOL {
		return fmt.tprintf("(boolToU64 (%s))", inner), ""
	}
	if to_t.kind == .I16 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToI16 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .I16 {
		return fmt.tprintf("(i16ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U16 && from_t.kind == .I16 {
		return fmt.tprintf("(i16ToU16 (%s))", inner), ""
	}
	if to_t.kind == .I8 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToI8 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .I8 {
		return fmt.tprintf("(i8ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U8 && from_t.kind == .I8 {
		return fmt.tprintf("(i8ToU8 (%s))", inner), ""
	}
	if to_t.kind == .I8 && from_t.kind == .U8 {
		return fmt.tprintf("(u8ToI8 (%s))", inner), ""
	}
	if to_t.kind == .I128 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToI128 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .I128 {
		return fmt.tprintf("(i128ToI64 (%s))", inner), ""
	}
	if to_t.kind == .I128 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToI128 (%s))", inner), ""
	}
	if to_t.kind == .U64 && from_t.kind == .I128 {
		return fmt.tprintf("(i128ToU64 (%s))", inner), ""
	}
	if to_t.kind == .I128 && from_t.kind == .U8 {
		return fmt.tprintf("(u8ToI128 (%s))", inner), ""
	}
	if to_t.kind == .U128 && from_t.kind == .I64 {
		return fmt.tprintf("(i64ToU128 (%s))", inner), ""
	}
	if to_t.kind == .I64 && from_t.kind == .U128 {
		return fmt.tprintf("(u128ToI64 (%s))", inner), ""
	}
	if to_t.kind == .U128 && from_t.kind == .U64 {
		return fmt.tprintf("(u64ToU128 (%s))", inner), ""
	}
	if to_t.kind == .U64 && from_t.kind == .U128 {
		return fmt.tprintf("(u128ToU64 (%s))", inner), ""
	}
	if to_t.kind == .U128 && from_t.kind == .I128 {
		return fmt.tprintf("(i128ToU128 (%s))", inner), ""
	}
	if to_t.kind == .I128 && from_t.kind == .U128 {
		return fmt.tprintf("(u128ToI128 (%s))", inner), ""
	}
	if to_t.kind == .U128 && from_t.kind == .U32 {
		return fmt.tprintf("(u32ToU128 (%s))", inner), ""
	}
	if to_t.kind == .U128 && from_t.kind == .U8 {
		return fmt.tprintf("(u8ToU128 (%s))", inner), ""
	}
	if to_t.kind == .I32 && from_t.kind == .U32 {
		return fmt.tprintf("(u32ToI32 (%s))", inner), ""
	}
	if to_t.kind == .U32 && from_t.kind == .I32 {
		return fmt.tprintf("(i32ToU32 (%s))", inner), ""
	}
	return "", pos_err(pos, "unsupported cast from %v to %v", from_t.kind, to_t.kind)
}

@(private)
emit_div_op :: proc(t: Odin_Type, is_rem: bool, ls, rs: string, pos: tokenizer.Pos) -> (string, string) {
	if t.kind == .F64 && !is_rem {
		return fmt.tprintf("(%s / %s)", ls, rs), ""
	}
	fn := ""
	switch t.kind {
	case .I128: fn = is_rem ? "i128Rem" : "i128Div"
	case .U128: fn = is_rem ? "u128Rem" : "u128Div"
	case .I64: fn = is_rem ? "i64Rem" : "i64Div"
	case .U64: fn = is_rem ? "u64Rem" : "u64Div"
	case .I32: fn = is_rem ? "i32Rem" : "i32Div"
	case .U32: fn = is_rem ? "u32Rem" : "u32Div"
	case .U16: fn = is_rem ? "u16Rem" : "u16Div"
	case .U8:  fn = is_rem ? "u8Rem"  : "u8Div"
	case .INVALID, .BOOL, .I8, .F64, .STRING, .STRING_BUILDER, .ENUM, .STRUCT, .ARRAY, .SLICE, .PTR, .TUPLE, .I16, .RAWPTR, .HEAP_ARR_PTR, .HEAP_STRUCT_PTR, .HEAP_BYTE_SLICE, .HEAP_SCALAR_PTR, .HEAP_I64_SLICE, .SEP_HEAP, .OPAQUE, .ENUM_TABLE:
		return "", pos_err(pos, "unsupported div/rem operand type")
	}
	return fmt.tprintf("(← %s (%s) (%s))", fn, ls, rs), ""
}

@(private)
emit_shift_op :: proc(t: Odin_Type, is_left: bool, ls, rs: string, pos: tokenizer.Pos) -> (string, string) {
	fn := ""
	switch t.kind {
	case .I128: fn = is_left ? "i128Shl" : "i128Shr"
	case .U128: fn = is_left ? "u128Shl" : "u128Shr"
	case .U64: fn = is_left ? "u64Shl" : "u64Shr"
	case .I64: fn = is_left ? "i64Shl" : "i64Shr"
	case .U32: fn = is_left ? "u32Shl" : "u32Shr"
	case .I32: fn = is_left ? "i32Shl" : "i32Shr"
	case .U16: fn = is_left ? "u16Shl" : "u16Shr"
	case .U8:  fn = is_left ? "u8Shl"  : "u8Shr"
	case .INVALID, .BOOL, .I8, .F64, .STRING, .STRING_BUILDER, .ENUM, .STRUCT, .ARRAY, .SLICE, .PTR, .TUPLE, .I16, .RAWPTR, .HEAP_ARR_PTR, .HEAP_STRUCT_PTR, .HEAP_BYTE_SLICE, .HEAP_SCALAR_PTR, .HEAP_I64_SLICE, .SEP_HEAP, .OPAQUE, .ENUM_TABLE:
		return "", pos_err(pos, "unsupported shift operand type")
	}
	return fmt.tprintf("(← %s (%s) (%s))", fn, ls, rs), ""
}

@(private)
translate_rawptr_conv :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	arg: ^ast.Expr,
	pos: tokenizer.Pos,
) -> (string, Odin_Type, string) {
	a := ast.unparen_expr(arg)
	unwrap_uintptr :: proc(e: ^ast.Expr) -> (^ast.Expr, bool) {
		c, is_call := ast.unparen_expr(e).derived.(^ast.Call_Expr)
		if !is_call || len(c.args) != 1 { return nil, false }
		id, is_id := ast.unparen_expr(c.expr).derived.(^ast.Ident)
		if !is_id || id.name != "uintptr" { return nil, false }
		return c.args[0], true
	}
	if bin, is_bin := a.derived.(^ast.Binary_Expr); is_bin && bin.op.kind == .Add {
		left_inner, lok := unwrap_uintptr(bin.left)
		right_inner, rok := unwrap_uintptr(bin.right)
		if lok && rok {
			lt, lt_ok := infer_expr_type(ctx, pinfo, locals, left_inner)
			rt, rt_ok := infer_expr_type(ctx, pinfo, locals, right_inner)
			ptr_e := left_inner
			off_e := right_inner
			if lt_ok && lt.kind == .RAWPTR {
				ptr_e = left_inner; off_e = right_inner
			} else if rt_ok && rt.kind == .RAWPTR {
				ptr_e = right_inner; off_e = left_inner
			} else {
				return "", Odin_Type{}, pos_err(pos, "rawptr addition requires a rawptr operand")
			}
			ps, pt, perr := translate_expr(ctx, pinfo, locals, ptr_e, Odin_Type{kind = .RAWPTR})
			if perr != "" { return "", Odin_Type{}, perr }
			if pt.kind != .RAWPTR {
				return "", Odin_Type{}, pos_err(ptr_e.pos, "rawptr addition pointer must have type rawptr")
			}
			os_, ot, oerr := translate_expr(ctx, pinfo, locals, off_e, Odin_Type{kind = .I64})
			if oerr != "" { return "", Odin_Type{}, oerr }
			if ot.kind != .I64 {
				return "", Odin_Type{}, pos_err(off_e.pos, "rawptr addition offset must have type int/i64")
			}
			return fmt.tprintf("(← ptrAdd (%s) (%s))", ps, os_), Odin_Type{kind = .RAWPTR}, ""
		}
	}
	if inner, is_uintptr := unwrap_uintptr(a); is_uintptr {
		if it, iok := infer_expr_type(ctx, pinfo, locals, inner); iok && it.kind == .RAWPTR {
			return translate_expr(ctx, pinfo, locals, inner, Odin_Type{kind = .RAWPTR})
		}
		return "", Odin_Type{}, pos_err(pos, "unsupported uintptr() conversion")
	}
	if it, iok := infer_expr_type(ctx, pinfo, locals, a); iok && it.kind == .RAWPTR {
		return translate_expr(ctx, pinfo, locals, a, Odin_Type{kind = .RAWPTR})
	}
	return "", Odin_Type{}, pos_err(pos, "unsupported rawptr conversion")
}

@(private)
translate_expr :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
	expected: Odin_Type,
) -> (string, Odin_Type, string) {
	if expr == nil {
		return "", Odin_Type{}, "nil expression"
	}
	if .No_Bounds_Check in expr.state_flags {
		record_no_bounds_check_site(ctx, pinfo.file_path, expr.pos.line)
	}

	#partial switch n in expr.derived {
	case ^ast.Paren_Expr:
		inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, expected)
		if err != "" { return "", Odin_Type{}, err }
		return fmt.tprintf("(%s)", inner), t, ""

	case ^ast.Ident:
		if n.name == "nil" {
			if expected.kind == .SLICE {
				if expected.nullable {
					return fmt.tprintf("(none : %s)", lean_type_name(expected)), expected, ""
				}
				return fmt.tprintf("(#[] : %s)", lean_type_name(expected)), expected, ""
			}
			if expected.kind == .HEAP_STRUCT_PTR && expected.nullable {
				return fmt.tprintf("(none : %s)", lean_type_name(expected)), expected, ""
			}
			if expected.kind != .PTR {
				return "", Odin_Type{}, pos_err(expr.pos, "nil literal without pointer type context")
			}
			return fmt.tprintf("(none : %s)", lean_type_name(expected)), expected, ""
		}
		if n.name == "true" || n.name == "false" {
			return n.name, Odin_Type{kind = .BOOL}, ""
		}
		if li, ok := locals[n.name]; ok {
			return local_lean_name(locals, n.name), li.type, ""
		}
		if bv, is_mono_bool := ctx.mono_bools[n.name]; is_mono_bool {
			return bv ? "true" : "false", Odin_Type{kind = .BOOL}, ""
		}
		key := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = n.name})
		if ci, cok := ctx.consts[key]; cok {
			if ci.is_string && ci.expr != nil {
				bs, bok := eval_const_string_bytes(ctx, ci.pkg, ci.expr)
				if !bok {
					return "", Odin_Type{}, pos_err(expr.pos, "unsupported string constant '%s'", n.name)
				}
				return bytes_to_lean_odin_string(bs), Odin_Type{kind = .STRING}, ""
			}
			t := (expected.kind != .INVALID && is_int_kind(expected.kind)) ? expected : ci.type
			val := ci.has_u64 ? i64(ci.val_u64) : ci.val_i64
			return fmt.tprintf("(%d : %s)", val, lean_type_name(t)), t, ""
		}
		if _, is_ro := ctx.ro_arrays[key]; is_ro {
			ro, rerr := resolve_ro_array(ctx, key, expr.pos)
			if rerr != "" { return "", Odin_Type{}, rerr }
			return ro.lean_name, ro.type, ""
		}
		if _, is_et := ctx.enum_tables[key]; is_et {
			et, eterr := resolve_enum_table(ctx, key, expr.pos)
			if eterr != "" { return "", Odin_Type{}, eterr }
			return et.lean_name, et.type, ""
		}
		if _, is_rsg := ctx.ro_string_globals[key]; is_rsg {
			rsg, rerr := resolve_ro_string_global(ctx, key, expr.pos)
			if rerr != "" { return "", Odin_Type{}, rerr }
			return rsg.lean_name, rsg.type, ""
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unknown identifier '%s'", n.name)

	case ^ast.Implicit_Selector_Expr:
		if expected.kind != .ENUM {
			return "", Odin_Type{}, pos_err(expr.pos, "implicit selector '.%s' without enum type context", n.field.name)
		}
		return fmt.tprintf("%s.%s", expected.name, n.field.name), expected, ""

	case ^ast.Selector_Expr:
		if base_id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok {
			if _, is_local := locals[base_id.name]; !is_local {
				tpkg := (base_id.name == ctx.primary_pkg_name) ? "" : base_id.name
				ckey := canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name})
				if ci, cok := ctx.consts[ckey]; cok {
					if ci.is_string && ci.expr != nil {
						bs, bok := eval_const_string_bytes(ctx, ci.pkg, ci.expr)
						if !bok {
							return "", Odin_Type{}, pos_err(expr.pos, "unsupported string constant '%s.%s'", base_id.name, n.field.name)
						}
						return bytes_to_lean_odin_string(bs), Odin_Type{kind = .STRING}, ""
					}
					t := (expected.kind != .INVALID && is_int_kind(expected.kind)) ? expected : ci.type
					val := ci.has_u64 ? i64(ci.val_u64) : ci.val_i64
					return fmt.tprintf("(%d : %s)", val, lean_type_name(t)), t, ""
				}
				if _, is_ro := ctx.ro_arrays[ckey]; is_ro {
					ro, rerr := resolve_ro_array(ctx, ckey, expr.pos)
					if rerr != "" { return "", Odin_Type{}, rerr }
					return ro.lean_name, ro.type, ""
				}
				if _, is_et := ctx.enum_tables[ckey]; is_et {
					et, eterr := resolve_enum_table(ctx, ckey, expr.pos)
					if eterr != "" { return "", Odin_Type{}, eterr }
					return et.lean_name, et.type, ""
				}
				if _, is_rsg := ctx.ro_string_globals[ckey]; is_rsg {
					rsg, rerr := resolve_ro_string_global(ctx, ckey, expr.pos)
					if rerr != "" { return "", Odin_Type{}, rerr }
					return rsg.lean_name, rsg.type, ""
				}
				if es, et, eok := resolve_default_param_expr(ctx, pinfo.pkg, expr); eok {
					return es, et, ""
				}
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported qualified expression '%s.%s'", base_id.name, n.field.name)
			}
		}
		bs, bt, berr := translate_expr(ctx, pinfo, locals, n.expr, Odin_Type{})
		if berr != "" { return "", Odin_Type{}, berr }
		if bt.kind == .HEAP_STRUCT_PTR && !bt.nullable {
			if sinfo, sok := find_struct_info(ctx, bt); sok && sinfo.is_heap_struct {
				for fld in sinfo.fields {
					if fld.name == n.field.name {
						if fld.type.kind == .OPAQUE {
							return "", Odin_Type{}, pos_err(expr.pos, "cannot read opaque field '%s.%s' (unsupported map/dynamic array)", bt.name, n.field.name)
						}
						ptr_expr := fmt.tprintf("(%s).%s", bs, lean_ident(fld.name))
						if is_heap_arr_type(fld.type) {
							ec := new(Odin_Type)
							ec^ = fld.type.elem^
							return ptr_expr, Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = fld.type.arr_len}, ""
						}
						if fld.type.kind == .ENUM {
							einfo, eok := find_enum_by_lean(ctx, fld.type.name)
							if !eok { return "", Odin_Type{}, pos_err(expr.pos, "missing enum info for '%s'", fld.type.name) }
							if einfo.is_backed {
								return "", Odin_Type{}, pos_err(expr.pos, "backed enum '%s' is unsupported in sep-heap struct fields", fld.type.name)
							}
							ms := strings.builder_make()
							fmt.sbprintf(&ms, "(← match (← readByte h %s) with", ptr_expr)
							for v, vi in einfo.variants {
								fmt.sbprintf(&ms, " | (%d : U8) => Result.ok %s.%s", vi, einfo.lean_name, v)
							}
							strings.write_string(&ms, " | _ => Result.ub \"invalid enum byte\")")
							return strings.to_string(ms), fld.type, ""
						}
						if rfn, rok := heap_read_fn(fld.type.kind); rok {
							return fmt.tprintf("(← %s h %s)", rfn, ptr_expr), fld.type, ""
						}
					}
				}
			}
		}
		if bt.kind == .PTR && bt.elem != nil && bt.elem.kind == .STRUCT {
			bs = fmt.tprintf("(← derefMut (%s))", bs)
			bt = bt.elem^
		}
		if bt.kind != .STRUCT {
			return "", Odin_Type{}, pos_err(expr.pos, "field selector '.%s' on non-struct type", n.field.name)
		}
		sinfo, sok := find_struct_info(ctx, bt)
		if !sok {
			return "", Odin_Type{}, pos_err(expr.pos, "internal: missing struct info for '%s'", bt.name)
		}
		for fld in sinfo.fields {
			if fld.name == n.field.name {
				if fld.type.kind == .OPAQUE {
					return "", Odin_Type{}, pos_err(expr.pos, "cannot read opaque field '%s.%s' (unsupported map/dynamic array)", bt.name, n.field.name)
				}
				return fmt.tprintf("(%s).%s", bs, lean_ident(fld.name)), fld.type, ""
			}
		}
		return "", Odin_Type{}, pos_err(expr.pos, "struct '%s' has no field '%s'", bt.name, n.field.name)

	case ^ast.Comp_Lit:
		lit_t := expected
		if n.type != nil {
			resolved, rerr := resolve_comp_lit_type(ctx, pinfo.pkg, n)
			if rerr != "" { return "", Odin_Type{}, rerr }
			lit_t = resolved
		}
		if lit_t.kind == .ARRAY && lit_t.elem != nil {
			if len(n.elems) == 0 {
				return zero_value_lean(lit_t), lit_t, ""
			}
			if len(n.elems) != lit_t.arr_len {
				return "", Odin_Type{}, pos_err(expr.pos, "fixed array literal length mismatch (%d != %d)", len(n.elems), lit_t.arr_len)
			}
			parts := make([]string, len(n.elems))
			for elem, i in n.elems {
				vs, _, verr := translate_expr(ctx, pinfo, locals, elem, lit_t.elem^)
				if verr != "" { return "", Odin_Type{}, verr }
				parts[i] = vs
			}
			return fmt.tprintf("#v[%s]", strings.join(parts, ", ")), lit_t, ""
		}
		if lit_t.kind == .SLICE && lit_t.elem != nil && !lit_t.nullable {
			if len(n.elems) == 0 {
				return fmt.tprintf("(#[] : %s)", lean_type_name(lit_t)), lit_t, ""
			}
			parts := make([]string, len(n.elems))
			for elem, i in n.elems {
				vs, _, verr := translate_expr(ctx, pinfo, locals, elem, lit_t.elem^)
				if verr != "" { return "", Odin_Type{}, verr }
				parts[i] = vs
			}
			return fmt.tprintf("(#[%s] : %s)", strings.join(parts, ", "), lean_type_name(lit_t)), lit_t, ""
		}
		if lit_t.kind != .STRUCT {
			return "", Odin_Type{}, pos_err(expr.pos, "compound literals are only supported for structs and fixed arrays")
		}
		sinfo, sok := find_struct_info(ctx, lit_t)
		if !sok {
			return "", Odin_Type{}, pos_err(expr.pos, "missing struct definition for compound literal")
		}
		if len(n.elems) == 0 {
			return fmt.tprintf("(%s : %s)", "{}", sinfo.lean_name), lit_t, ""
		}
		_, first_is_named := n.elems[0].derived.(^ast.Field_Value)
		if first_is_named {
			parts := make([]string, len(n.elems))
			for elem, i in n.elems {
				fv, ok := elem.derived.(^ast.Field_Value)
				if !ok {
					return "", Odin_Type{}, pos_err(elem.pos, "mixed named/positional struct literal is unsupported")
				}
				fid, fid_ok := fv.field.derived.(^ast.Ident)
				if !fid_ok {
					return "", Odin_Type{}, pos_err(fv.field.pos, "unsupported field name in struct literal")
				}
				ft := Odin_Type{}
				found := false
				for fld in sinfo.fields {
					if fld.name == fid.name { ft = fld.type; found = true; break }
				}
				if !found {
					return "", Odin_Type{}, pos_err(fv.field.pos, "struct '%s' has no field '%s'", sinfo.odin_name, fid.name)
				}
				if ft.kind == .OPAQUE {
					return "", Odin_Type{}, pos_err(fv.field.pos, "cannot initialize opaque field '%s.%s' (unsupported map/dynamic array)", sinfo.odin_name, fid.name)
				}
				vs, _, verr := translate_expr(ctx, pinfo, locals, fv.value, ft)
				if verr != "" { return "", Odin_Type{}, verr }
				parts[i] = fmt.tprintf("%s := %s", lean_ident(fid.name), vs)
			}
			return fmt.tprintf("(%c %s } : %s)", '{', strings.join(parts, ", "), sinfo.lean_name), lit_t, ""
		} else {
			if len(n.elems) != len(sinfo.fields) {
				return "", Odin_Type{}, pos_err(expr.pos, "positional struct literal field count mismatch")
			}
			parts := make([]string, len(n.elems))
			for elem, i in n.elems {
				fld := sinfo.fields[i]
				if fld.type.kind == .OPAQUE {
					return "", Odin_Type{}, pos_err(elem.pos, "cannot initialize opaque field '%s.%s' (unsupported map/dynamic array)", sinfo.odin_name, fld.name)
				}
				vs, _, verr := translate_expr(ctx, pinfo, locals, elem, fld.type)
				if verr != "" { return "", Odin_Type{}, verr }
				parts[i] = fmt.tprintf("%s := %s", lean_ident(fld.name), vs)
			}
			return fmt.tprintf("(%c %s } : %s)", '{', strings.join(parts, ", "), sinfo.lean_name), lit_t, ""
		}

	case ^ast.Deref_Expr:
		if ctx.sep_heap {
			if elem_t, ptr_inner, is_heap := heap_ptr_cast_elem(ctx, pinfo, n.expr); is_heap {
				read_fn, rok := heap_read_fn(elem_t.kind)
				if !rok {
					return "", Odin_Type{}, pos_err(expr.pos, "unsupported heap load element type %v", elem_t.kind)
				}
				li, lok := locals["h"]
				if !lok || li.type.kind != .SEP_HEAP {
					return "", Odin_Type{}, pos_err(expr.pos, "heap dereference requires a SepHeap local 'h'")
				}
				ps, pt, perr := translate_expr(ctx, pinfo, locals, ptr_inner, Odin_Type{kind = .RAWPTR})
				if perr != "" { return "", Odin_Type{}, perr }
				if pt.kind != .RAWPTR {
					return "", Odin_Type{}, pos_err(ptr_inner.pos, "heap dereference pointer must have type rawptr")
				}
				return fmt.tprintf("(← %s h (%s))", read_fn, ps), elem_t, ""
			}
		}
		ps, pt, perr := translate_expr(ctx, pinfo, locals, n.expr, Odin_Type{})
		if perr != "" { return "", Odin_Type{}, perr }
		if ctx.sep_heap && pt.kind == .HEAP_SCALAR_PTR && pt.elem != nil {
			read_fn, rok := heap_read_fn(pt.elem.kind)
			if !rok {
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported heap scalar load element type %v", pt.elem.kind)
			}
			li, lok := locals["h"]
			if !lok || li.type.kind != .SEP_HEAP {
				return "", Odin_Type{}, pos_err(expr.pos, "heap scalar dereference requires a SepHeap local 'h'")
			}
			return fmt.tprintf("(← %s h (%s))", read_fn, ps), pt.elem^, ""
		}
		if pt.kind != .PTR || pt.elem == nil {
			return "", Odin_Type{}, pos_err(expr.pos, "dereference on non-pointer type")
		}
		return fmt.tprintf("(← derefMut (%s))", ps), pt.elem^, ""

	case ^ast.Index_Expr:
		bs, bt, berr := translate_expr(ctx, pinfo, locals, n.expr, Odin_Type{})
		if berr != "" { return "", Odin_Type{}, berr }
		if bt.kind == .PTR && bt.elem != nil && bt.elem.kind == .ARRAY {
			bs = fmt.tprintf("(← derefMut (%s))", bs)
			bt = bt.elem^
		}
		idx_t, iok := infer_expr_type(ctx, pinfo, locals, n.index)
		if !iok { idx_t = Odin_Type{kind = .I64} }
		idxs, actual_idx_t, ierr := translate_expr(ctx, pinfo, locals, n.index, idx_t)
		if ierr != "" { return "", Odin_Type{}, ierr }
		if bt.kind == .HEAP_ARR_PTR && bt.elem != nil {
			read_fn := ""
			if bt.elem.kind == .U64 {
				read_fn = "readArrU64LE"
			} else if bt.elem.kind == .U32 {
				read_fn = "readArrU32LE"
			} else if bt.elem.kind == .U8 {
				read_fn = "readArrByte"
			} else {
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported heap array load element type %v", bt.elem.kind)
			}
			li_h, lok_h := locals["h"]
			if !lok_h || li_h.type.kind != .SEP_HEAP {
				return "", Odin_Type{}, pos_err(expr.pos, "heap array load requires a SepHeap local 'h'")
			}
			if actual_idx_t.kind != .I64 {
				casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .I64}, idxs, n.index.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				idxs = casted
			}
			return fmt.tprintf("(← %s h (%s) %d (%s))", read_fn, bs, bt.arr_len, idxs), bt.elem^, ""
		}
		if bt.kind == .HEAP_BYTE_SLICE {
			li_h, lok_h := locals["h"]
			if !lok_h || li_h.type.kind != .SEP_HEAP {
				return "", Odin_Type{}, pos_err(expr.pos, "heap byte slice load requires a SepHeap local 'h'")
			}
			if actual_idx_t.kind != .I64 {
				casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .I64}, idxs, n.index.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				idxs = casted
			}
			return fmt.tprintf("(← if (%s).2 < (0 : I64) then .ub \"negative heap slice length\" else readArrByte h (%s).1 ((%s).2).toInt.toNat (%s))", bs, bs, bs, idxs), Odin_Type{kind = .U8}, ""
		}
		if bt.kind == .HEAP_I64_SLICE {
			li_h, lok_h := locals["h"]
			if !lok_h || li_h.type.kind != .SEP_HEAP {
				return "", Odin_Type{}, pos_err(expr.pos, "heap i64 slice load requires a SepHeap local 'h'")
			}
			if actual_idx_t.kind != .I64 {
				casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .I64}, idxs, n.index.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				idxs = casted
			}
			return fmt.tprintf("(← readSliceI64LE h (%s).1 (%s).2 (%s))", bs, bs, idxs), Odin_Type{kind = .I64}, ""
		}
		if bt.kind == .ENUM_TABLE && bt.elem != nil {
			if actual_idx_t.kind != .ENUM || actual_idx_t.name != bt.name {
				return "", Odin_Type{}, pos_err(n.index.pos, "enum table index must have enum type '%s'", bt.name)
			}
			return fmt.tprintf("((%s) (%s))", bs, idxs), bt.elem^, ""
		}
		if bt.kind == .ARRAY && bt.elem != nil {
			if actual_idx_t.kind == .U8 || actual_idx_t.kind == .U16 || actual_idx_t.kind == .U32 {
				casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .U64}, idxs, n.index.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				idxs = casted
				actual_idx_t = Odin_Type{kind = .U64}
			}
			if actual_idx_t.kind == .U64 {
				return fmt.tprintf("(← fixedGet (%s) (%s))", bs, idxs), bt.elem^, ""
			} else if actual_idx_t.kind == .I64 {
				return fmt.tprintf("(← fixedGetI64 (%s) (%s))", bs, idxs), bt.elem^, ""
			}
			return "", Odin_Type{}, pos_err(n.index.pos, "array index must be int/i64/uint/u64")
		}
		if (bt.kind == .SLICE || bt.kind == .STRING) && (bt.kind == .STRING || bt.elem != nil) {
			elem_t := bt.kind == .STRING ? Odin_Type{kind = .U8} : bt.elem^
			if actual_idx_t.kind == .U8 || actual_idx_t.kind == .U16 || actual_idx_t.kind == .U32 {
				casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .U64}, idxs, n.index.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				idxs = casted
				actual_idx_t = Odin_Type{kind = .U64}
			}
			if actual_idx_t.kind == .U64 {
				return fmt.tprintf("(← sliceGetU64 (%s) (%s))", bs, idxs), elem_t, ""
			} else if actual_idx_t.kind == .I64 {
				return fmt.tprintf("(← sliceGet (%s) (%s))", bs, idxs), elem_t, ""
			}
			return "", Odin_Type{}, pos_err(n.index.pos, "slice index must be int/i64/uint/u64")
		}
		return "", Odin_Type{}, pos_err(expr.pos, "indexing non-array/non-slice type")

	case ^ast.Slice_Expr:
		if n.interval.kind != .Colon {
			return "", Odin_Type{}, pos_err(expr.pos, "slice interval (:) expressions are unsupported")
		}
		bs, bt, berr := translate_expr(ctx, pinfo, locals, n.expr, Odin_Type{})
		if berr != "" { return "", Odin_Type{}, berr }
		if bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
			lo := "(0 : I64)"
			if n.low != nil {
				ls, _, lerr := translate_expr(ctx, pinfo, locals, n.low, Odin_Type{kind = .I64})
				if lerr != "" { return "", Odin_Type{}, lerr }
				lo = ls
			}
			hi := fmt.tprintf("(%d : I64)", bt.arr_len)
			if n.high != nil {
				hs, _, herr := translate_expr(ctx, pinfo, locals, n.high, Odin_Type{kind = .I64})
				if herr != "" { return "", Odin_Type{}, herr }
				hi = hs
			}
			ec := new(Odin_Type)
			ec^ = Odin_Type{kind = .U8}
			return fmt.tprintf("(← readBytesSlice h (%s) %d (%s) (%s))", bs, bt.arr_len, lo, hi), Odin_Type{kind = .SLICE, elem = ec}, ""
		}
		if bt.kind == .ARRAY && bt.elem != nil {
			lo := "(0 : I64)"
			if n.low != nil {
				ls, _, lerr := translate_expr(ctx, pinfo, locals, n.low, Odin_Type{kind = .I64})
				if lerr != "" { return "", Odin_Type{}, lerr }
				lo = ls
			}
			hi := fmt.tprintf("(%d : I64)", bt.arr_len)
			if n.high != nil {
				hs, _, herr := translate_expr(ctx, pinfo, locals, n.high, Odin_Type{kind = .I64})
				if herr != "" { return "", Odin_Type{}, herr }
				hi = hs
			}
			ec := new(Odin_Type)
			ec^ = bt.elem^
			return fmt.tprintf("(← sliceSub ((%s).toArray) (%s) (%s))", bs, lo, hi), Odin_Type{kind = .SLICE, elem = ec}, ""
		}
		if bt.kind != .SLICE && bt.kind != .STRING {
			return "", Odin_Type{}, pos_err(expr.pos, "sub-slicing is only supported on slices and strings")
		}
		if bt.kind == .SLICE && bt.nullable {
			bs = fmt.tprintf("(← derefMut (%s))", bs)
			bt.nullable = false
		}
		lo := ""
		if n.low == nil {
			lo = "(0 : I64)"
		} else {
			ls, _, lerr := translate_expr(ctx, pinfo, locals, n.low, Odin_Type{kind = .I64})
			if lerr != "" { return "", Odin_Type{}, lerr }
			lo = ls
		}
		hi := ""
		if n.high == nil {
			hi = fmt.tprintf("(← sliceLen (%s))", bs)
		} else {
			hs, _, herr := translate_expr(ctx, pinfo, locals, n.high, Odin_Type{kind = .I64})
			if herr != "" { return "", Odin_Type{}, herr }
			hi = hs
		}
		return fmt.tprintf("(← sliceSub (%s) (%s) (%s))", bs, lo, hi), bt, ""

	case ^ast.Basic_Lit:
		#partial switch n.tok.kind {
		case .Integer:
			t := expected
			if t.kind == .INVALID {
				t = Odin_Type{kind = .I64}
			}
			if t.kind == .U64 || t.kind == .U32 || t.kind == .U16 || t.kind == .U8 {
				uv, ok := strconv.parse_u64(n.tok.text)
				if !ok {
					return "", Odin_Type{}, pos_err(expr.pos, "cannot parse unsigned literal '%s'", n.tok.text)
				}
				return fmt.tprintf("(%d : %s)", uv, lean_type_name(t)), t, ""
			}
			if t.kind == .F64 {
				return fmt.tprintf("(%s.0 : OdinFloat64)", n.tok.text), t, ""
			}
			val, ok := strconv.parse_i64(n.tok.text)
			if !ok {
				return "", Odin_Type{}, pos_err(expr.pos, "cannot parse integer literal '%s'", n.tok.text)
			}
			return fmt.tprintf("(%d : %s)", val, lean_type_name(t)), t, ""

		case .Float:
			return fmt.tprintf("(%s : OdinFloat64)", n.tok.text), Odin_Type{kind = .F64}, ""

		case .String:
			bytes, pok := parse_string_bytes(n.tok.text)
			if !pok {
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported string literal %s", n.tok.text)
			}
			return bytes_to_lean_odin_string(bytes), Odin_Type{kind = .STRING}, ""

		case .Rune:
			ch, ok := parse_rune_byte(n.tok.text)
			if !ok {
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported rune literal %s", n.tok.text)
			}
			t := expected.kind != .INVALID ? expected : Odin_Type{kind = .U8}
			return fmt.tprintf("(%d : %s)", ch, lean_type_name(t)), t, ""
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unsupported literal %s", n.tok.text)

	case ^ast.Ternary_If_Expr:
		cs, _, cerr := translate_expr(ctx, pinfo, locals, n.cond, Odin_Type{kind = .BOOL})
		if cerr != "" { return "", Odin_Type{}, cerr }
		res_t := expected
		if res_t.kind == .INVALID {
			if xt, ok := infer_expr_type(ctx, pinfo, locals, n.x); ok {
				res_t = xt
			} else if yt, yok := infer_expr_type(ctx, pinfo, locals, n.y); yok {
				res_t = yt
			}
		}
		xs, xt, xerr := translate_expr(ctx, pinfo, locals, n.x, res_t)
		if xerr != "" { return "", Odin_Type{}, xerr }
		ys, yt, yerr := translate_expr(ctx, pinfo, locals, n.y, xt)
		if yerr != "" { return "", Odin_Type{}, yerr }
		if !types_equal(xt, yt) {
			return "", Odin_Type{}, pos_err(expr.pos, "ternary branch type mismatch")
		}
		if strings.contains(xs, "←") || strings.contains(ys, "←") {
			return fmt.tprintf("(← (if %s then (do pure (%s)) else (do pure (%s))))", cs, xs, ys), xt, ""
		}
		return fmt.tprintf("(if %s then %s else %s)", cs, xs, ys), xt, ""

	case ^ast.Type_Cast:
		to_t, terr := resolve_type_expr(ctx, pinfo.pkg, n.type)
		if terr != "" { return "", Odin_Type{}, terr }
		if to_t.kind == .RAWPTR {
			if !ctx.sep_heap {
				return "", Odin_Type{}, pos_err(expr.pos, "rawptr casts are only supported in sep-heap mode")
			}
			return translate_rawptr_conv(ctx, pinfo, locals, n.expr, expr.pos)
		}
		if n.tok.kind == .Transmute {
			// transmute([8]u8)u64le(v) -> u64ToLEBytes v
			if to_t.kind == .ARRAY && to_t.arr_len == 8 && to_t.elem != nil && to_t.elem.kind == .U8 {
				if call, is_call := ast.unparen_expr(n.expr).derived.(^ast.Call_Expr); is_call && len(call.args) == 1 {
					if cid, cid_ok := ast.unparen_expr(call.expr).derived.(^ast.Ident); cid_ok && cid.name == "u64le" {
						vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[0], Odin_Type{kind = .U64})
						if verr != "" { return "", Odin_Type{}, verr }
						if vt.kind != .U64 {
							return "", Odin_Type{}, pos_err(call.args[0].pos, "u64le() argument must have type u64")
						}
						return fmt.tprintf("(u64ToLEBytes (%s))", vs), to_t, ""
					}
				}
			}
			// transmute([]u8)s where s : string -> identity on Array UInt8
			if to_t.kind == .SLICE && to_t.elem != nil && to_t.elem.kind == .U8 {
				inferred, iok := infer_expr_type(ctx, pinfo, locals, n.expr)
				inner, from_t, ierr := translate_expr(ctx, pinfo, locals, n.expr, iok ? inferred : Odin_Type{kind = .STRING})
				if ierr != "" { return "", Odin_Type{}, ierr }
				if from_t.kind == .STRING {
					return fmt.tprintf("(%s : OdinSlice U8)", inner), to_t, ""
				}
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported transmute from %v to []u8", from_t.kind)
			}
			// transmute(f64)u where u : u64 -> u64BitsToF64 u
			if to_t.kind == .F64 {
				inferred, iok := infer_expr_type(ctx, pinfo, locals, n.expr)
				inner, from_t, ierr := translate_expr(ctx, pinfo, locals, n.expr, iok ? inferred : Odin_Type{kind = .U64})
				if ierr != "" { return "", Odin_Type{}, ierr }
				if from_t.kind == .U64 {
					pinfo.uses_f64 = true
					return fmt.tprintf("(u64BitsToF64 (%s))", inner), to_t, ""
				}
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported transmute from %v to f64", from_t.kind)
			}
			return "", Odin_Type{}, pos_err(expr.pos, "unsupported transmute to %v", to_t.kind)
		}
		if _, is_lit := ast.unparen_expr(n.expr).derived.(^ast.Basic_Lit); is_lit {
			return translate_expr(ctx, pinfo, locals, n.expr, to_t)
		}
		inferred, iok := infer_expr_type(ctx, pinfo, locals, n.expr)
		inner, from_t, ierr := translate_expr(ctx, pinfo, locals, n.expr, iok ? inferred : to_t)
		if ierr != "" { return "", Odin_Type{}, ierr }
		if from_t.kind == .ENUM {
			if einfo, eok := find_enum_by_lean(ctx, from_t.name); eok && einfo.is_backed {
				inner = fmt.tprintf("((%s).raw)", inner)
				from_t = einfo.backing_type
			}
		}
		if from_t.kind == .F64 || to_t.kind == .F64 { pinfo.uses_f64 = true }
		casted, cerr := emit_scalar_cast(from_t, to_t, inner, expr.pos)
		if cerr != "" { return "", Odin_Type{}, cerr }
		return casted, to_t, ""

	case ^ast.Unary_Expr:
		#partial switch n.op.kind {
		case .Not:
			inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, Odin_Type{kind = .BOOL})
			if err != "" { return "", Odin_Type{}, err }
			return fmt.tprintf("(!(%s))", inner), t, ""
		case .Sub:
			inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, expected)
			if err != "" { return "", Odin_Type{}, err }
			return fmt.tprintf("(-(%s))", inner), t, ""
		case .Xor:
			inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, expected)
			if err != "" { return "", Odin_Type{}, err }
			return fmt.tprintf("(~~~(%s))", inner), t, ""
		case .And:
			if ctx.sep_heap {
				inner := ast.unparen_expr(n.expr)
				if id, is_id := inner.derived.(^ast.Ident); is_id {
					if li, lok := locals[id.name]; lok && (li.type.kind == .HEAP_ARR_PTR || li.type.kind == .HEAP_STRUCT_PTR) {
						return local_lean_name(locals, id.name), li.type, ""
					}
					rkey := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
					if ptr_name, rok := pinfo.ro_ptrs[rkey]; rok {
						ro := ctx.ro_arrays[rkey]
						ec := new(Odin_Type)
						ec^ = ro.type.elem^
						return ptr_name, Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = ro.type.arr_len}, ""
					}
					if sptr_name, srok := pinfo.ro_struct_ptrs[rkey]; srok {
						rs := ctx.ro_structs[rkey]
						return sptr_name, Odin_Type{kind = .HEAP_STRUCT_PTR, name = rs.struct_type.name, pkg = rs.struct_type.pkg}, ""
					}
				} else if sel, is_sel := inner.derived.(^ast.Selector_Expr); is_sel {
					if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
						if _, is_local := locals[pid.name]; !is_local {
							tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
							rkey := canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
							if ptr_name, rok := pinfo.ro_ptrs[rkey]; rok {
								ro := ctx.ro_arrays[rkey]
								ec := new(Odin_Type)
								ec^ = ro.type.elem^
								return ptr_name, Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = ro.type.arr_len}, ""
							}
							if sptr_name, srok := pinfo.ro_struct_ptrs[rkey]; srok {
								rs := ctx.ro_structs[rkey]
								return sptr_name, Odin_Type{kind = .HEAP_STRUCT_PTR, name = rs.struct_type.name, pkg = rs.struct_type.pkg}, ""
							}
						}
					}
					bs, bt, berr := translate_expr(ctx, pinfo, locals, sel.expr, Odin_Type{})
					if berr != "" { return "", Odin_Type{}, berr }
					if bt.kind == .HEAP_STRUCT_PTR {
						if sinfo, sok := find_struct_info(ctx, bt); sok && sinfo.is_heap_struct {
							for fld in sinfo.fields {
								if fld.name == sel.field.name && is_heap_arr_type(fld.type) {
									ec := new(Odin_Type)
									ec^ = fld.type.elem^
									ft := Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = fld.type.arr_len}
									if bt.nullable {
										return fmt.tprintf("(← match %s with | some __s => .ok __s.%s | none => .ub \"nil pointer dereference\")", bs, lean_ident(fld.name)), ft, ""
									}
									return fmt.tprintf("(%s).%s", bs, lean_ident(fld.name)), ft, ""
								}
							}
						}
					}
				}
			}
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unsupported unary operator '%s'", n.op.text)

	case ^ast.Binary_Expr:
		#partial switch n.op.kind {
		case .Cmp_And, .Cmp_Or:
			ls, _, lerr := translate_expr(ctx, pinfo, locals, n.left, Odin_Type{kind = .BOOL})
			if lerr != "" { return "", Odin_Type{}, lerr }
			rs, _, rerr := translate_expr(ctx, pinfo, locals, n.right, Odin_Type{kind = .BOOL})
			if rerr != "" { return "", Odin_Type{}, rerr }
			if strings.contains(rs, "←") {
				if n.op.kind == .Cmp_And {
					if rbin, rbin_ok := ast.unparen_expr(n.right).derived.(^ast.Binary_Expr); rbin_ok &&
						(rbin.op.kind == .Lt || rbin.op.kind == .Lt_Eq || rbin.op.kind == .Gt || rbin.op.kind == .Gt_Eq) {
						return fmt.tprintf("(← (if %s then (do pure (decide (%s))) else pure false))", ls, rs), Odin_Type{kind = .BOOL}, ""
					}
					return fmt.tprintf("(← (if %s then (do pure (%s)) else pure false))", ls, rs), Odin_Type{kind = .BOOL}, ""
				}
				return fmt.tprintf("(← (if %s then pure true else (do pure (%s))))", ls, rs), Odin_Type{kind = .BOOL}, ""
			}
			op := n.op.kind == .Cmp_And ? "&&" : "||"
			return fmt.tprintf("(%s %s %s)", ls, op, rs), Odin_Type{kind = .BOOL}, ""

		case .Cmp_Eq, .Not_Eq, .Lt, .Lt_Eq, .Gt, .Gt_Eq:
			operand_t, has_t := infer_expr_type(ctx, pinfo, locals, n.left)
			if !has_t {
				operand_t, has_t = infer_expr_type(ctx, pinfo, locals, n.right)
			}
			if !has_t {
				return "", Odin_Type{}, pos_err(expr.pos, "cannot infer comparison operand types")
			}
			ls, lt, lerr := translate_expr(ctx, pinfo, locals, n.left, operand_t)
			if lerr != "" { return "", Odin_Type{}, lerr }
			rs, rt, rerr := translate_expr(ctx, pinfo, locals, n.right, lt)
			if rerr != "" { return "", Odin_Type{}, rerr }
			if !types_equal(lt, rt) {
				return "", Odin_Type{}, pos_err(expr.pos, "mismatched comparison operand types")
			}
			if lt.kind == .PTR || (lt.kind == .HEAP_STRUCT_PTR && lt.nullable) || (lt.kind == .SLICE && lt.nullable) {
				if n.op.kind != .Cmp_Eq && n.op.kind != .Not_Eq {
					return "", Odin_Type{}, pos_err(expr.pos, "ordering comparison on pointers is unsupported")
				}
				left_id, lok := ast.unparen_expr(n.left).derived.(^ast.Ident)
				right_id, rok := ast.unparen_expr(n.right).derived.(^ast.Ident)
				if lok && left_id.name == "nil" {
					fn := n.op.kind == .Cmp_Eq ? "isNone" : "isSome"
					return fmt.tprintf("(%s).%s", rs, fn), Odin_Type{kind = .BOOL}, ""
				}
				if rok && right_id.name == "nil" {
					fn := n.op.kind == .Cmp_Eq ? "isNone" : "isSome"
					return fmt.tprintf("(%s).%s", ls, fn), Odin_Type{kind = .BOOL}, ""
				}
				return "", Odin_Type{}, pos_err(expr.pos, "pointer equality only supports nil checks")
			}
			if type_contains_opaque(ctx, lt) || type_contains_opaque(ctx, rt) {
				return "", Odin_Type{}, pos_err(expr.pos, "comparison on type containing opaque map/dynamic-array field is unsupported")
			}
			if lt.kind == .STRING && (n.op.kind == .Lt || n.op.kind == .Lt_Eq || n.op.kind == .Gt || n.op.kind == .Gt_Eq) {
				op := ""
				#partial switch n.op.kind {
				case .Lt:    op = "<"
				case .Lt_Eq: op = "<="
				case .Gt:    op = ">"
				case .Gt_Eq: op = ">="
				}
				return fmt.tprintf("(odinStringCompare (%s) (%s) %s (0 : I64))", ls, rs, op), Odin_Type{kind = .BOOL}, ""
			}
			op := ""
			#partial switch n.op.kind {
			case .Cmp_Eq: op = "=="
			case .Not_Eq: op = "!="
			case .Lt:     op = "<"
			case .Lt_Eq:  op = "<="
			case .Gt:     op = ">"
			case .Gt_Eq:  op = ">="
			}
			return fmt.tprintf("(%s %s %s)", ls, op, rs), Odin_Type{kind = .BOOL}, ""

		case .Shl, .Shr:
			t := expected
			if t.kind == .INVALID {
				inferred, ok := infer_expr_type(ctx, pinfo, locals, n.left)
				t = ok ? inferred : Odin_Type{kind = .I64}
			}
			ls, _, lerr := translate_expr(ctx, pinfo, locals, n.left, t)
			if lerr != "" { return "", Odin_Type{}, lerr }
			rt_inferred, rok := infer_expr_type(ctx, pinfo, locals, n.right)
			rs, rt, rerr := translate_expr(ctx, pinfo, locals, n.right, rok ? rt_inferred : t)
			if rerr != "" { return "", Odin_Type{}, rerr }
			if !types_equal(t, rt) {
				casted, cerr := emit_scalar_cast(rt, t, rs, n.right.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				rs = casted
			}
			res_s, serr := emit_shift_op(t, n.op.kind == .Shl, ls, rs, expr.pos)
			if serr != "" { return "", Odin_Type{}, serr }
			return res_s, t, ""

		case .Add, .Sub, .Mul, .Quo, .Mod, .And, .Or, .Xor:
			t := expected
			if t.kind == .INVALID {
				inferred, ok := infer_expr_type(ctx, pinfo, locals, expr)
				t = ok ? inferred : Odin_Type{kind = .I64}
			}
			ls, _, lerr := translate_expr(ctx, pinfo, locals, n.left, t)
			if lerr != "" { return "", Odin_Type{}, lerr }
			rs, _, rerr := translate_expr(ctx, pinfo, locals, n.right, t)
			if rerr != "" { return "", Odin_Type{}, rerr }
			if n.op.kind == .Quo || n.op.kind == .Mod {
				res_s, serr := emit_div_op(t, n.op.kind == .Mod, ls, rs, expr.pos)
				if serr != "" { return "", Odin_Type{}, serr }
				return res_s, t, ""
			}
			op := ""
			#partial switch n.op.kind {
			case .Add: op = "+"
			case .Sub: op = "-"
			case .Mul: op = "*"
			case .And: op = "&&&"
			case .Or:  op = "|||"
			case .Xor: op = "^^^"
			}
			return fmt.tprintf("(%s %s %s)", ls, op, rs), t, ""
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unsupported binary operator '%s'", n.op.text)

	case ^ast.Call_Expr:
		return translate_call_expr(ctx, pinfo, locals, n, expected)
	}

	return "", Odin_Type{}, pos_err(expr.pos, "unsupported expression %T", expr.derived)
}

@(private)
translate_scalar_conv :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	arg: ^ast.Expr,
	to_t: Odin_Type,
	pos: tokenizer.Pos,
) -> (string, Odin_Type, string) {
	if _, is_lit := ast.unparen_expr(arg).derived.(^ast.Basic_Lit); is_lit {
		return translate_expr(ctx, pinfo, locals, arg, to_t)
	}
	inferred, iok := infer_expr_type(ctx, pinfo, locals, arg)
	inner, from_t, ierr := translate_expr(ctx, pinfo, locals, arg, iok ? inferred : to_t)
	if ierr != "" { return "", Odin_Type{}, ierr }
	if from_t.kind == .ENUM {
		l_inner, l_t, l_err := lower_enum_cast_source(ctx, from_t, to_t, inner, pos)
		if l_err != "" { return "", Odin_Type{}, l_err }
		inner, from_t = l_inner, l_t
	}
	if from_t.kind == .F64 || to_t.kind == .F64 { pinfo.uses_f64 = true }
	casted, cerr := emit_scalar_cast(from_t, to_t, inner, pos)
	if cerr != "" { return "", Odin_Type{}, cerr }
	return casted, to_t, ""
}

@(private)
translate_call_expr :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	n: ^ast.Call_Expr,
	expected: Odin_Type,
) -> (string, Odin_Type, string) {
	ce := ast.unparen_expr(n.expr)
	if id, id_ok := ce.derived.(^ast.Ident); id_ok {
		if id.name == "rawptr" || id.name == "uintptr" {
			if !ctx.sep_heap {
				return "", Odin_Type{}, pos_err(n.pos, "%s conversions are only supported in sep-heap mode", id.name)
			}
			if id.name == "uintptr" {
				return "", Odin_Type{}, pos_err(n.pos, "uintptr() is only supported inside a rawptr addition")
			}
			if len(n.args) != 1 {
				return "", Odin_Type{}, pos_err(n.pos, "rawptr conversion expects 1 argument")
			}
			return translate_rawptr_conv(ctx, pinfo, locals, n.args[0], n.pos)
		}
		// Scalar type conversions: `u64(x)`, `f64(x)`, `i64(x)`, etc.
		switch id.name {
		case "bool", "u8", "byte", "i8", "u16", "i16", "i32", "rune", "u32", "i64", "int", "u64", "uint", "i128", "u128", "f64":
			if len(n.args) != 1 {
				return "", Odin_Type{}, pos_err(n.pos, "type conversion expects 1 argument")
			}
			to_t, _ := resolve_type_expr(ctx, pinfo.pkg, ce)
			return translate_scalar_conv(ctx, pinfo, locals, n.args[0], to_t, n.pos)

		case "string":
			if len(n.args) != 1 {
				return "", Odin_Type{}, pos_err(n.pos, "string() expects 1 argument")
			}
			inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
			inner, from_t, ierr := translate_expr(ctx, pinfo, locals, n.args[0], iok ? inferred : Odin_Type{})
			if ierr != "" { return "", Odin_Type{}, ierr }
			if from_t.kind != .STRING && !(from_t.kind == .SLICE && from_t.elem != nil && from_t.elem^.kind == .U8) {
				return "", Odin_Type{}, pos_err(n.pos, "string() argument must be a string or []u8")
			}
			return fmt.tprintf("(%s : OdinString)", inner), Odin_Type{kind = .STRING}, ""
		}
		// Backed enum conversion: `Kind(b)`
		ekey := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
		if einfo, is_enum := ctx.enums[ekey]; is_enum && einfo.is_backed && len(n.args) == 1 {
			rinfo, rerr := resolve_enum(ctx, ekey, n.pos)
			if rerr != "" { return "", Odin_Type{}, rerr }
			inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
			inner, from_t, ierr := translate_expr(ctx, pinfo, locals, n.args[0], iok ? inferred : rinfo.backing_type)
			if ierr != "" { return "", Odin_Type{}, ierr }
			casted, cerr := emit_scalar_cast(from_t, rinfo.backing_type, inner, n.pos)
			if cerr != "" { return "", Odin_Type{}, cerr }
			et := Odin_Type{kind = .ENUM, name = rinfo.lean_name, pkg = rinfo.pkg}
			return fmt.tprintf("({{ raw := (%s) }} : %s)", casted, rinfo.lean_name), et, ""
		}
		switch id.name {

		case "len":
			if len(n.args) != 1 {
				return "", Odin_Type{}, pos_err(n.pos, "len() expects 1 argument")
			}
			inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
			if !iok { return "", Odin_Type{}, pos_err(n.args[0].pos, "cannot infer len() argument type") }
			as, at, aerr := translate_expr(ctx, pinfo, locals, n.args[0], inferred)
			if aerr != "" { return "", Odin_Type{}, aerr }
			if at.kind == .SLICE || at.kind == .STRING {
				return fmt.tprintf("(← sliceLen (%s))", as), Odin_Type{kind = .I64}, ""
			}
			if at.kind == .HEAP_BYTE_SLICE || at.kind == .HEAP_I64_SLICE {
				return fmt.tprintf("(%s).2", as), Odin_Type{kind = .I64}, ""
			}
			if at.kind == .ARRAY || at.kind == .HEAP_ARR_PTR {
				return fmt.tprintf("(%d : I64)", at.arr_len), Odin_Type{kind = .I64}, ""
			}
			return "", Odin_Type{}, pos_err(n.pos, "unsupported len() argument type")

		case "max", "min":
			if len(n.args) == 1 {
				t, terr := resolve_type_expr(ctx, pinfo.pkg, n.args[0])
				if terr != "" { return "", Odin_Type{}, terr }
				if t.kind == .I64 {
					val := id.name == "max" ? "(Int64.ofInt i64MaxInt)" : "(Int64.ofInt i64MinInt)"
					return val, t, ""
				}
				if t.kind == .U64 {
					val := id.name == "max" ? "(18446744073709551615 : U64)" : "(0 : U64)"
					return val, t, ""
				}
				if t.kind == .U128 {
					val := id.name == "max" ? "(U128.ofNat u128MaxNat)" : "(0 : U128)"
					return val, t, ""
				}
				return "", Odin_Type{}, pos_err(n.pos, "unsupported min/max type")
			} else if len(n.args) == 2 {
				t := expected
				if t.kind == .INVALID {
					inferred, ok := infer_expr_type(ctx, pinfo, locals, n.args[0])
					if !ok { return "", Odin_Type{}, pos_err(n.pos, "cannot infer min/max operand type") }
					t = inferred
				}
				if t.kind != .I64 {
					return "", Odin_Type{}, pos_err(n.pos, "2-arg min/max only supported on i64/int")
				}
				a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], t)
				if e0 != "" { return "", Odin_Type{}, e0 }
				a1, _, e1 := translate_expr(ctx, pinfo, locals, n.args[1], t)
				if e1 != "" { return "", Odin_Type{}, e1 }
				fn := id.name == "min" ? "odinMinI64" : "odinMaxI64"
				return fmt.tprintf("(%s (%s) (%s))", fn, a0, a1), t, ""
			}

		case "clamp":
			if len(n.args) == 3 {
				a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I64})
				if e0 != "" { return "", Odin_Type{}, e0 }
				a1, _, e1 := translate_expr(ctx, pinfo, locals, n.args[1], t0)
				if e1 != "" { return "", Odin_Type{}, e1 }
				a2, _, e2 := translate_expr(ctx, pinfo, locals, n.args[2], t0)
				if e2 != "" { return "", Odin_Type{}, e2 }
				return fmt.tprintf("(odinClampI64 (%s) (%s) (%s))", a0, a1, a2), t0, ""
			}

		case "abs":
			if len(n.args) == 1 {
				a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I64})
				if e0 != "" { return "", Odin_Type{}, e0 }
				return fmt.tprintf("(odinAbsI64 (%s))", a0), t0, ""
			}
		}

		if ctx.sep_heap && id.name == "load64" && len(n.args) == 1 {
			if arr_name, is_stack := load64_stack_array_name(locals, n.args[0]); is_stack {
				parts := make([]string, 8)
				for i in 0 ..< 8 {
					parts[i] = fmt.tprintf("(← fixedGetI64 (%s) ((%d : I64)))", local_lean_name(locals, arr_name), i)
				}
				return fmt.tprintf("(packU64LE %s)", strings.join(parts, " ")), Odin_Type{kind = .U64}, ""
			}
		}

		if pinfo.inlining_procs[id.name] {
			return "", Odin_Type{}, pos_err(n.pos, "recursive local procedure '%s' is unsupported (fail-closed)", id.name)
		}
		if lpp, is_lpp := pinfo.local_pure_procs[id.name]; is_lpp {
			if _, is_loc := locals[id.name]; is_loc {
				return "", Odin_Type{}, pos_err(n.pos, "local variable '%s' shadows local procedure", id.name)
			}
			call_lean, cerr := build_user_call_str(ctx, pinfo, locals, lpp, n.args, n.pos)
			if cerr != "" { return "", Odin_Type{}, cerr }
			return call_lean, lpp.ret_type, ""
		}

		callee_key := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
		if _, found_proc := ctx.procs[callee_key]; !found_proc && len(n.args) == 1 {
			if _, is_td := ctx.type_defs[callee_key]; is_td {
				if td_t, td_err := resolve_named_type(ctx, pinfo.pkg, id.name, n.pos); td_err == "" && (is_int_kind(td_t.kind) || td_t.kind == .BOOL) {
					return translate_scalar_conv(ctx, pinfo, locals, n.args[0], td_t, n.pos)
				}
			}
		}
		return emit_user_call(ctx, pinfo, locals, callee_key, n.args, n.pos)
	}

	if sel, sok := ce.derived.(^ast.Selector_Expr); sok {
		pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
		if !pok {
			if _, is_pt := ce.derived.(^ast.Pointer_Type); is_pt && ctx.sep_heap && len(n.args) == 1 {
		rt, rerr := resolve_type_expr(ctx, pinfo.pkg, ce)
		if rerr == "" && rt.kind == .PTR && rt.elem != nil && is_heap_arr_type(rt.elem^) {
			ec := new(Odin_Type)
			ec^ = rt.elem.elem^
			target_t := Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = rt.elem.arr_len}
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], target_t)
			if e0 != "" { return "", Odin_Type{}, e0 }
			if types_equal(t0, target_t) {
				return a0, target_t, ""
			}
		}
	}

	return "", Odin_Type{}, pos_err(n.pos, "unsupported indirect call")
		}
		if pid.name == "intrinsics" && sel.field.name == "unaligned_load" {
			if len(n.args) == 1 {
				if slice_expr, off_expr, slice_pok := slice_unaligned_load_parts(ctx, pinfo, n.args[0]); slice_pok {
					if slice_t, slice_sok := infer_expr_type(ctx, pinfo, locals, slice_expr); slice_sok && is_slice_u8_or_string(slice_t) {
						ss, st, serr := translate_expr(ctx, pinfo, locals, slice_expr, slice_t)
						if serr != "" { return "", Odin_Type{}, serr }
						if !is_slice_u8_or_string(st) {
							return "", Odin_Type{}, pos_err(slice_expr.pos, "intrinsics.unaligned_load raw_data argument must be a []u8 slice or string")
						}
						os_, ot, oerr := translate_expr(ctx, pinfo, locals, off_expr, Odin_Type{kind = .I64})
						if oerr != "" { return "", Odin_Type{}, oerr }
						if ot.kind != .I64 {
							casted, cerr := emit_scalar_cast(ot, Odin_Type{kind = .I64}, os_, off_expr.pos)
							if cerr != "" { return "", Odin_Type{}, cerr }
							os_ = casted
						}
						return fmt.tprintf("(← sliceLoadU64LE (%s) (%s))", ss, os_), Odin_Type{kind = .U64}, ""
					}
				}
			}
			if !ctx.sep_heap {
				return "", Odin_Type{}, pos_err(n.pos, "intrinsics.unaligned_load is only supported in sep-heap mode")
			}
			if len(n.args) != 1 {
				return "", Odin_Type{}, pos_err(n.pos, "intrinsics.unaligned_load expects 1 argument")
			}
			elem_t, ptr_inner, cok := heap_ptr_cast_elem(ctx, pinfo, n.args[0])
			if !cok {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "intrinsics.unaligned_load requires a (^T)(ptr) argument")
			}
			read_fn, rok := heap_read_fn(elem_t.kind)
			if !rok {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "unsupported heap load element type %v", elem_t.kind)
			}
			li, lok := locals["h"]
			if !lok || li.type.kind != .SEP_HEAP {
				return "", Odin_Type{}, pos_err(n.pos, "intrinsics.unaligned_load requires a SepHeap local 'h'")
			}
			ps, pt, perr := translate_expr(ctx, pinfo, locals, ptr_inner, Odin_Type{kind = .RAWPTR})
			if perr != "" { return "", Odin_Type{}, perr }
			if pt.kind != .RAWPTR {
				return "", Odin_Type{}, pos_err(ptr_inner.pos, "heap load pointer must have type rawptr")
			}
			return fmt.tprintf("(← %s h (%s))", read_fn, ps), elem_t, ""
		}
		if pid.name == "intrinsics" && sel.field.name == "unaligned_store" {
			return "", Odin_Type{}, pos_err(n.pos, "intrinsics.unaligned_store is only supported as a statement")
		}
		// Whitelisted pure stdlib/intrinsics
		if pid.name == "intrinsics" && sel.field.name == "count_leading_zeros" && len(n.args) == 1 {
			inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], iok ? inferred : expected)
			if e0 != "" { return "", Odin_Type{}, e0 }
			#partial switch t0.kind {
			case .U8:  return fmt.tprintf("(u8Clz (%s))", a0), Odin_Type{kind = .U8}, ""
			case .U32: return fmt.tprintf("(u32Clz (%s))", a0), Odin_Type{kind = .U32}, ""
			case .U64: return fmt.tprintf("(u64Clz (%s))", a0), Odin_Type{kind = .U64}, ""
			}
			return "", Odin_Type{}, pos_err(n.args[0].pos, "intrinsics.count_leading_zeros only supports u8, u32, u64")
		}
		if pid.name == "intrinsics" && sel.field.name == "saturating_add" && len(n.args) == 2 {
			a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			a1, _, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			return fmt.tprintf("(← i64SaturatingAdd (%s) (%s))", a0, a1), Odin_Type{kind = .I64}, ""
		}
		if pid.name == "intrinsics" && sel.field.name == "overflow_mul" && len(n.args) == 2 {
			a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			a1, _, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .I64}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(← i64OverflowMul (%s) (%s))", a0, a1), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "math" && sel.field.name == "is_nan" && len(n.args) == 1 {
			a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .F64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			return fmt.tprintf("(odinFloatIsNaN (%s))", a0), Odin_Type{kind = .BOOL}, ""
		}
		if pid.name == "strings" && sel.field.name == "compare" && len(n.args) == 2 {
			a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			a1, _, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			return fmt.tprintf("(odinStringCompare (%s) (%s))", a0, a1), Odin_Type{kind = .I64}, ""
		}
		if pid.name == "strings" && sel.field.name == "index_byte" && len(n.args) == 2 {
			a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			a1, _, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .U8})
			if e1 != "" { return "", Odin_Type{}, e1 }
			return fmt.tprintf("(← odinStringIndexByte (%s) (%s))", a0, a1), Odin_Type{kind = .I64}, ""
		}
		if pid.name == "strings" && sel.field.name == "last_index_byte" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.last_index_byte first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .U8})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .U8 { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.last_index_byte second argument must have type u8") }
			return fmt.tprintf("(← odinStringLastIndexByte (%s) (%s))", a0, a1), Odin_Type{kind = .I64}, ""
		}
		if pid.name == "strings" && sel.field.name == "index" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.index first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.index second argument must have type string") }
			return fmt.tprintf("(← odinStringIndex (%s) (%s))", a0, a1), Odin_Type{kind = .I64}, ""
		}
		if pid.name == "strings" && sel.field.name == "last_index" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.last_index first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.last_index second argument must have type string") }
			return fmt.tprintf("(← odinStringLastIndex (%s) (%s))", a0, a1), Odin_Type{kind = .I64}, ""
		}
		if pid.name == "strings" && sel.field.name == "has_prefix" && len(n.args) == 2 && is_builtin_strings_proc(ctx, "has_prefix") {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.has_prefix first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.has_prefix second argument must have type string") }
			return fmt.tprintf("(odinStringHasPrefix (%s) (%s))", a0, a1), Odin_Type{kind = .BOOL}, ""
		}
		if pid.name == "strings" && sel.field.name == "contains" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.contains first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.contains second argument must have type string") }
			return fmt.tprintf("(← odinStringContains (%s) (%s))", a0, a1), Odin_Type{kind = .BOOL}, ""
		}
		if pid.name == "strings" && sel.field.name == "to_upper" && (len(n.args) == 1 || (len(n.args) == 2 && is_erased_alloc_arg(pinfo, n.args[1]))) {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.to_upper first argument must have type string") }
			return fmt.tprintf("(← odinStringToUpper (%s))", a0), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "to_lower" && (len(n.args) == 1 || (len(n.args) == 2 && is_erased_alloc_arg(pinfo, n.args[1]))) {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.to_lower first argument must have type string") }
			return fmt.tprintf("(← odinStringToLower (%s))", a0), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "fmt" && (sel.field.name == "tprintf" || sel.field.name == "aprintf") {
			return translate_fmt_tprintf(ctx, pinfo, locals, n)
		}
		if pid.name == "strings" && sel.field.name == "join" && (len(n.args) == 2 || (len(n.args) == 3 && is_erased_alloc_arg(pinfo, n.args[2]))) {
			str_elem := new(Odin_Type); str_elem^ = Odin_Type{kind = .STRING}
			str_slice_t := Odin_Type{kind = .SLICE, elem = str_elem}
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], str_slice_t)
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .SLICE || t0.nullable || t0.elem == nil || t0.elem.kind != .STRING {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.join first argument must have type []string")
			}
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.join second argument must have type string") }
			return fmt.tprintf("(← odinStringJoin (%s) (%s))", a0, a1), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "concatenate" && (len(n.args) == 1 || (len(n.args) == 2 && is_erased_alloc_arg(pinfo, n.args[1]))) {
			str_elem := new(Odin_Type); str_elem^ = Odin_Type{kind = .STRING}
			str_slice_t := Odin_Type{kind = .SLICE, elem = str_elem}
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], str_slice_t)
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .SLICE || t0.nullable || t0.elem == nil || t0.elem.kind != .STRING {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.concatenate first argument must have type []string")
			}
			return fmt.tprintf("(← odinStringConcatenate (%s))", a0), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "slice" && sel.field.name == "contains" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .SLICE || t0.nullable || t0.elem == nil {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "slice.contains first argument must be a non-nullable slice")
			}
			et := t0.elem^
			if type_contains_f64(ctx, et) || type_contains_opaque(ctx, et) {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "slice.contains element type cannot contain f64 or opaque fields")
			}
			#partial switch et.kind {
			case .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .STRING, .ENUM, .STRUCT, .ARRAY, .SLICE:
			case:
				return "", Odin_Type{}, pos_err(n.args[0].pos, "slice.contains unsupported element type")
			}
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], et)
			if e1 != "" { return "", Odin_Type{}, e1 }
			if !types_equal(t1, et) {
				return "", Odin_Type{}, pos_err(n.args[1].pos, "slice.contains value type mismatch")
			}
			return fmt.tprintf("((%s).contains (%s))", a0, a1), Odin_Type{kind = .BOOL}, ""
		}
		if pid.name == "slice" && sel.field.name == "linear_search" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .SLICE || t0.nullable || t0.elem == nil {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "slice.linear_search first argument must be a non-nullable slice")
			}
			et := t0.elem^
			if type_contains_f64(ctx, et) || type_contains_opaque(ctx, et) {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "slice.linear_search element type cannot contain f64 or opaque fields")
			}
			#partial switch et.kind {
			case .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .STRING, .ENUM, .STRUCT, .ARRAY, .SLICE:
			case:
				return "", Odin_Type{}, pos_err(n.args[0].pos, "slice.linear_search unsupported element type")
			}
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], et)
			if e1 != "" { return "", Odin_Type{}, e1 }
			if !types_equal(t1, et) {
				return "", Odin_Type{}, pos_err(n.args[1].pos, "slice.linear_search value type mismatch")
			}
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .I64}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(← odinSliceLinearSearch (%s) (%s))", a0, a1), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "slice" && sel.field.name == "binary_search" && len(n.args) == 2 {
			str_elem := new(Odin_Type); str_elem^ = Odin_Type{kind = .STRING}
			str_slice_t := Odin_Type{kind = .SLICE, elem = str_elem}
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], str_slice_t)
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .SLICE || t0.nullable || t0.elem == nil || t0.elem.kind != .STRING {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "slice.binary_search first argument must have type []string")
			}
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING {
				return "", Odin_Type{}, pos_err(n.args[1].pos, "slice.binary_search second argument must have type string")
			}
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .I64}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(← odinSliceBinarySearchString (%s) (%s))", a0, a1), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "strings" && sel.field.name == "contains_any" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.contains_any first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.contains_any second argument must have type string") }
			return fmt.tprintf("(← odinStringContainsAny (%s) (%s))", a0, a1), Odin_Type{kind = .BOOL}, ""
		}
		if pid.name == "strings" && sel.field.name == "clone" && (len(n.args) == 1 || (len(n.args) == 2 && is_erased_alloc_arg(pinfo, n.args[1]))) {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.clone first argument must have type string") }
			return fmt.tprintf("(%s)", a0), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "builder_make" && (len(n.args) == 0 || (len(n.args) == 1 && is_erased_alloc_arg(pinfo, n.args[0]))) {
			return "(#[] : OdinString)", Odin_Type{kind = .STRING_BUILDER}, ""
		}
		if pid.name == "strings" && sel.field.name == "builder_make_len_cap" && (len(n.args) == 2 || (len(n.args) == 3 && is_erased_alloc_arg(pinfo, n.args[2]))) {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.builder_make_len_cap len must have type int") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.builder_make_len_cap cap must have type int") }
			return fmt.tprintf("(← odinStringBuilderMakeLenCap (%s) (%s))", a0, a1), Odin_Type{kind = .STRING_BUILDER}, ""
		}
		if pid.name == "strings" && sel.field.name == "to_string" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING_BUILDER})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING_BUILDER { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.to_string argument must have type strings.Builder") }
			return fmt.tprintf("(%s)", a0), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "trim_left" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.trim_left first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.trim_left second argument must have type string") }
			return fmt.tprintf("(← odinStringTrimLeft (%s) (%s))", a0, a1), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "trim_right" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.trim_right first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.trim_right second argument must have type string") }
			return fmt.tprintf("(← odinStringTrimRight (%s) (%s))", a0, a1), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "trim_space" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.trim_space argument must have type string") }
			return fmt.tprintf("(odinStringTrimSpace (%s))", a0), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "trim_right_space" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.trim_right_space argument must have type string") }
			return fmt.tprintf("(odinStringTrimRightSpace (%s))", a0), Odin_Type{kind = .STRING}, ""
		}
		if pid.name == "strings" && sel.field.name == "replace_all" && (len(n.args) == 3 || (len(n.args) == 4 && is_erased_alloc_arg(pinfo, n.args[3]))) {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.replace_all first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.replace_all second argument must have type string") }
			a2, t2, e2 := translate_expr(ctx, pinfo, locals, n.args[2], Odin_Type{kind = .STRING})
			if e2 != "" { return "", Odin_Type{}, e2 }
			if t2.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[2].pos, "strings.replace_all third argument must have type string") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .STRING}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(← odinStringReplaceAll (%s) (%s) (%s))", a0, a1, a2), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "strings" && sel.field.name == "equal_fold" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strings.equal_fold first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[1].pos, "strings.equal_fold second argument must have type string") }
			return fmt.tprintf("(← odinStringEqualFold (%s) (%s))", a0, a1), Odin_Type{kind = .BOOL}, ""
		}
		if pid.name == "strconv" && (sel.field.name == "parse_int" || sel.field.name == "parse_i64") && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strconv.parse_int first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "strconv.parse_int base must have type int") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .I64}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(← odinStrconvParseInt (%s) (%s))", a0, a1), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "strconv" && sel.field.name == "parse_u64" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strconv.parse_u64 first argument must have type string") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .U64}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(← odinStrconvParseU64MaybePrefixed (%s))", a0), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "strconv" && sel.field.name == "parse_u64" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "strconv.parse_u64 first argument must have type string") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "strconv.parse_u64 base must have type int") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .U64}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(← odinStrconvParseU64 (%s) (%s))", a0, a1), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "hex" && sel.field.name == "decode_sequence" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .STRING { return "", Odin_Type{}, pos_err(n.args[0].pos, "hex.decode_sequence argument must have type string") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .U8}
			elems[1] = Odin_Type{kind = .BOOL}
			return fmt.tprintf("(odinHexDecodeSequence (%s))", a0), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "utf8" && sel.field.name == "encode_rune" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I32})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .I32 { return "", Odin_Type{}, pos_err(n.args[0].pos, "utf8.encode_rune argument must have type rune/i32") }
			u8_elem := new(Odin_Type)
			u8_elem^ = Odin_Type{kind = .U8}
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .ARRAY, elem = u8_elem, arr_len = 4}
			elems[1] = Odin_Type{kind = .I64}
			return fmt.tprintf("(odinUtf8EncodeRune (%s))", a0), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "datetime" && sel.field.name == "components_to_ordinal" && len(n.args) == 3 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[0].pos, "datetime.components_to_ordinal year must have type int") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "datetime.components_to_ordinal month must have type int") }
			a2, t2, e2 := translate_expr(ctx, pinfo, locals, n.args[2], Odin_Type{kind = .I64})
			if e2 != "" { return "", Odin_Type{}, e2 }
			if t2.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[2].pos, "datetime.components_to_ordinal day must have type int") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .I64}
			elems[1] = Odin_Type{kind = .I64}
			return fmt.tprintf("(← odinDatetimeComponentsToOrdinal (%s) (%s) (%s))", a0, a1, a2), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "bits" && sel.field.name == "count_ones" && len(n.args) == 1 {
			a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .U64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			return fmt.tprintf("(u64CountOnes (%s))", a0), Odin_Type{kind = .U64}, ""
		}
		if pid.name == "bits" && sel.field.name == "count_trailing_zeros" && len(n.args) == 1 {
			inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
			if !iok || (inferred.kind != .U32 && inferred.kind != .U64) {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "bits.count_trailing_zeros argument must have type u32 or u64")
			}
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], inferred)
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind == .U32 {
				return fmt.tprintf("(u32CountTrailingZeros (%s))", a0), Odin_Type{kind = .U32}, ""
			}
			if t0.kind == .U64 {
				return fmt.tprintf("(u64CountTrailingZeros (%s))", a0), Odin_Type{kind = .U64}, ""
			}
			return "", Odin_Type{}, pos_err(n.args[0].pos, "bits.count_trailing_zeros argument must have type u32 or u64")
		}
		if pid.name == "bits" && sel.field.name == "rotate_left32" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .U32})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .U32 { return "", Odin_Type{}, pos_err(n.args[0].pos, "bits.rotate_left32 first argument must have type u32") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "bits.rotate_left32 second argument must have type int") }
			return fmt.tprintf("(u32RotateLeft (%s) (%s))", a0, a1), Odin_Type{kind = .U32}, ""
		}
		if pid.name == "bits" && sel.field.name == "rotate_left64" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .U64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .U64 { return "", Odin_Type{}, pos_err(n.args[0].pos, "bits.rotate_left64 first argument must have type u64") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .I64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "bits.rotate_left64 second argument must have type int") }
			return fmt.tprintf("(u64RotateLeft (%s) (%s))", a0, a1), Odin_Type{kind = .U64}, ""
		}
		if pid.name == "bits" && sel.field.name == "mul_u64" && len(n.args) == 2 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .U64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .U64 { return "", Odin_Type{}, pos_err(n.args[0].pos, "bits.mul_u64 first argument must have type u64") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .U64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .U64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "bits.mul_u64 second argument must have type u64") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .U64}
			elems[1] = Odin_Type{kind = .U64}
			return fmt.tprintf("(u64MulHiLo (%s) (%s))", a0, a1), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "bits" && sel.field.name == "add_u64" && len(n.args) == 3 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .U64})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .U64 { return "", Odin_Type{}, pos_err(n.args[0].pos, "bits.add_u64 first argument must have type u64") }
			a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .U64})
			if e1 != "" { return "", Odin_Type{}, e1 }
			if t1.kind != .U64 { return "", Odin_Type{}, pos_err(n.args[1].pos, "bits.add_u64 second argument must have type u64") }
			a2, t2, e2 := translate_expr(ctx, pinfo, locals, n.args[2], Odin_Type{kind = .U64})
			if e2 != "" { return "", Odin_Type{}, e2 }
			if t2.kind != .U64 { return "", Odin_Type{}, pos_err(n.args[2].pos, "bits.add_u64 third argument must have type u64") }
			elems := make([]Odin_Type, 2)
			elems[0] = Odin_Type{kind = .U64}
			elems[1] = Odin_Type{kind = .U64}
			return fmt.tprintf("(u64AddCarry (%s) (%s) (%s))", a0, a1, a2), Odin_Type{kind = .TUPLE, elems = elems}, ""
		}
		if pid.name == "bits" && sel.field.name == "log2" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .U32})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if t0.kind != .U32 { return "", Odin_Type{}, pos_err(n.args[0].pos, "bits.log2 only supports u32") }
			return fmt.tprintf("(u32Log2 (%s))", a0), Odin_Type{kind = .U32}, ""
		}
		if pid.name == "endian" && sel.field.name == "unchecked_get_u16le" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .SLICE})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if !(t0.kind == .SLICE && t0.elem != nil && t0.elem.kind == .U8) {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "endian.unchecked_get_u16le argument must have type []u8")
			}
			return fmt.tprintf("(← sliceLoadU16LE (%s) ((0 : I64)))", a0), Odin_Type{kind = .U16}, ""
		}
		if pid.name == "endian" && sel.field.name == "unchecked_get_u32be" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .SLICE})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if !(t0.kind == .SLICE && t0.elem != nil && t0.elem.kind == .U8) {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "endian.unchecked_get_u32be argument must have type []u8")
			}
			return fmt.tprintf("(← loadU32BE (%s))", a0), Odin_Type{kind = .U32}, ""
		}
		if pid.name == "endian" && sel.field.name == "unchecked_get_u32le" && len(n.args) == 1 {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .SLICE})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if !(t0.kind == .SLICE && t0.elem != nil && t0.elem.kind == .U8) {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "endian.unchecked_get_u32le argument must have type []u8")
			}
			return fmt.tprintf("(← sliceLoadU32LE (%s) ((0 : I64)))", a0), Odin_Type{kind = .U32}, ""
		}
		if pid.name == "endian" && sel.field.name == "unchecked_get_u64le" && len(n.args) == 1 {
			if ctx.sep_heap {
				if sl, is_sl := ast.unparen_expr(n.args[0]).derived.(^ast.Slice_Expr); is_sl && sl.interval.kind == .Colon && sl.high == nil {
					bs, bt, berr := translate_expr(ctx, pinfo, locals, sl.expr, Odin_Type{})
					if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
						lo := "(0 : I64)"
						if sl.low != nil {
							ls, _, lerr := translate_expr(ctx, pinfo, locals, sl.low, Odin_Type{kind = .I64})
							if lerr != "" { return "", Odin_Type{}, lerr }
							lo = ls
						}
						return fmt.tprintf("(← if ((%s) < (0 : I64) || ((%s) + (8 : I64)) > (%d : I64)) then .ub \"unchecked_get_u64le out of bounds\" else do let __p ← ptrAdd (%s) (%s); readU64LE h __p)", lo, lo, bt.arr_len, bs, lo), Odin_Type{kind = .U64}, ""
					}
				}
			}
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .SLICE})
			if e0 != "" { return "", Odin_Type{}, e0 }
			if !(t0.kind == .SLICE && t0.elem != nil && t0.elem.kind == .U8) {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "endian.unchecked_get_u64le argument must have type []u8")
			}
			return fmt.tprintf("(← sliceLoadU64LE (%s) ((0 : I64)))", a0), Odin_Type{kind = .U64}, ""
		}
		if ctx.sep_heap && pid.name == "crypto" && sel.field.name == "compare_constant_time" && len(n.args) == 2 {
			p0, t0, ok0 := extract_heap_arr_slice_ptr(locals, n.args[0])
			p1, t1, ok1 := extract_heap_arr_slice_ptr(locals, n.args[1])
			if ok0 && ok1 && t0.elem != nil && t1.elem != nil && t0.elem.kind == .U8 && t1.elem.kind == .U8 && t0.arr_len == t1.arr_len {
				return fmt.tprintf("(← compareBytesCT h (%s) (%s) %d)", p0, p1, t0.arr_len), Odin_Type{kind = .I64}, ""
			}
			if !ok0 && ok1 && t1.elem != nil && t1.elem.kind == .U8 {
				s0, st0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .HEAP_BYTE_SLICE})
				if e0 == "" && st0.kind == .HEAP_BYTE_SLICE {
					return fmt.tprintf("(← if (%s).2 != (%d : I64) then .ok (0 : I64) else compareBytesCT h (%s).1 (%s) %d)", s0, t1.arr_len, s0, p1, t1.arr_len), Odin_Type{kind = .I64}, ""
				}
				if e0 == "" && st0.kind == .SLICE && st0.elem != nil && st0.elem.kind == .U8 {
					return fmt.tprintf("(← compareHeapSliceCT h (%s) %d (%s))", p1, t1.arr_len, s0), Odin_Type{kind = .I64}, ""
				}
			}
			if ok0 && !ok1 && t0.elem != nil && t0.elem.kind == .U8 {
				s1, st1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .HEAP_BYTE_SLICE})
				if e1 == "" && st1.kind == .HEAP_BYTE_SLICE {
					return fmt.tprintf("(← if (%s).2 != (%d : I64) then .ok (0 : I64) else compareBytesCT h (%s) (%s).1 %d)", s1, t0.arr_len, p0, s1, t0.arr_len), Odin_Type{kind = .I64}, ""
				}
				if e1 == "" && st1.kind == .SLICE && st1.elem != nil && st1.elem.kind == .U8 {
					return fmt.tprintf("(← compareHeapSliceCT h (%s) %d (%s))", p0, t0.arr_len, s1), Odin_Type{kind = .I64}, ""
				}
			}
		}

		tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
		callee_key := canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
		if _, found_proc := ctx.procs[callee_key]; !found_proc && len(n.args) == 1 {
			if _, is_td := ctx.type_defs[callee_key]; is_td {
				if td_t, td_err := resolve_named_type(ctx, tpkg, sel.field.name, n.pos); td_err == "" && (is_int_kind(td_t.kind) || td_t.kind == .BOOL) {
					return translate_scalar_conv(ctx, pinfo, locals, n.args[0], td_t, n.pos)
				}
			}
		}
		return emit_user_call(ctx, pinfo, locals, callee_key, n.args, n.pos)
	}

	if _, is_pt := ce.derived.(^ast.Pointer_Type); is_pt && ctx.sep_heap && len(n.args) == 1 {
		rt, rerr := resolve_type_expr(ctx, pinfo.pkg, ce)
		if rerr == "" && rt.kind == .PTR && rt.elem != nil && is_heap_arr_type(rt.elem^) {
			ec := new(Odin_Type)
			ec^ = rt.elem.elem^
			target_t := Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = rt.elem.arr_len}
			if rt.elem.elem.kind == .U8 {
				if slice_expr, rd_ok := raw_data_slice_arg(n.args[0]); rd_ok {
					ss, st, serr := translate_expr(ctx, pinfo, locals, slice_expr, Odin_Type{kind = .HEAP_BYTE_SLICE})
					if serr != "" { return "", Odin_Type{}, serr }
					if st.kind == .HEAP_BYTE_SLICE {
						return fmt.tprintf("(← if (%s).2 < (%d : I64) then .ub \"raw_data slice too short\" else .ok (%s).1)", ss, rt.elem.arr_len, ss), target_t, ""
					}
				}
			}
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], target_t)
			if e0 != "" { return "", Odin_Type{}, e0 }
			if types_equal(t0, target_t) {
				return a0, target_t, ""
			}
		}
	}

	return "", Odin_Type{}, pos_err(n.pos, "unsupported indirect call")
}

@(private)
emit_user_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	callee_key: Sym_Key,
	args: []^ast.Expr,
	pos: tokenizer.Pos,
) -> (string, Odin_Type, string) {
	if err := resolve_proc(ctx, callee_key); err != "" {
		return "", Odin_Type{}, err
	}
	callee := ctx.procs[callee_key]
	if callee.mut_param_name != "" {
		return "", Odin_Type{}, pos_err(pos, "call to mutating procedure '%s' is only supported as a statement or declaration RHS", callee.odin_name)
	}
	if callee.mutates_heap {
		return "", Odin_Type{}, pos_err(pos, "call to heap-mutating procedure '%s' is only supported as a statement, declaration RHS, or return", callee.odin_name)
	}
	call_lean, cerr := build_user_call_str(ctx, pinfo, locals, callee, args, pos)
	if cerr != "" { return "", Odin_Type{}, cerr }
	return call_lean, callee.ret_type, ""
}

@(private)
parse_rune_byte :: proc(text: string) -> (u8, bool) {
	if len(text) < 3 || text[0] != '\'' || text[len(text) - 1] != '\'' {
		return 0, false
	}
	inner := text[1:len(text) - 1]
	if len(inner) == 1 && inner[0] != '\\' {
		return inner[0], true
	}
	if len(inner) == 2 && inner[0] == '\\' {
		switch inner[1] {
		case 'n':  return '\n', true
		case 'r':  return '\r', true
		case 't':  return '\t', true
		case 'f':  return '\f', true
		case 'v':  return '\v', true
		case '\\': return '\\', true
		case '\'': return '\'', true
		case '0':  return 0, true
		}
	}
	return 0, false
}

@(private)
bytes_to_lean_odin_string :: proc(bytes: []u8) -> string {
	if len(bytes) == 0 {
		return "(#[] : OdinString)"
	}
	parts := make([]string, len(bytes))
	for b, i in bytes {
		parts[i] = fmt.tprintf("(%d : U8)", b)
	}
	return fmt.tprintf("(#[%s] : OdinString)", strings.join(parts, ", "))
}

@(private)
translate_fmt_tprintf :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	n: ^ast.Call_Expr,
) -> (string, Odin_Type, string) {
	if len(n.args) < 1 {
		return "", Odin_Type{}, pos_err(n.pos, "fmt.tprintf requires a format string")
	}
	fmt_bytes, pok := eval_const_string_bytes(ctx, pinfo.pkg, n.args[0])
	if !pok {
		return "", Odin_Type{}, pos_err(n.args[0].pos, "fmt.tprintf format must be a compile-time constant string")
	}
	parts: [dynamic]string
	lit_buf: [dynamic]u8
	num_args := len(n.args) - 1
	ref_count := make([]int, num_args)
	cached_arg := make([]string, num_args)
	has_cached := make([]bool, num_args)
	cached_is_hex16 := make([]bool, num_args)
	next_arg := 0
	is_in_order_once := true
	is_pure_tprintf_arg :: proc(expr: ^ast.Expr) -> bool {
		e := ast.unparen_expr(expr)
		#partial switch v in e.derived {
		case ^ast.Basic_Lit, ^ast.Ident:
			return true
		case ^ast.Selector_Expr:
			_, base_ok := ast.unparen_expr(v.expr).derived.(^ast.Ident)
			return base_ok
		}
		return false
	}
	flush_lit :: proc(parts: ^[dynamic]string, lit_buf: ^[dynamic]u8) {
		if len(lit_buf^) > 0 {
			append(parts, bytes_to_lean_odin_string(lit_buf^[:]))
			clear(lit_buf)
		}
	}
	i := 0
	for i < len(fmt_bytes) {
		c := fmt_bytes[i]
		if c == '%' {
			return "", Odin_Type{}, pos_err(n.args[0].pos, "fmt.tprintf '%%' format verbs are unsupported (fail-closed)")
		}
		if c == '}' {
			if i + 1 < len(fmt_bytes) && fmt_bytes[i + 1] == '}' {
				append(&lit_buf, '}')
				i += 2
				continue
			}
			return "", Odin_Type{}, pos_err(n.args[0].pos, "fmt.tprintf unmatched '}' in format string")
		}
		if c == '{' {
			if i + 1 < len(fmt_bytes) && fmt_bytes[i + 1] == '{' {
				append(&lit_buf, '{')
				i += 2
				continue
			}
			j := i + 1
			idx := 0
			digits := 0
			for j < len(fmt_bytes) && fmt_bytes[j] >= '0' && fmt_bytes[j] <= '9' {
				if idx > 1000 { return "", Odin_Type{}, pos_err(n.args[0].pos, "fmt.tprintf placeholder index overflow") }
				idx = idx * 10 + int(fmt_bytes[j] - '0')
				digits += 1
				j += 1
			}
			is_hex16 := false
			if digits > 0 && j + 5 < len(fmt_bytes) &&
			   fmt_bytes[j] == ':' && fmt_bytes[j + 1] == '0' && fmt_bytes[j + 2] == '1' &&
			   fmt_bytes[j + 3] == '6' && fmt_bytes[j + 4] == 'x' && fmt_bytes[j + 5] == '}' {
				is_hex16 = true
				j += 5
			}
			if digits == 0 || j >= len(fmt_bytes) || fmt_bytes[j] != '}' {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "fmt.tprintf only supports plain positional {{0}}..{{k}} or {{k:016x}} placeholders")
			}
			if idx >= num_args {
				return "", Odin_Type{}, pos_err(n.args[0].pos, "fmt.tprintf placeholder index out of range")
			}
			if idx != next_arg || ref_count[idx] > 0 {
				is_in_order_once = false
			}
			flush_lit(&parts, &lit_buf)
			if !has_cached[idx] {
				if is_hex16 {
					arg_s, arg_t, arg_err := translate_expr(ctx, pinfo, locals, n.args[1 + idx], Odin_Type{kind = .U64})
					if arg_err != "" { return "", Odin_Type{}, arg_err }
					if arg_t.kind != .U64 {
						return "", Odin_Type{}, pos_err(n.args[1 + idx].pos, "fmt.tprintf {{:016x}} requires a u64 argument (fail-closed)")
					}
					cached_arg[idx] = fmt.tprintf("(odinU64ToHexLower16 (%s))", arg_s)
					cached_is_hex16[idx] = true
				} else {
					arg_expected := Odin_Type{kind = .STRING}
					if inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[1 + idx]); iok {
						arg_expected = inferred
					} else if bl, is_bl := ast.unparen_expr(n.args[1 + idx]).derived.(^ast.Basic_Lit); is_bl && bl.tok.kind == .Integer {
						arg_expected = Odin_Type{kind = .I64}
					}
					arg_s, arg_t, arg_err := translate_expr(ctx, pinfo, locals, n.args[1 + idx], arg_expected)
					if arg_err != "" { return "", Odin_Type{}, arg_err }
					if arg_t.kind == .STRING {
						cached_arg[idx] = arg_s
					} else if arg_t.kind == .I64 {
						cached_arg[idx] = fmt.tprintf("(odinFormatI64 (%s))", arg_s)
					} else {
						return "", Odin_Type{}, pos_err(n.args[1 + idx].pos, "fmt.tprintf only supports string or i64 arguments (fail-closed)")
					}
					cached_is_hex16[idx] = false
				}
				has_cached[idx] = true
			} else if cached_is_hex16[idx] != is_hex16 {
				return "", Odin_Type{}, pos_err(n.args[1 + idx].pos, "fmt.tprintf inconsistent placeholder format for same argument (fail-closed)")
			}
			append(&parts, cached_arg[idx])
			ref_count[idx] += 1
			next_arg += 1
			i = j + 1
			continue
		}
		append(&lit_buf, c)
		i += 1
	}
	for k in 0 ..< num_args {
		if ref_count[k] == 0 {
			return "", Odin_Type{}, pos_err(n.pos, "fmt.tprintf has unreferenced arguments (fail-closed)")
		}
		if !is_in_order_once && !is_pure_tprintf_arg(n.args[1 + k]) {
			return "", Odin_Type{}, pos_err(n.args[1 + k].pos, "fmt.tprintf repeated/reordered placeholders only support pure ident/literal/const arguments (fail-closed)")
		}
	}
	flush_lit(&parts, &lit_buf)
	if len(parts) == 0 {
		return "(#[] : OdinString)", Odin_Type{kind = .STRING}, ""
	}
	return fmt.tprintf("(← odinStringConcatenate (#[%s] : (OdinSlice OdinString)))", strings.join(parts[:], ", ")), Odin_Type{kind = .STRING}, ""
}

@(private)
parse_string_bytes :: proc(text: string) -> ([]u8, bool) {
	if len(text) < 2 || text[0] != '"' || text[len(text) - 1] != '"' {
		return nil, false
	}
	bytes: [dynamic]u8
	i := 1
	for i < len(text) - 1 {
		c := text[i]
		if c == '\\' {
			i += 1
			if i >= len(text) - 1 { return nil, false }
			switch text[i] {
			case 'n':  append(&bytes, '\n')
			case 'r':  append(&bytes, '\r')
			case 't':  append(&bytes, '\t')
			case '\\': append(&bytes, '\\')
			case '"':  append(&bytes, '"')
			case '0':  append(&bytes, 0)
			case:      return nil, false
			}
			i += 1
			continue
		}
		append(&bytes, c)
		i += 1
	}
	return bytes[:], true
}

// ---------------------------------------------------------------------------
// OdinIR deep-embedded AST emission (--certify-ir). Direct 1-to-1 AST
// transcription into LeadinTrusted.OdinIR constructors. Anything not in
// OdinIR fails closed with "certify-ir: unsupported AST node in '<proc>'".
// ---------------------------------------------------------------------------

@(private)
ir_unsupported :: proc(pinfo: ^Proc_Info) -> string {
	return fmt.tprintf("certify-ir: unsupported AST node in '%s'", pinfo.odin_name)
}

@(private)
ir_quote :: proc(name: string) -> string {
	return fmt.tprintf("\"%s\"", name)
}

@(private)
ir_clone_types :: proc(types: ^map[string]Odin_Type) -> map[string]Odin_Type {
	out := make(map[string]Odin_Type)
	for k, v in types^ {
		out[k] = v
	}
	return out
}

@(private)
ir_clone_subst :: proc(subst: ^map[string]string) -> map[string]string {
	out := make(map[string]string)
	for k, v in subst^ {
		out[k] = v
	}
	return out
}

@(private)
ir_locals :: proc(types: ^map[string]Odin_Type) -> map[string]Local_Info {
	out := make(map[string]Local_Info)
	for k, v in types^ {
		out[k] = Local_Info{type = v, is_mut = true}
	}
	return out
}

@(private)
ir_zero_lit :: proc(t: Odin_Type) -> (string, bool) {
	#partial switch t.kind {
	case .BOOL: return "(.litBool false)", true
	case .U8:   return "(.litU8 0)", true
	case .I64:  return "(.litI64 0)", true
	case .U64:  return "(.litU64 0)", true
	}
	return "", false
}

@(private)
ir_bin_ctor :: proc(op: tokenizer.Token_Kind, t: Odin_Type) -> (string, bool) {
	ctor := ""
	#partial switch op {
	case .Add:
		#partial switch t.kind {
		case .U8:  ctor = "binAddU8"
		case .I64: ctor = "binAddI64"
		case .U64: ctor = "binAddU64"
		}
	case .Sub:
		if t.kind == .U8 { ctor = "binSubU8" }
		if t.kind == .I64 { ctor = "binSubI64" }
	case .Mul:
		if t.kind == .U64 { ctor = "binMulU64" }
	case .And:
		if t.kind == .U64 { ctor = "binAndU64" }
	case .Or:
		if t.kind == .U64 { ctor = "binOrU64" }
	case .Xor:
		if t.kind == .U64 { ctor = "binXorU64" }
	case .Shl:
		if t.kind == .U64 { ctor = "binShlU64" }
	case .Shr:
		if t.kind == .U64 { ctor = "binShrU64" }
	}
	return ctor, ctor != ""
}

@(private)
ir_binop_str :: proc(op: tokenizer.Token_Kind, t: Odin_Type, ls, rs: string) -> (string, string) {
	ctor, ok := ir_bin_ctor(op, t)
	if !ok { return "", "unsupported" }
	return fmt.tprintf("(.%s %s %s)", ctor, ls, rs), ""
}

@(private)
emit_proc_ir :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, lit: ^ast.Proc_Lit) -> (string, string) {
	if lit == nil || lit.body == nil {
		return "", ir_unsupported(pinfo)
	}
	blk, blk_ok := lit.body.derived.(^ast.Block_Stmt)
	if !blk_ok {
		return "", ir_unsupported(pinfo)
	}
	types := make(map[string]Odin_Type)
	for prm in pinfo.params {
		types[prm.name] = prm.type
	}
	subst := make(map[string]string)
	body_s, err := emit_ir_stmts(ctx, pinfo, &types, &subst, blk.stmts, pinfo.orig_ret_type, 0)
	if err != "" {
		return "", ir_unsupported(pinfo)
	}
	param_parts := make([]string, len(pinfo.params))
	for prm, i in pinfo.params {
		param_parts[i] = ir_quote(prm.name)
	}
	return fmt.tprintf("%c name := %s, params := [%s], body := %s }", '{', ir_quote(pinfo.odin_name), strings.join(param_parts, ", "), body_s), ""
}

@(private)
emit_ir_stmts :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	types: ^map[string]Odin_Type,
	subst: ^map[string]string,
	stmts: []^ast.Stmt,
	ret_t: Odin_Type,
	depth: int,
) -> (string, string) {
	if len(stmts) == 0 {
		return "(.noop)", ""
	}
	acc := ""
	for st in stmts {
		s, err := emit_ir_stmt(ctx, pinfo, types, subst, st, ret_t, depth)
		if err != "" {
			return "", err
		}
		if acc == "" {
			acc = s
		} else {
			acc = fmt.tprintf("(.seq %s %s)", acc, s)
		}
	}
	return acc, ""
}

@(private)
ir_stmt_contains_return :: proc(stmt: ^ast.Stmt) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Return_Stmt:
		return true
	case ^ast.Block_Stmt:
		for st in s.stmts {
			if ir_stmt_contains_return(st) { return true }
		}
	case ^ast.If_Stmt:
		return ir_stmt_contains_return(s.init) || ir_stmt_contains_return(s.body) || ir_stmt_contains_return(s.else_stmt)
	case ^ast.Switch_Stmt:
		return ir_stmt_contains_return(s.init) || ir_stmt_contains_return(s.body)
	case ^ast.Case_Clause:
		for st in s.body {
			if ir_stmt_contains_return(st) { return true }
		}
	case ^ast.For_Stmt:
		return ir_stmt_contains_return(s.init) || ir_stmt_contains_return(s.body) || ir_stmt_contains_return(s.post)
	case ^ast.Range_Stmt:
		return ir_stmt_contains_return(s.init) || ir_stmt_contains_return(s.body)
	}
	return false
}

@(private)
ir_lookup_user_proc :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, call: ^ast.Call_Expr) -> (^Proc_Info, bool) {
	ce := ast.unparen_expr(call.expr)
	key := Sym_Key{}
	found := false
	if id, id_ok := ce.derived.(^ast.Ident); id_ok {
		if _, is_lpp := pinfo.local_pure_procs[id.name]; is_lpp {
			return nil, false
		}
		key = canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
		_, found = ctx.procs[key]
	} else if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
		pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
		if !pok { return nil, false }
		tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
		key = canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
		_, found = ctx.procs[key]
	}
	if !found || !ctx.visited_procs[key] {
		return nil, false
	}
	return ctx.procs[key], true
}

@(private)
emit_ir_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	types: ^map[string]Odin_Type,
	subst: ^map[string]string,
	stmt: ^ast.Stmt,
	ret_t: Odin_Type,
	depth: int,
) -> (string, string) {
	if stmt == nil {
		return "(.noop)", ""
	}
	#partial switch s in stmt.derived {
	case ^ast.Empty_Stmt:
		return "(.noop)", ""

	case ^ast.Block_Stmt:
		return emit_ir_stmts(ctx, pinfo, types, subst, s.stmts, ret_t, depth)

	case ^ast.Value_Decl:
		if !s.is_mutable {
			return "", "unsupported"
		}
		explicit_t := Odin_Type{}
		if s.type != nil {
			t, terr := resolve_type_expr(ctx, pinfo.pkg, s.type)
			if terr != "" {
				return "", "unsupported"
			}
			explicit_t = t
		}
		if len(s.values) == 0 {
			if explicit_t.kind == .INVALID || len(s.names) != 1 {
				return "", "unsupported"
			}
			id, id_ok := s.names[0].derived.(^ast.Ident)
			if !id_ok || id.name == "_" {
				return "", "unsupported"
			}
			zero_s, z_ok := ir_zero_lit(explicit_t)
			if !z_ok {
				return "", "unsupported"
			}
			types^[id.name] = explicit_t
			delete_key(subst, id.name)
			return fmt.tprintf("(.decl %s %s)", ir_quote(id.name), zero_s), ""
		}
		if len(s.names) != 1 || len(s.values) != 1 {
			return "", "unsupported"
		}
		id, id_ok := s.names[0].derived.(^ast.Ident)
		if !id_ok || id.name == "_" {
			return "", "unsupported"
		}
		rhs_s, rhs_t, rerr := emit_ir_expr(ctx, pinfo, types, subst, s.values[0], explicit_t, depth)
		if rerr != "" {
			return "", rerr
		}
		if explicit_t.kind != .INVALID && !types_equal(explicit_t, rhs_t) {
			return "", "unsupported"
		}
		types^[id.name] = rhs_t
		delete_key(subst, id.name)
		return fmt.tprintf("(.decl %s %s)", ir_quote(id.name), rhs_s), ""

	case ^ast.Assign_Stmt:
		if len(s.lhs) != 1 || len(s.rhs) != 1 {
			return "", "unsupported"
		}
		lhs_e := ast.unparen_expr(s.lhs[0])
		if deref, is_deref := lhs_e.derived.(^ast.Deref_Expr); is_deref {
			if elem_t, ptr_inner, is_heap := heap_ptr_cast_elem(ctx, pinfo, deref.expr); is_heap {
				if s.op.kind != .Eq {
					return "", "unsupported"
				}
				write_ctor := ""
				#partial switch elem_t.kind {
				case .U64: write_ctor = "writeU64LE"
				case .U8:  write_ctor = "writeByte"
				case:
					return "", "unsupported"
				}
				ps, _, perr := emit_ir_expr(ctx, pinfo, types, subst, ptr_inner, Odin_Type{kind = .RAWPTR}, depth)
				if perr != "" {
					return "", perr
				}
				vs, _, verr := emit_ir_expr(ctx, pinfo, types, subst, s.rhs[0], elem_t, depth)
				if verr != "" {
					return "", verr
				}
				return fmt.tprintf("(.%s %s %s)", write_ctor, ps, vs), ""
			}
		}
		id, id_ok := lhs_e.derived.(^ast.Ident)
		if !id_ok {
			return "", "unsupported"
		}
		vt, vt_ok := types^[id.name]
		if !vt_ok {
			return "", "unsupported"
		}
		val_s := ""
		if s.op.kind == .Eq {
			vs, _, verr := emit_ir_expr(ctx, pinfo, types, subst, s.rhs[0], vt, depth)
			if verr != "" {
				return "", verr
			}
			val_s = vs
		} else {
			bin_op: tokenizer.Token_Kind = .Eq
			#partial switch s.op.kind {
			case .Add_Eq: bin_op = .Add
			case .Sub_Eq: bin_op = .Sub
			case .Mul_Eq: bin_op = .Mul
			case .And_Eq: bin_op = .And
			case .Or_Eq:  bin_op = .Or
			case .Xor_Eq: bin_op = .Xor
			case:
				return "", "unsupported"
			}
			rs_s, _, rerr := emit_ir_expr(ctx, pinfo, types, subst, s.rhs[0], vt, depth)
			if rerr != "" {
				return "", rerr
			}
			bs, berr := ir_binop_str(bin_op, vt, fmt.tprintf("(.var %s)", ir_quote(id.name)), rs_s)
			if berr != "" {
				return "", berr
			}
			val_s = bs
		}
		if _, has_subst := subst^[id.name]; has_subst {
			subst^[id.name] = val_s
		}
		return fmt.tprintf("(.assign %s %s)", ir_quote(id.name), val_s), ""

	case ^ast.If_Stmt:
		init_s := ""
		if s.init != nil {
			is_s, ierr := emit_ir_stmt(ctx, pinfo, types, subst, s.init, ret_t, depth)
			if ierr != "" {
				return "", ierr
			}
			init_s = is_s
		}
		cond_s, _, cerr := emit_ir_expr(ctx, pinfo, types, subst, s.cond, Odin_Type{kind = .BOOL}, depth)
		if cerr != "" {
			return "", cerr
		}
		then_s, terr := emit_ir_stmt(ctx, pinfo, types, subst, s.body, ret_t, depth)
		if terr != "" {
			return "", terr
		}
		else_s := "(.noop)"
		if s.else_stmt != nil {
			es, eerr := emit_ir_stmt(ctx, pinfo, types, subst, s.else_stmt, ret_t, depth)
			if eerr != "" {
				return "", eerr
			}
			else_s = es
		}
		if_s := fmt.tprintf("(.ifStmt %s %s %s)", cond_s, then_s, else_s)
		if init_s != "" {
			return fmt.tprintf("(.seq %s %s)", init_s, if_s), ""
		}
		return if_s, ""

	case ^ast.Return_Stmt:
		if len(s.results) == 0 {
			if pinfo.is_void {
				return "(.retVoid)", ""
			}
			if len(pinfo.named_ret_names) == 1 {
				rname := pinfo.named_ret_names[0]
				if sub_s, has_subst := subst^[rname]; has_subst {
					return fmt.tprintf("(.ret %s)", sub_s), ""
				}
				return fmt.tprintf("(.ret (.var %s))", ir_quote(rname)), ""
			}
			return "", "unsupported"
		}
		if len(s.results) == 2 {
			if pinfo.orig_ret_type.kind != .TUPLE || len(pinfo.orig_ret_type.elems) != 2 {
				return "", "unsupported"
			}
			r0_s, r0_t, r0err := emit_ir_expr(ctx, pinfo, types, subst, s.results[0], pinfo.orig_ret_type.elems[0], depth)
			if r0err != "" || !types_equal(r0_t, pinfo.orig_ret_type.elems[0]) {
				return "", "unsupported"
			}
			r1_s, r1_t, r1err := emit_ir_expr(ctx, pinfo, types, subst, s.results[1], pinfo.orig_ret_type.elems[1], depth)
			if r1err != "" || !types_equal(r1_t, pinfo.orig_ret_type.elems[1]) {
				return "", "unsupported"
			}
			return fmt.tprintf("(.retTuple %s %s)", r0_s, r1_s), ""
		}
		if len(s.results) != 1 {
			return "", "unsupported"
		}
		rs_s, _, rerr := emit_ir_expr(ctx, pinfo, types, subst, s.results[0], ret_t, depth)
		if rerr != "" {
			return "", rerr
		}
		return fmt.tprintf("(.ret %s)", rs_s), ""

	case ^ast.Range_Stmt:
		if s.label != nil || s.reverse || s.init != nil || len(s.vals) != 1 {
			return "", "unsupported"
		}
		be, be_ok := ast.unparen_expr(s.expr).derived.(^ast.Binary_Expr)
		if !be_ok || be.op.kind != .Range_Half {
			return "", "unsupported"
		}
		id, id_ok := s.vals[0].derived.(^ast.Ident)
		if !id_ok || id.name == "_" {
			return "", "unsupported"
		}
		lo_s, lo_t, lerr := emit_ir_expr(ctx, pinfo, types, subst, be.left, Odin_Type{kind = .I64}, depth)
		if lerr != "" || lo_t.kind != .I64 {
			return "", "unsupported"
		}
		hi_s, hi_t, herr := emit_ir_expr(ctx, pinfo, types, subst, be.right, Odin_Type{kind = .I64}, depth)
		if herr != "" || hi_t.kind != .I64 {
			return "", "unsupported"
		}
		btypes := ir_clone_types(types)
		bsubst := ir_clone_subst(subst)
		btypes[id.name] = Odin_Type{kind = .I64}
		delete_key(&bsubst, id.name)
		body_s, berr := emit_ir_stmt(ctx, pinfo, &btypes, &bsubst, s.body, ret_t, depth)
		if berr != "" {
			return "", berr
		}
		return fmt.tprintf("(.rangeLoop %s %s %s %s)", ir_quote(id.name), lo_s, hi_s, body_s), ""

	case ^ast.Expr_Stmt:
		e := ast.unparen_expr(s.expr)
		call, is_call := e.derived.(^ast.Call_Expr)
		if !is_call {
			return "", "unsupported"
		}
		ce := ast.unparen_expr(call.expr)
		if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
			if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && pid.name == "intrinsics" && sel.field.name == "unaligned_store" {
				if len(call.args) != 2 {
					return "", "unsupported"
				}
				elem_t, ptr_inner, cok := heap_ptr_cast_elem(ctx, pinfo, call.args[0])
				if !cok {
					return "", "unsupported"
				}
				write_ctor := ""
				#partial switch elem_t.kind {
				case .U64: write_ctor = "writeU64LE"
				case .U8:  write_ctor = "writeByte"
				case:
					return "", "unsupported"
				}
				ps, _, perr := emit_ir_expr(ctx, pinfo, types, subst, ptr_inner, Odin_Type{kind = .RAWPTR}, depth)
				if perr != "" {
					return "", perr
				}
				vs, _, verr := emit_ir_expr(ctx, pinfo, types, subst, call.args[1], elem_t, depth)
				if verr != "" {
					return "", verr
				}
				return fmt.tprintf("(.%s %s %s)", write_ctor, ps, vs), ""
			}
		}
		// Inline a void user procedure call (e.g. store64).
		if depth >= 16 {
			return "", "unsupported"
		}
		callee, cok := ir_lookup_user_proc(ctx, pinfo, call)
		if !cok || !callee.is_void || callee.mut_param_name != "" || callee.lit == nil || callee.lit.body == nil {
			return "", "unsupported"
		}
		if len(call.args) != len(callee.params) || ir_stmt_contains_return(callee.lit.body) {
			return "", "unsupported"
		}
		blk, blk_ok := callee.lit.body.derived.(^ast.Block_Stmt)
		if !blk_ok {
			return "", "unsupported"
		}
		ntypes := ir_clone_types(types)
		nsubst := ir_clone_subst(subst)
		acc := ""
		for arg, ai in call.args {
			prm := callee.params[ai]
			as_s, as_t, aerr := emit_ir_expr(ctx, pinfo, types, subst, arg, prm.type, depth)
			if aerr != "" || !types_equal(as_t, prm.type) {
				return "", "unsupported"
			}
			ntypes[prm.name] = prm.type
			delete_key(&nsubst, prm.name)
			decl_s := fmt.tprintf("(.decl %s %s)", ir_quote(prm.name), as_s)
			if acc == "" {
				acc = decl_s
			} else {
				acc = fmt.tprintf("(.seq %s %s)", acc, decl_s)
			}
		}
		body_s, berr := emit_ir_stmts(ctx, callee, &ntypes, &nsubst, blk.stmts, callee.orig_ret_type, depth + 1)
		if berr != "" {
			return "", berr
		}
		if acc == "" {
			return body_s, ""
		}
		return fmt.tprintf("(.seq %s %s)", acc, body_s), ""
	}
	return "", "unsupported"
}

@(private)
emit_ir_rawptr :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	types: ^map[string]Odin_Type,
	subst: ^map[string]string,
	expr: ^ast.Expr,
	depth: int,
) -> (string, string) {
	unwrap_uintptr :: proc(e: ^ast.Expr) -> (^ast.Expr, bool) {
		c, is_call := ast.unparen_expr(e).derived.(^ast.Call_Expr)
		if !is_call || len(c.args) != 1 { return nil, false }
		id, is_id := ast.unparen_expr(c.expr).derived.(^ast.Ident)
		if !is_id || id.name != "uintptr" { return nil, false }
		return c.args[0], true
	}
	e := ast.unparen_expr(expr)
	if bin, is_bin := e.derived.(^ast.Binary_Expr); is_bin && bin.op.kind == .Add {
		left_inner, lok := unwrap_uintptr(bin.left)
		right_inner, rok := unwrap_uintptr(bin.right)
		if lok && rok {
			loc := ir_locals(types)
			lt, lt_ok := infer_expr_type(ctx, pinfo, &loc, left_inner)
			rt, rt_ok := infer_expr_type(ctx, pinfo, &loc, right_inner)
			ptr_e := left_inner
			off_e := right_inner
			if lt_ok && lt.kind == .RAWPTR {
				ptr_e = left_inner; off_e = right_inner
			} else if rt_ok && rt.kind == .RAWPTR {
				ptr_e = right_inner; off_e = left_inner
			} else {
				return "", "unsupported"
			}
			ps, _, perr := emit_ir_expr(ctx, pinfo, types, subst, ptr_e, Odin_Type{kind = .RAWPTR}, depth)
			if perr != "" {
				return "", perr
			}
			os_s, _, oerr := emit_ir_expr(ctx, pinfo, types, subst, off_e, Odin_Type{kind = .I64}, depth)
			if oerr != "" {
				return "", oerr
			}
			return fmt.tprintf("(.ptrAdd %s %s)", ps, os_s), ""
		}
	}
	if inner, is_uintptr := unwrap_uintptr(e); is_uintptr {
		s, _, err := emit_ir_expr(ctx, pinfo, types, subst, inner, Odin_Type{kind = .RAWPTR}, depth)
		return s, err
	}
	s, _, err := emit_ir_expr(ctx, pinfo, types, subst, expr, Odin_Type{kind = .RAWPTR}, depth)
	return s, err
}

@(private)
emit_ir_call_expr :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	types: ^map[string]Odin_Type,
	subst: ^map[string]string,
	n: ^ast.Call_Expr,
	expected: Odin_Type,
	depth: int,
) -> (string, Odin_Type, string) {
	ce := ast.unparen_expr(n.expr)
	if id, id_ok := ce.derived.(^ast.Ident); id_ok {
		if id.name == "rawptr" {
			if len(n.args) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			s, err := emit_ir_rawptr(ctx, pinfo, types, subst, n.args[0], depth)
			if err != "" {
				return "", Odin_Type{}, err
			}
			return s, Odin_Type{kind = .RAWPTR}, ""
		}
		if id.name == "uintptr" {
			if len(n.args) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			loc := ir_locals(types)
			if at, aok := infer_expr_type(ctx, pinfo, &loc, n.args[0]); aok && at.kind == .RAWPTR {
				return emit_ir_expr(ctx, pinfo, types, subst, n.args[0], Odin_Type{kind = .RAWPTR}, depth)
			}
			return "", Odin_Type{}, "unsupported"
		}
		if id.name == "len" {
			if len(n.args) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			loc := ir_locals(types)
			at, aok := infer_expr_type(ctx, pinfo, &loc, n.args[0])
			if !aok || (at.kind != .SLICE && at.kind != .STRING) {
				return "", Odin_Type{}, "unsupported"
			}
			s_s, s_t, serr := emit_ir_expr(ctx, pinfo, types, subst, n.args[0], at, depth)
			if serr != "" || !types_equal(s_t, at) {
				return "", Odin_Type{}, "unsupported"
			}
			return fmt.tprintf("(.sliceLen %s)", s_s), Odin_Type{kind = .I64}, ""
		}
		to_t := Odin_Type{}
		is_cast := false
		if id.name == "bool" {
			to_t = Odin_Type{kind = .BOOL}; is_cast = true
		} else if kt, kok := scalar_int_kind_by_name(id.name); kok {
			to_t = Odin_Type{kind = kt}; is_cast = true
		}
		if is_cast {
			if len(n.args) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			if _, is_lit := ast.unparen_expr(n.args[0]).derived.(^ast.Basic_Lit); is_lit {
				return emit_ir_expr(ctx, pinfo, types, subst, n.args[0], to_t, depth)
			}
			loc := ir_locals(types)
			from_t := to_t
			if inferred, iok := infer_expr_type(ctx, pinfo, &loc, n.args[0]); iok {
				from_t = inferred
			}
			inner_s, _, ierr := emit_ir_expr(ctx, pinfo, types, subst, n.args[0], from_t, depth)
			if ierr != "" {
				return "", Odin_Type{}, ierr
			}
			if types_equal(from_t, to_t) {
				return inner_s, to_t, ""
			}
			if to_t.kind == .U64 && from_t.kind == .I64 {
				return fmt.tprintf("(.castI64ToU64 %s)", inner_s), to_t, ""
			}
			if to_t.kind == .I64 && from_t.kind == .U64 {
				return fmt.tprintf("(.castU64ToI64 %s)", inner_s), to_t, ""
			}
			return "", Odin_Type{}, "unsupported"
		}
	} else if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
		pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
		if pok && pid.name == "intrinsics" && sel.field.name == "unaligned_load" {
			if len(n.args) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			elem_t, ptr_inner, cok := heap_ptr_cast_elem(ctx, pinfo, n.args[0])
			if !cok {
				return "", Odin_Type{}, "unsupported"
			}
			read_ctor := ""
			#partial switch elem_t.kind {
			case .U64: read_ctor = "readU64LE"
			case .U8:  read_ctor = "readByte"
			case:
				return "", Odin_Type{}, "unsupported"
			}
			ps, _, perr := emit_ir_expr(ctx, pinfo, types, subst, ptr_inner, Odin_Type{kind = .RAWPTR}, depth)
			if perr != "" {
				return "", Odin_Type{}, perr
			}
			return fmt.tprintf("(.%s %s)", read_ctor, ps), elem_t, ""
		}
	}

	// Inline a pure scalar user procedure call by substitution.
	if depth >= 16 {
		return "", Odin_Type{}, "unsupported"
	}
	callee, cok := ir_lookup_user_proc(ctx, pinfo, n)
	if !cok || callee.is_void || callee.mut_param_name != "" || callee.mutates_heap || callee.lit == nil || callee.lit.body == nil {
		return "", Odin_Type{}, "unsupported"
	}
	if len(n.args) != len(callee.params) {
		return "", Odin_Type{}, "unsupported"
	}
	blk, blk_ok := callee.lit.body.derived.(^ast.Block_Stmt)
	if !blk_ok {
		return "", Odin_Type{}, "unsupported"
	}
	ntypes := ir_clone_types(types)
	nsubst := ir_clone_subst(subst)
	for arg, ai in n.args {
		prm := callee.params[ai]
		as_s, as_t, aerr := emit_ir_expr(ctx, pinfo, types, subst, arg, prm.type, depth)
		if aerr != "" || !types_equal(as_t, prm.type) {
			return "", Odin_Type{}, "unsupported"
		}
		nsubst[prm.name] = as_s
		ntypes[prm.name] = prm.type
	}
	for st in blk.stmts {
		if ret_stmt, is_ret := st.derived.(^ast.Return_Stmt); is_ret {
			if len(ret_stmt.results) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			return emit_ir_expr(ctx, callee, &ntypes, &nsubst, ret_stmt.results[0], callee.orig_ret_type, depth + 1)
		}
		if vd, is_decl := st.derived.(^ast.Value_Decl); is_decl {
			if !vd.is_mutable || len(vd.names) != 1 || len(vd.values) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			did, did_ok := vd.names[0].derived.(^ast.Ident)
			if !did_ok || did.name == "_" {
				return "", Odin_Type{}, "unsupported"
			}
			rhs_s, rhs_t, rerr := emit_ir_expr(ctx, callee, &ntypes, &nsubst, vd.values[0], Odin_Type{}, depth + 1)
			if rerr != "" {
				return "", Odin_Type{}, rerr
			}
			nsubst[did.name] = rhs_s
			ntypes[did.name] = rhs_t
			continue
		}
		if asgn, is_asgn := st.derived.(^ast.Assign_Stmt); is_asgn {
			if len(asgn.lhs) != 1 || len(asgn.rhs) != 1 {
				return "", Odin_Type{}, "unsupported"
			}
			aid, aid_ok := ast.unparen_expr(asgn.lhs[0]).derived.(^ast.Ident)
			if !aid_ok {
				return "", Odin_Type{}, "unsupported"
			}
			vt, vt_ok := ntypes[aid.name]
			if !vt_ok {
				return "", Odin_Type{}, "unsupported"
			}
			if asgn.op.kind == .Eq {
				rhs_s, _, rerr := emit_ir_expr(ctx, callee, &ntypes, &nsubst, asgn.rhs[0], vt, depth + 1)
				if rerr != "" {
					return "", Odin_Type{}, rerr
				}
				nsubst[aid.name] = rhs_s
				continue
			}
			bin_op: tokenizer.Token_Kind = .Eq
			#partial switch asgn.op.kind {
			case .Add_Eq: bin_op = .Add
			case .Sub_Eq: bin_op = .Sub
			case .Mul_Eq: bin_op = .Mul
			case .And_Eq: bin_op = .And
			case .Or_Eq:  bin_op = .Or
			case .Xor_Eq: bin_op = .Xor
			case:
				return "", Odin_Type{}, "unsupported"
			}
			cur_s, has_cur := nsubst[aid.name]
			if !has_cur {
				cur_s = fmt.tprintf("(.var %s)", ir_quote(aid.name))
			}
			rhs_s, _, rerr := emit_ir_expr(ctx, callee, &ntypes, &nsubst, asgn.rhs[0], vt, depth + 1)
			if rerr != "" {
				return "", Odin_Type{}, rerr
			}
			bs, berr := ir_binop_str(bin_op, vt, cur_s, rhs_s)
			if berr != "" {
				return "", Odin_Type{}, berr
			}
			nsubst[aid.name] = bs
			continue
		}
		return "", Odin_Type{}, "unsupported"
	}
	return "", Odin_Type{}, "unsupported"
}

@(private)
emit_ir_expr :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	types: ^map[string]Odin_Type,
	subst: ^map[string]string,
	expr: ^ast.Expr,
	expected: Odin_Type,
	depth: int,
) -> (string, Odin_Type, string) {
	if expr == nil {
		return "", Odin_Type{}, "unsupported"
	}
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		if n.name == "true" || n.name == "false" {
			return fmt.tprintf("(.litBool %s)", n.name), Odin_Type{kind = .BOOL}, ""
		}
		if bv, is_mono_bool := ctx.mono_bools[n.name]; is_mono_bool {
			return fmt.tprintf("(.litBool %s)", bv ? "true" : "false"), Odin_Type{kind = .BOOL}, ""
		}
		if n.name == "nil" {
			return "", Odin_Type{}, "unsupported"
		}
		if sub_s, has_subst := subst^[n.name]; has_subst {
			t := types^[n.name]
			if t.kind == .INVALID { t = expected }
			return sub_s, t, ""
		}
		if t, has_type := types^[n.name]; has_type {
			return fmt.tprintf("(.var %s)", ir_quote(n.name)), t, ""
		}
		key := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = n.name})
		if ci, cok := ctx.consts[key]; cok {
			#partial switch ci.type.kind {
			case .U8:  return fmt.tprintf("(.litU8 %d)", ci.val_u64), ci.type, ""
			case .U64: return fmt.tprintf("(.litU64 %d)", ci.val_u64), ci.type, ""
			case .I64: return fmt.tprintf("(.litI64 %d)", ci.val_i64), ci.type, ""
			}
			return "", Odin_Type{}, "unsupported"
		}
		return "", Odin_Type{}, "unsupported"

	case ^ast.Basic_Lit:
		#partial switch n.tok.kind {
		case .Integer:
			t := expected
			if t.kind == .INVALID || !is_int_kind(t.kind) {
				t = Odin_Type{kind = .I64}
			}
			#partial switch t.kind {
			case .U8:
				uv, ok := strconv.parse_u64(n.tok.text)
				if !ok || uv > 255 {
					return "", Odin_Type{}, "unsupported"
				}
				return fmt.tprintf("(.litU8 %d)", uv), t, ""
			case .U64:
				uv, ok := strconv.parse_u64(n.tok.text)
				if !ok {
					return "", Odin_Type{}, "unsupported"
				}
				return fmt.tprintf("(.litU64 %d)", uv), t, ""
			case .I64:
				iv, ok := strconv.parse_i64(n.tok.text)
				if !ok {
					return "", Odin_Type{}, "unsupported"
				}
				return fmt.tprintf("(.litI64 %d)", iv), t, ""
			}
			return "", Odin_Type{}, "unsupported"
		case .Rune:
			ch, ok := parse_rune_byte(n.tok.text)
			if !ok {
				return "", Odin_Type{}, "unsupported"
			}
			t := expected
			if t.kind != .U8 && t.kind != .I64 {
				t = Odin_Type{kind = .U8}
			}
			if t.kind == .U8 {
				return fmt.tprintf("(.litU8 %d)", ch), t, ""
			}
			return fmt.tprintf("(.litI64 %d)", i64(ch)), t, ""
		case .String:
			bytes, pok := parse_string_bytes(n.tok.text)
			if !pok {
				return "", Odin_Type{}, "unsupported"
			}
			if len(bytes) == 0 {
				return "(.litBytes #[])", Odin_Type{kind = .STRING}, ""
			}
			parts := make([]string, len(bytes))
			for b, i in bytes {
				parts[i] = fmt.tprintf("%d", b)
			}
			return fmt.tprintf("(.litBytes #[%s])", strings.join(parts, ", ")), Odin_Type{kind = .STRING}, ""
		}
		return "", Odin_Type{}, "unsupported"

	case ^ast.Unary_Expr:
		if n.op.kind == .Not {
			inner_s, _, ierr := emit_ir_expr(ctx, pinfo, types, subst, n.expr, Odin_Type{kind = .BOOL}, depth)
			if ierr != "" {
				return "", Odin_Type{}, ierr
			}
			return fmt.tprintf("(.unNot %s)", inner_s), Odin_Type{kind = .BOOL}, ""
		}
		if n.op.kind == .Xor {
			// Bitwise-not on U64: `x ^^^ 0xFFFF...` is exact (~x == x xor all-ones).
			inner_s, inner_t, ierr := emit_ir_expr(ctx, pinfo, types, subst, n.expr, Odin_Type{kind = .U64}, depth)
			if ierr != "" || inner_t.kind != .U64 {
				return "", Odin_Type{}, "unsupported"
			}
			return fmt.tprintf("(.binXorU64 %s (.litU64 18446744073709551615))", inner_s), Odin_Type{kind = .U64}, ""
		}
		return "", Odin_Type{}, "unsupported"

	case ^ast.Ternary_If_Expr:
		cs_s, _, cerr := emit_ir_expr(ctx, pinfo, types, subst, n.cond, Odin_Type{kind = .BOOL}, depth)
		if cerr != "" {
			return "", Odin_Type{}, cerr
		}
		res_t := expected
		if res_t.kind == .INVALID {
			loc := ir_locals(types)
			if xt, xok := infer_expr_type(ctx, pinfo, &loc, n.x); xok {
				res_t = xt
			} else if yt, yok := infer_expr_type(ctx, pinfo, &loc, n.y); yok {
				res_t = yt
			}
		}
		xs_s, xt_t, xerr := emit_ir_expr(ctx, pinfo, types, subst, n.x, res_t, depth)
		if xerr != "" {
			return "", Odin_Type{}, xerr
		}
		ys_s, yt_t, yerr := emit_ir_expr(ctx, pinfo, types, subst, n.y, xt_t, depth)
		if yerr != "" {
			return "", Odin_Type{}, yerr
		}
		if !types_equal(xt_t, yt_t) {
			return "", Odin_Type{}, "unsupported"
		}
		return fmt.tprintf("(.ternary %s %s %s)", cs_s, xs_s, ys_s), xt_t, ""

	case ^ast.Type_Cast:
		to_t, terr := resolve_type_expr(ctx, pinfo.pkg, n.type)
		if terr != "" {
			return "", Odin_Type{}, "unsupported"
		}
		if to_t.kind == .RAWPTR {
			s, err := emit_ir_rawptr(ctx, pinfo, types, subst, n.expr, depth)
			if err != "" {
				return "", Odin_Type{}, err
			}
			return s, Odin_Type{kind = .RAWPTR}, ""
		}
		if _, is_lit := ast.unparen_expr(n.expr).derived.(^ast.Basic_Lit); is_lit {
			return emit_ir_expr(ctx, pinfo, types, subst, n.expr, to_t, depth)
		}
		loc := ir_locals(types)
		from_t := to_t
		if inferred, iok := infer_expr_type(ctx, pinfo, &loc, n.expr); iok {
			from_t = inferred
		}
		inner_s, _, ierr := emit_ir_expr(ctx, pinfo, types, subst, n.expr, from_t, depth)
		if ierr != "" {
			return "", Odin_Type{}, ierr
		}
		if types_equal(from_t, to_t) {
			return inner_s, to_t, ""
		}
		if to_t.kind == .U64 && from_t.kind == .I64 {
			return fmt.tprintf("(.castI64ToU64 %s)", inner_s), to_t, ""
		}
		if to_t.kind == .I64 && from_t.kind == .U64 {
			return fmt.tprintf("(.castU64ToI64 %s)", inner_s), to_t, ""
		}
		return "", Odin_Type{}, "unsupported"

	case ^ast.Deref_Expr:
		if elem_t, ptr_inner, is_heap := heap_ptr_cast_elem(ctx, pinfo, n.expr); is_heap {
			read_ctor := ""
			#partial switch elem_t.kind {
			case .U64: read_ctor = "readU64LE"
			case .U8:  read_ctor = "readByte"
			case:
				return "", Odin_Type{}, "unsupported"
			}
			ps, _, perr := emit_ir_expr(ctx, pinfo, types, subst, ptr_inner, Odin_Type{kind = .RAWPTR}, depth)
			if perr != "" {
				return "", Odin_Type{}, perr
			}
			return fmt.tprintf("(.%s %s)", read_ctor, ps), elem_t, ""
		}
		return "", Odin_Type{}, "unsupported"

	case ^ast.Index_Expr:
		loc := ir_locals(types)
		bt, bok := infer_expr_type(ctx, pinfo, &loc, n.expr)
		if !bok || (bt.kind != .SLICE && bt.kind != .STRING) {
			return "", Odin_Type{}, "unsupported"
		}
		if bt.kind == .SLICE && (bt.elem == nil || bt.elem.kind != .U8) {
			return "", Odin_Type{}, "unsupported"
		}
		bs_s, bs_t, berr := emit_ir_expr(ctx, pinfo, types, subst, n.expr, bt, depth)
		if berr != "" || !types_equal(bs_t, bt) {
			return "", Odin_Type{}, "unsupported"
		}
		is_s, is_t, ierr := emit_ir_expr(ctx, pinfo, types, subst, n.index, Odin_Type{kind = .I64}, depth)
		if ierr != "" || is_t.kind != .I64 {
			return "", Odin_Type{}, "unsupported"
		}
		return fmt.tprintf("(.sliceGet %s %s)", bs_s, is_s), Odin_Type{kind = .U8}, ""

	case ^ast.Slice_Expr:
		if n.interval.kind != .Colon {
			return "", Odin_Type{}, "unsupported"
		}
		loc := ir_locals(types)
		bt, bok := infer_expr_type(ctx, pinfo, &loc, n.expr)
		if !bok || (bt.kind != .SLICE && bt.kind != .STRING) {
			return "", Odin_Type{}, "unsupported"
		}
		bs_s, bs_t, berr := emit_ir_expr(ctx, pinfo, types, subst, n.expr, bt, depth)
		if berr != "" || !types_equal(bs_t, bt) {
			return "", Odin_Type{}, "unsupported"
		}
		lo_s := "(.litI64 0)"
		if n.low != nil {
			ls_s, ls_t, lerr := emit_ir_expr(ctx, pinfo, types, subst, n.low, Odin_Type{kind = .I64}, depth)
			if lerr != "" || ls_t.kind != .I64 {
				return "", Odin_Type{}, "unsupported"
			}
			lo_s = ls_s
		}
		hi_s := fmt.tprintf("(.sliceLen %s)", bs_s)
		if n.high != nil {
			hs_s, hs_t, herr := emit_ir_expr(ctx, pinfo, types, subst, n.high, Odin_Type{kind = .I64}, depth)
			if herr != "" || hs_t.kind != .I64 {
				return "", Odin_Type{}, "unsupported"
			}
			hi_s = hs_s
		}
		return fmt.tprintf("(.sliceSub %s %s %s)", bs_s, lo_s, hi_s), bt, ""

	case ^ast.Binary_Expr:
		loc := ir_locals(types)
		lt, lt_ok := infer_expr_type(ctx, pinfo, &loc, n.left)
		rt, rt_ok := infer_expr_type(ctx, pinfo, &loc, n.right)
		if n.op.kind == .Add && ((lt_ok && lt.kind == .RAWPTR) || (rt_ok && rt.kind == .RAWPTR)) {
			ptr_e := n.left
			off_e := n.right
			if rt_ok && rt.kind == .RAWPTR && !(lt_ok && lt.kind == .RAWPTR) {
				ptr_e = n.right; off_e = n.left
			}
			ps, _, perr := emit_ir_expr(ctx, pinfo, types, subst, ptr_e, Odin_Type{kind = .RAWPTR}, depth)
			if perr != "" {
				return "", Odin_Type{}, perr
			}
			os_s, _, oerr := emit_ir_expr(ctx, pinfo, types, subst, off_e, Odin_Type{kind = .I64}, depth)
			if oerr != "" {
				return "", Odin_Type{}, oerr
			}
			return fmt.tprintf("(.ptrAdd %s %s)", ps, os_s), Odin_Type{kind = .RAWPTR}, ""
		}
		#partial switch n.op.kind {
		case .Cmp_And, .Cmp_Or:
			ls_s, _, lerr := emit_ir_expr(ctx, pinfo, types, subst, n.left, Odin_Type{kind = .BOOL}, depth)
			if lerr != "" {
				return "", Odin_Type{}, lerr
			}
			rs_s, _, rerr := emit_ir_expr(ctx, pinfo, types, subst, n.right, Odin_Type{kind = .BOOL}, depth)
			if rerr != "" {
				return "", Odin_Type{}, rerr
			}
			ctor_name := n.op.kind == .Cmp_And ? "binAndBool" : "binOrBool"
			return fmt.tprintf("(.%s %s %s)", ctor_name, ls_s, rs_s), Odin_Type{kind = .BOOL}, ""

		case .Cmp_Eq, .Not_Eq, .Lt, .Lt_Eq, .Gt, .Gt_Eq:
			operand_t := expected
			if lt_ok {
				operand_t = lt
			} else if rt_ok {
				operand_t = rt
			}
			if operand_t.kind == .INVALID {
				return "", Odin_Type{}, "unsupported"
			}
			ls_s, ls_t, lerr := emit_ir_expr(ctx, pinfo, types, subst, n.left, operand_t, depth)
			if lerr != "" {
				return "", Odin_Type{}, lerr
			}
			rs_s, rs_t, rerr := emit_ir_expr(ctx, pinfo, types, subst, n.right, ls_t, depth)
			if rerr != "" {
				return "", Odin_Type{}, rerr
			}
			if !types_equal(ls_t, rs_t) {
				return "", Odin_Type{}, "unsupported"
			}
			cmp_ctor := ""
			if ls_t.kind == .U8 {
				#partial switch n.op.kind {
				case .Cmp_Eq: cmp_ctor = "binEqU8"
				case .Lt_Eq:  cmp_ctor = "binLeU8"
				case .Gt_Eq:  cmp_ctor = "binGeU8"
				case:
					return "", Odin_Type{}, "unsupported"
				}
			} else if ls_t.kind == .U64 {
				#partial switch n.op.kind {
				case .Cmp_Eq: cmp_ctor = "binEqU64"
				case .Not_Eq: cmp_ctor = "binNeU64"
				case .Lt:     cmp_ctor = "binLtU64"
				case:
					return "", Odin_Type{}, "unsupported"
				}
			} else if ls_t.kind == .I64 {
				#partial switch n.op.kind {
				case .Lt:     cmp_ctor = "binLtI64"
				case .Lt_Eq:  cmp_ctor = "binLeI64"
				case .Gt_Eq:  cmp_ctor = "binGeI64"
				case:
					return "", Odin_Type{}, "unsupported"
				}
			} else {
				return "", Odin_Type{}, "unsupported"
			}
			return fmt.tprintf("(.%s %s %s)", cmp_ctor, ls_s, rs_s), Odin_Type{kind = .BOOL}, ""

		case .Shl, .Shr:
			t := expected
			if lt_ok {
				t = lt
			}
			if t.kind == .INVALID {
				return "", Odin_Type{}, "unsupported"
			}
			ls_s, _, lerr := emit_ir_expr(ctx, pinfo, types, subst, n.left, t, depth)
			if lerr != "" {
				return "", Odin_Type{}, lerr
			}
			// OdinIR binShlU64/binShrU64 require a U64 right operand.
			if rt_ok && !types_equal(rt, t) {
				return "", Odin_Type{}, "unsupported"
			}
			rs_expected := t
			rs_s, _, rerr := emit_ir_expr(ctx, pinfo, types, subst, n.right, rs_expected, depth)
			if rerr != "" {
				return "", Odin_Type{}, rerr
			}
			bs, berr := ir_binop_str(n.op.kind, t, ls_s, rs_s)
			if berr != "" {
				return "", Odin_Type{}, berr
			}
			return bs, t, ""

		case .Add, .Sub, .Mul, .And, .Or, .Xor:
			t := expected
			if t.kind == .INVALID || !is_int_kind(t.kind) {
				if lt_ok {
					t = lt
				} else if rt_ok {
					t = rt
				}
			}
			if t.kind == .INVALID || !is_int_kind(t.kind) {
				return "", Odin_Type{}, "unsupported"
			}
			ls_s, _, lerr := emit_ir_expr(ctx, pinfo, types, subst, n.left, t, depth)
			if lerr != "" {
				return "", Odin_Type{}, lerr
			}
			rs_s, _, rerr := emit_ir_expr(ctx, pinfo, types, subst, n.right, t, depth)
			if rerr != "" {
				return "", Odin_Type{}, rerr
			}
			bs, berr := ir_binop_str(n.op.kind, t, ls_s, rs_s)
			if berr != "" {
				return "", Odin_Type{}, berr
			}
			return bs, t, ""
		}
		return "", Odin_Type{}, "unsupported"

	case ^ast.Call_Expr:
		return emit_ir_call_expr(ctx, pinfo, types, subst, n, expected, depth)
	}
	return "", Odin_Type{}, "unsupported"
}

@(private)
extract_addr_of_mut_local :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr, ptr_t: Odin_Type) -> (string, bool) {
	if ptr_t.kind != .PTR || ptr_t.elem == nil { return "", false }
	un, is_un := ast.unparen_expr(expr).derived.(^ast.Unary_Expr)
	if !is_un || un.op.kind != .And { return "", false }
	id, is_id := ast.unparen_expr(un.expr).derived.(^ast.Ident)
	if !is_id { return "", false }
	li, ok := locals[id.name]
	if !ok || !li.is_mut { return "", false }
	if !types_equal(li.type, ptr_t.elem^) { return "", false }
	if ptr_t.elem.is_dyn != li.type.is_dyn { return "", false }
	return id.name, true
}

@(private)
emit_local_void_proc_inline :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	name: string,
	plit: ^ast.Proc_Lit,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if ctx.sep_heap {
		return pos_err(call.pos, "local procedure inlining is unsupported in sep-heap mode")
	}
	if pinfo.inlining_procs[name] {
		return pos_err(call.pos, "recursive local procedure '%s' is unsupported", name)
	}
	pinfo.inlining_procs[name] = true
	defer delete_key(&pinfo.inlining_procs, name)

	if plit.type == nil || plit.type.params == nil || plit.body == nil {
		return pos_err(call.pos, "malformed local procedure '%s'", name)
	}

	Inline_Param :: struct {
		name: string,
		type: Odin_Type,
	}
	params: [dynamic]Inline_Param
	for fld in plit.type.params.list {
		if fld.type == nil || fld.default_value != nil {
			return pos_err(fld.pos, "local procedure '%s' parameters require explicit types without defaults", name)
		}
		pt, perr := resolve_type_expr(ctx, pinfo.pkg, fld.type)
		if perr != "" { return perr }
		for nm in fld.names {
			id, id_ok := nm.derived.(^ast.Ident)
			if !id_ok || id.name == "_" {
				return pos_err(nm.pos, "unsupported local procedure parameter name")
			}
			append(&params, Inline_Param{name = id.name, type = pt})
		}
	}
	if len(call.args) != len(params) {
		return pos_err(call.pos, "wrong argument count in call to local procedure '%s'", name)
	}

	Ptr_Target :: struct {
		param_name:    string,
		param_type:    Odin_Type,
		caller_var:    string,
		is_addr_local: bool,
	}
	ptr_targets: [dynamic]Ptr_Target
	seen_targets := make(map[string]bool)
	val_tmps := make([]string, len(params))

	for prm, i in params {
		arg := call.args[i]
		if prm.type.kind == .PTR && prm.type.elem != nil {
			if id, is_id := ast.unparen_expr(arg).derived.(^ast.Ident); is_id {
				li, lok := locals[id.name]
				if !lok || !li.is_mut || !types_equal(li.type, prm.type) {
					return pos_err(arg.pos, "pointer argument to local procedure '%s' must be a mutable pointer local", name)
				}
				if seen_targets[id.name] {
					return pos_err(arg.pos, "aliasing arguments to local procedure '%s' (duplicate '%s')", name, id.name)
				}
				seen_targets[id.name] = true
				append(&ptr_targets, Ptr_Target{param_name = prm.name, param_type = prm.type, caller_var = id.name, is_addr_local = false})
			} else if local_nm, is_addr := extract_addr_of_mut_local(locals, arg, prm.type); is_addr {
				if seen_targets[local_nm] {
					return pos_err(arg.pos, "aliasing arguments to local procedure '%s' (duplicate '%s')", name, local_nm)
				}
				seen_targets[local_nm] = true
				append(&ptr_targets, Ptr_Target{param_name = prm.name, param_type = prm.type, caller_var = local_nm, is_addr_local = true})
			} else {
				return pos_err(arg.pos, "pointer argument to local procedure '%s' must be a mutable pointer or &local", name)
			}
		} else if prm.type.kind == .SLICE {
			return pos_err(arg.pos, "slice parameter in local procedure '%s' is unsupported", name)
		} else {
			as, at, aerr := hoist_mut_expr(ctx, pinfo, locals, arg, prm.type, indent, sb)
			if aerr != "" { return aerr }
			if !types_equal(at, prm.type) {
				return pos_err(arg.pos, "argument type mismatch in call to local procedure '%s'", name)
			}
			vtmp := next_tmp(ctx, "iarg")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := %s\n", vtmp, lean_type_name(prm.type), as)
			val_tmps[i] = vtmp
		}
	}
	if len(ptr_targets) == 0 {
		return pos_err(call.pos, "local void procedure '%s' must take at least one pointer parameter", name)
	}

	// Build isolated local environment (zero implicit capture of outer mutable locals).
	inline_locals := make(map[string]Local_Info)
	ret_names := make([]string, len(ptr_targets))
	ret_types := make([]string, len(ptr_targets))
	for prm in params {
		if prm.type.kind != .PTR {
			inline_locals[prm.name] = Local_Info{type = prm.type, is_mut = false}
		}
	}
	for pt, i in ptr_targets {
		inline_locals[pt.param_name] = Local_Info{type = pt.param_type, is_mut = true}
		ret_names[i] = pt.param_name
		ret_types[i] = lean_type_name(pt.param_type)
	}

	ret_expr := tuple_of_vars(&inline_locals, ret_names)
	ret_type_str := len(ret_types) == 1 ? ret_types[0] : fmt.tprintf("(%s)", strings.join(ret_types, " × "))

	res_tmp := next_tmp(ctx, "inl")
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : %s ← (do\n", res_tmp, ret_type_str)
	for prm, i in params {
		if prm.type.kind != .PTR {
			write_indent(sb, indent + 2)
			fmt.sbprintf(sb, "let %s : %s := %s\n", lean_ident(prm.name), lean_type_name(prm.type), val_tmps[i])
		}
	}
	for pt in ptr_targets {
		write_indent(sb, indent + 2)
		if pt.is_addr_local {
			fmt.sbprintf(sb, "let mut %s : %s := (some %s)\n", lean_ident(pt.param_name), lean_type_name(pt.param_type), local_lean_name(locals, pt.caller_var))
		} else {
			fmt.sbprintf(sb, "let mut %s : %s := %s\n", lean_ident(pt.param_name), lean_type_name(pt.param_type), local_lean_name(locals, pt.caller_var))
		}
	}

	saved_ret := pinfo.local_inline_ret_expr
	pinfo.local_inline_ret_expr = ret_expr
	saved_post := pinfo.cur_loop_post
	pinfo.cur_loop_post = nil
	saved_emitted := pinfo.emitted_mut_locals
	pinfo.emitted_mut_locals = fresh_emitted_mut_locals(&inline_locals, ret_names)
	defer {
		pinfo.local_inline_ret_expr = saved_ret
		pinfo.cur_loop_post = saved_post
		pinfo.emitted_mut_locals = saved_emitted
	}

	if berr := translate_stmt(ctx, pinfo, &inline_locals, plit.body, indent + 2, 0, nil, sb); berr != "" {
		return berr
	}
	ends_with_ret := false
	if blk, is_blk := plit.body.derived.(^ast.Block_Stmt); is_blk && len(blk.stmts) > 0 {
		_, ends_with_ret = blk.stmts[len(blk.stmts) - 1].derived.(^ast.Return_Stmt)
	}
	if !ends_with_ret {
		write_indent(sb, indent + 2)
		fmt.sbprintf(sb, "return %s\n", ret_expr)
	}
	write_indent(sb, indent)
	fmt.sbprintf(sb, ": Result %s)\n", ret_type_str)

	for pt, i in ptr_targets {
		proj := len(ptr_targets) == 1 ? res_tmp : tuple_proj_str(res_tmp, i, len(ptr_targets))
		write_indent(sb, indent)
		if pt.is_addr_local {
			fmt.sbprintf(sb, "%s := (← derefMut (%s))\n", local_lean_name(locals, pt.caller_var), proj)
		} else {
			fmt.sbprintf(sb, "%s := %s\n", local_lean_name(locals, pt.caller_var), proj)
		}
	}
	return ""
}

@(private)
type_contains_opaque :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> bool {
	switch t.kind {
	case .OPAQUE:
		return true
	case .ARRAY, .SLICE, .PTR:
		return t.elem != nil && type_contains_opaque(ctx, t.elem^)
	case .STRUCT:
		if sinfo, ok := ctx.structs[Sym_Key{pkg = t.pkg, name = t.name}]; ok {
			return sinfo.has_opaque
		}
		for sinfo in ctx.ordered_structs {
			if sinfo.lean_name == t.name { return sinfo.has_opaque }
		}
		return false
	case .TUPLE:
		for e in t.elems {
			if type_contains_opaque(ctx, e) { return true }
		}
		return false
	case .INVALID, .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .F64, .STRING, .STRING_BUILDER, .ENUM, .RAWPTR, .HEAP_ARR_PTR, .HEAP_STRUCT_PTR, .HEAP_BYTE_SLICE, .HEAP_SCALAR_PTR, .HEAP_I64_SLICE, .SEP_HEAP, .ENUM_TABLE:
		return false
	}
	return false
}

@(private)
expr_root_ident_matches :: proc(e: ^ast.Expr, name: string) -> bool {
	if e == nil { return false }
	u := ast.unparen_expr(e)
	#partial switch n in u.derived {
	case ^ast.Ident:
		return n.name == name
	case ^ast.Selector_Expr:
		return n.field.name == name || expr_root_ident_matches(n.expr, name)
	case ^ast.Index_Expr:
		return expr_root_ident_matches(n.expr, name)
	case ^ast.Slice_Expr:
		return expr_root_ident_matches(n.expr, name)
	case ^ast.Deref_Expr:
		return expr_root_ident_matches(n.expr, name)
	}
	return false
}

@(private)
expr_mutates_or_addrs_global :: proc(e: ^ast.Expr, name: string) -> bool {
	if e == nil { return false }
	u := ast.unparen_expr(e)
	#partial switch n in u.derived {
	case ^ast.Unary_Expr:
		if n.op.kind == .And && expr_root_ident_matches(n.expr, name) { return true }
		return expr_mutates_or_addrs_global(n.expr, name)
	case ^ast.Binary_Expr:
		return expr_mutates_or_addrs_global(n.left, name) || expr_mutates_or_addrs_global(n.right, name)
	case ^ast.Call_Expr:
		if cid, cok := ast.unparen_expr(n.expr).derived.(^ast.Ident); cok && cid.name == "copy" && len(n.args) >= 1 {
			if expr_root_ident_matches(n.args[0], name) { return true }
		}
		if expr_mutates_or_addrs_global(n.expr, name) { return true }
		for a in n.args { if expr_mutates_or_addrs_global(a, name) { return true } }
	case ^ast.Index_Expr:
		return expr_mutates_or_addrs_global(n.expr, name) || expr_mutates_or_addrs_global(n.index, name)
	case ^ast.Slice_Expr:
		return expr_mutates_or_addrs_global(n.expr, name) || expr_mutates_or_addrs_global(n.low, name) || expr_mutates_or_addrs_global(n.high, name)
	case ^ast.Selector_Expr:
		return expr_mutates_or_addrs_global(n.expr, name)
	case ^ast.Deref_Expr:
		return expr_mutates_or_addrs_global(n.expr, name)
	case ^ast.Type_Cast:
		return expr_mutates_or_addrs_global(n.expr, name)
	case ^ast.Ternary_If_Expr:
		return expr_mutates_or_addrs_global(n.cond, name) || expr_mutates_or_addrs_global(n.x, name) || expr_mutates_or_addrs_global(n.y, name)
	case ^ast.Comp_Lit:
		for el in n.elems { if expr_mutates_or_addrs_global(el, name) { return true } }
	case ^ast.Field_Value:
		return expr_mutates_or_addrs_global(n.value, name)
	case ^ast.Proc_Lit:
		return stmt_mutates_or_addrs_global(n.body, name)
	}
	return false
}

@(private)
stmt_mutates_or_addrs_global :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts { if stmt_mutates_or_addrs_global(st, name) { return true } }
	case ^ast.Assign_Stmt:
		for l in s.lhs {
			if expr_root_ident_matches(l, name) || expr_mutates_or_addrs_global(l, name) { return true }
		}
		for r in s.rhs { if expr_mutates_or_addrs_global(r, name) { return true } }
	case ^ast.Value_Decl:
		for v in s.values { if expr_mutates_or_addrs_global(v, name) { return true } }
	case ^ast.Expr_Stmt:
		return expr_mutates_or_addrs_global(s.expr, name)
	case ^ast.Return_Stmt:
		for r in s.results { if expr_mutates_or_addrs_global(r, name) { return true } }
	case ^ast.If_Stmt:
		return stmt_mutates_or_addrs_global(s.init, name) || expr_mutates_or_addrs_global(s.cond, name) ||
			stmt_mutates_or_addrs_global(s.body, name) || stmt_mutates_or_addrs_global(s.else_stmt, name)
	case ^ast.When_Stmt:
		return stmt_mutates_or_addrs_global(s.body, name) || stmt_mutates_or_addrs_global(s.else_stmt, name)
	case ^ast.For_Stmt:
		return stmt_mutates_or_addrs_global(s.init, name) || expr_mutates_or_addrs_global(s.cond, name) ||
			stmt_mutates_or_addrs_global(s.post, name) || stmt_mutates_or_addrs_global(s.body, name)
	case ^ast.Range_Stmt:
		return stmt_mutates_or_addrs_global(s.init, name) || expr_mutates_or_addrs_global(s.expr, name) ||
			stmt_mutates_or_addrs_global(s.body, name)
	case ^ast.Switch_Stmt:
		return stmt_mutates_or_addrs_global(s.init, name) || expr_mutates_or_addrs_global(s.cond, name) ||
			stmt_mutates_or_addrs_global(s.body, name)
	case ^ast.Case_Clause:
		for st in s.body { if stmt_mutates_or_addrs_global(st, name) { return true } }
	case ^ast.Defer_Stmt:
		return stmt_mutates_or_addrs_global(s.stmt, name)
	}
	return false
}

@(private)
global_is_mutated_or_addred :: proc(ctx: ^Capture_Ctx, name: string) -> bool {
	for src in ctx.sources {
		for decl in src.file.decls {
			if stmt_mutates_or_addrs_global(decl, name) {
				return true
			}
		}
	}
	return false
}

@(private)
parse_enum_table_string_lit :: proc(e: ^ast.Expr) -> (string, string) {
	lit, lok := ast.unparen_expr(e).derived.(^ast.Basic_Lit)
	if !lok || lit.tok.kind != .String {
		return "", pos_err(e.pos, "enum table element must be a string literal")
	}
	bytes, pok := parse_string_bytes(lit.tok.text)
	if !pok {
		return "", pos_err(e.pos, "unsupported string literal %s in enum table", lit.tok.text)
	}
	if len(bytes) == 0 {
		return "(#[] : OdinString)", ""
	}
	parts := make([]string, len(bytes))
	for b, i in bytes {
		parts[i] = fmt.tprintf("(%d : U8)", b)
	}
	return fmt.tprintf("(#[%s] : OdinString)", strings.join(parts, ", ")), ""
}

@(private)
parse_enum_table_key :: proc(key_expr: ^ast.Expr, einfo: ^Enum_Info) -> (int, string) {
	u := ast.unparen_expr(key_expr)
	vname := ""
	if imp, ok := u.derived.(^ast.Implicit_Selector_Expr); ok {
		vname = imp.field.name
	} else if sel, sok := u.derived.(^ast.Selector_Expr); sok {
		vname = sel.field.name
	} else {
		return -1, pos_err(key_expr.pos, "enum table entry must be keyed by an enum variant")
	}
	for v, vi in einfo.variants {
		if v == vname { return vi, "" }
	}
	return -1, pos_err(key_expr.pos, "unknown variant '%s' for enum '%s'", vname, einfo.odin_name)
}

@(private)
resolve_enum_for_table :: proc(ctx: ^Capture_Ctx, pkg: string, len_expr: ^ast.Expr) -> (^Enum_Info, string) {
	t, terr := resolve_type_expr(ctx, pkg, len_expr)
	if terr != "" { return nil, terr }
	if t.kind != .ENUM {
		return nil, pos_err(len_expr.pos, "enum table index type must be an enum")
	}
	einfo, eok := find_enum_by_lean(ctx, t.name)
	if !eok {
		return nil, pos_err(len_expr.pos, "missing enum info for '%s'", t.name)
	}
	if einfo.is_backed {
		return nil, pos_err(len_expr.pos, "backed enum '%s' is unsupported as enum table index", t.name)
	}
	return einfo, ""
}

@(private)
resolve_enum_table :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key, pos: tokenizer.Pos) -> (^Enum_Table_Info, string) {
	key := canonical_key(ctx, key_in)
	et, ok := ctx.enum_tables[key]
	if !ok {
		return nil, pos_err(pos, "unknown enum table '%s'", key_in.name)
	}
	if ctx.visited_enum_tables[key] {
		return et, ""
	}
	if global_is_mutated_or_addred(ctx, et.odin_name) {
		return nil, pos_err(pos, "enum table '%s' is mutated or address-taken (fail-closed)", et.odin_name)
	}
	comp := et.comp_lit
	if comp == nil || comp.type == nil {
		return nil, pos_err(pos, "invalid enum table '%s'", et.odin_name)
	}
	outer_at, is_outer_arr := ast.unparen_expr(comp.type).derived.(^ast.Array_Type)
	if !is_outer_arr || outer_at.len == nil || outer_at.tag != nil {
		return nil, pos_err(comp.pos, "enum table '%s' must be an enumerated array", et.odin_name)
	}
	outer_enum, oerr := resolve_enum_for_table(ctx, et.pkg, outer_at.len)
	if oerr != "" { return nil, oerr }

	// Check 1D [E]string vs 2D [E1][E2]string.
	if inner_at, is_inner_arr := ast.unparen_expr(outer_at.elem).derived.(^ast.Array_Type); is_inner_arr {
		if inner_at.len == nil || inner_at.tag != nil {
			return nil, pos_err(inner_at.pos, "2D enum table '%s' inner dimension must be an enumerated array", et.odin_name)
		}
		inner_enum, ierr := resolve_enum_for_table(ctx, et.pkg, inner_at.len)
		if ierr != "" { return nil, ierr }
		elem_t, eerr := resolve_type_expr(ctx, et.pkg, inner_at.elem)
		if eerr != "" { return nil, eerr }
		if elem_t.kind != .STRING {
			return nil, pos_err(inner_at.elem.pos, "enum table '%s' element type must be string", et.odin_name)
		}
		vals_2d := make([][]string, len(outer_enum.variants))
		seen_outer := make([]bool, len(outer_enum.variants))
		for oi in 0 ..< len(outer_enum.variants) {
			vals_2d[oi] = make([]string, len(inner_enum.variants))
			for ii in 0 ..< len(inner_enum.variants) {
				vals_2d[oi][ii] = "(#[] : OdinString)"
			}
		}
		for el in comp.elems {
			fv, is_fv := el.derived.(^ast.Field_Value)
			if !is_fv {
				return nil, pos_err(el.pos, "2D enum table '%s' entries must use explicit enum keys", et.odin_name)
			}
			oi, kerr := parse_enum_table_key(fv.field, outer_enum)
			if kerr != "" { return nil, kerr }
			if seen_outer[oi] {
				return nil, pos_err(el.pos, "duplicate outer key in enum table '%s'", et.odin_name)
			}
			seen_outer[oi] = true
			inner_comp, is_ic := ast.unparen_expr(fv.value).derived.(^ast.Comp_Lit)
			if !is_ic {
				return nil, pos_err(fv.value.pos, "2D enum table '%s' row must be a compound literal", et.odin_name)
			}
			seen_inner := make([]bool, len(inner_enum.variants))
			for iel in inner_comp.elems {
				ifv, is_ifv := iel.derived.(^ast.Field_Value)
				if !is_ifv {
					return nil, pos_err(iel.pos, "2D enum table '%s' inner entries must use explicit enum keys", et.odin_name)
				}
				ii, ikerr := parse_enum_table_key(ifv.field, inner_enum)
				if ikerr != "" { return nil, ikerr }
				if seen_inner[ii] {
					return nil, pos_err(iel.pos, "duplicate inner key in enum table '%s'", et.odin_name)
				}
				seen_inner[ii] = true
				slean, serr := parse_enum_table_string_lit(ifv.value)
				if serr != "" { return nil, serr }
				vals_2d[oi][ii] = slean
			}
		}
		str_t := new(Odin_Type)
		str_t^ = Odin_Type{kind = .STRING}
		inner_t := new(Odin_Type)
		inner_t^ = Odin_Type{kind = .ENUM_TABLE, name = inner_enum.lean_name, elem = str_t}
		et.outer_enum = outer_enum
		et.inner_enum = inner_enum
		et.vals_2d = vals_2d
		et.type = Odin_Type{kind = .ENUM_TABLE, name = outer_enum.lean_name, elem = inner_t}
	} else {
		elem_t, eerr := resolve_type_expr(ctx, et.pkg, outer_at.elem)
		if eerr != "" { return nil, eerr }
		if elem_t.kind != .STRING {
			return nil, pos_err(outer_at.elem.pos, "enum table '%s' element type must be string", et.odin_name)
		}
		vals_1d := make([]string, len(outer_enum.variants))
		seen_outer := make([]bool, len(outer_enum.variants))
		for oi in 0 ..< len(outer_enum.variants) {
			vals_1d[oi] = "(#[] : OdinString)"
		}
		for el in comp.elems {
			fv, is_fv := el.derived.(^ast.Field_Value)
			if !is_fv {
				return nil, pos_err(el.pos, "enum table '%s' entries must use explicit enum keys", et.odin_name)
			}
			oi, kerr := parse_enum_table_key(fv.field, outer_enum)
			if kerr != "" { return nil, kerr }
			if seen_outer[oi] {
				return nil, pos_err(el.pos, "duplicate key in enum table '%s'", et.odin_name)
			}
			seen_outer[oi] = true
			slean, serr := parse_enum_table_string_lit(fv.value)
			if serr != "" { return nil, serr }
			vals_1d[oi] = slean
		}
		str_t := new(Odin_Type)
		str_t^ = Odin_Type{kind = .STRING}
		et.outer_enum = outer_enum
		et.vals_1d = vals_1d
		et.type = Odin_Type{kind = .ENUM_TABLE, name = outer_enum.lean_name, elem = str_t}
	}

	ctx.visited_enum_tables[key] = true
	append(&ctx.ordered_enum_tables, et)
	return et, ""
}

// Stage 23: pure non-capturing local procedures with return values.
@(private)
resolve_local_pure_proc :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	local_name: string,
	plit: ^ast.Proc_Lit,
	pos: tokenizer.Pos,
) -> string {
	if plit.type == nil || plit.type.params == nil {
		return pos_err(pos, "local procedure '%s' must have explicit params", local_name)
	}
	if plit.type.generic || plit.type.diverging {
		return pos_err(pos, "generic or diverging local procedure '%s' is unsupported", local_name)
	}
	synth_name := fmt.tprintf("%s__%s", pinfo.lean_name, local_name)
	synth_key := Sym_Key{pkg = pinfo.pkg, name = synth_name}
	if _, exists := ctx.procs[synth_key]; exists {
		return pos_err(pos, "local procedure '%s' collides with existing procedure '%s'", local_name, synth_name)
	}
	helper := new(Proc_Info)
	helper^ = Proc_Info{
		pkg           = pinfo.pkg,
		odin_name     = local_name,
		lean_name     = synth_name,
		file_path     = pinfo.file_path,
		mut_param_idx = -1,
		lit           = plit,
	}
	helper.inlining_procs[local_name] = true
	ctx.procs[synth_key] = helper
	if err := resolve_proc(ctx, synth_key); err != "" {
		delete_key(&ctx.procs, synth_key)
		return err
	}
	if helper.is_void || helper.mut_param_name != "" || helper.uses_heap || helper.mutates_heap ||
	   helper.uses_stack_alloc || helper.needs_fuel || len(helper.mono_param_indices) > 0 {
		delete_key(&ctx.procs, synth_key)
		return pos_err(pos, "local procedure '%s' must be pure, non-mutating, and non-recursive", local_name)
	}
	pinfo.local_pure_procs[local_name] = helper
	return ""
}

// Stage 23: local immutable 1D [Enum]string enum-table declarations (`tags := [Key_Kind]string{...}`).
@(private)
try_translate_local_enum_table_decl :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	vd: ^ast.Value_Decl,
	indent: int,
	sb: ^strings.Builder,
) -> (bool, string) {
	if vd.type != nil || len(vd.names) != 1 || len(vd.values) != 1 {
		return false, ""
	}
	comp, is_comp := ast.unparen_expr(vd.values[0]).derived.(^ast.Comp_Lit)
	if !is_comp || comp.type == nil {
		return false, ""
	}
	outer_at, is_arr := ast.unparen_expr(comp.type).derived.(^ast.Array_Type)
	if !is_arr || outer_at.len == nil || outer_at.tag != nil {
		return false, ""
	}
	if _, is_const_len := eval_const_len(ctx, pinfo.pkg, outer_at.len); is_const_len {
		return false, ""
	}
	if un, is_un := ast.unparen_expr(outer_at.len).derived.(^ast.Unary_Expr); is_un && un.op.kind == .Question && un.expr == nil {
		return false, ""
	}
	outer_enum, oerr := resolve_enum_for_table(ctx, pinfo.pkg, outer_at.len)
	if oerr != "" {
		return true, oerr
	}
	id, id_ok := vd.names[0].derived.(^ast.Ident)
	if !id_ok || id.name == "_" {
		return true, pos_err(vd.names[0].pos, "unsupported local enum table name")
	}
	if _, shadowed := locals[id.name]; shadowed {
		return true, pos_err(vd.names[0].pos, "local enum table '%s' shadows an existing local", id.name)
	}
	if stmt_mutates_or_addrs_global(pinfo.lit.body, id.name) {
		return true, pos_err(vd.pos, "local enum table '%s' is mutated or address-taken (fail-closed)", id.name)
	}
	elem_t, eerr := resolve_type_expr(ctx, pinfo.pkg, outer_at.elem)
	if eerr != "" {
		return true, eerr
	}
	if elem_t.kind != .STRING {
		return true, pos_err(outer_at.elem.pos, "local enum table '%s' element type must be string", id.name)
	}
	vals_1d := make([]string, len(outer_enum.variants))
	seen := make([]bool, len(outer_enum.variants))
	for oi in 0 ..< len(outer_enum.variants) {
		vals_1d[oi] = "(#[] : OdinString)"
	}
	for el in comp.elems {
		fv, is_fv := el.derived.(^ast.Field_Value)
		if !is_fv {
			return true, pos_err(el.pos, "local enum table '%s' entries must use explicit enum keys", id.name)
		}
		oi, kerr := parse_enum_table_key(fv.field, outer_enum)
		if kerr != "" { return true, kerr }
		if seen[oi] {
			return true, pos_err(el.pos, "duplicate key in local enum table '%s'", id.name)
		}
		seen[oi] = true
		slean, serr := parse_enum_table_string_lit(fv.value)
		if serr != "" { return true, serr }
		vals_1d[oi] = slean
	}
	str_t := new(Odin_Type)
	str_t^ = Odin_Type{kind = .STRING}
	et_type := Odin_Type{kind = .ENUM_TABLE, name = outer_enum.lean_name, elem = str_t}
	kv := next_tmp(ctx, "ek")
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : %s := fun (%s : %s) =>\n", lean_ident(id.name), lean_type_name(et_type), kv, outer_enum.lean_name)
	write_indent(sb, indent + 2)
	fmt.sbprintf(sb, "match %s with\n", kv)
	for v, oi in outer_enum.variants {
		write_indent(sb, indent + 2)
		fmt.sbprintf(sb, "| .%s => %s\n", v, vals_1d[oi])
	}
	locals[id.name] = Local_Info{type = et_type, is_mut = false}
	return true, ""
}

// Stage 23: distinct-scope `let mut` local alpha-renaming helpers.
@(private)
local_lean_name :: proc(locals: ^map[string]Local_Info, name: string) -> string {
	if locals != nil {
		if li, ok := locals[name]; ok && li.lean_name != "" {
			return li.lean_name
		}
	}
	return lean_ident(name)
}

@(private)
alloc_mut_local_lean_name :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	name: string,
) -> string {
	base := lean_ident(name)
	if _, in_scope := locals[name]; !in_scope && pinfo.emitted_mut_locals[base] {
		fresh := next_tmp(ctx, base)
		pinfo.emitted_mut_locals[fresh] = true
		return fresh
	}
	pinfo.emitted_mut_locals[base] = true
	return base
}

@(private)
fresh_emitted_mut_locals :: proc(locals: ^map[string]Local_Info, vars: []string) -> map[string]bool {
	m := make(map[string]bool)
	for v in vars {
		m[local_lean_name(locals, v)] = true
	}
	return m
}

// Stage 23: compile-time constant string `+` folding (fail-closed, bounded depth).
@(private)
looks_like_const_string_add :: proc(expr: ^ast.Expr, depth := 0) -> bool {
	if expr == nil || depth > 32 { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Basic_Lit:
		return n.tok.kind == .String
	case ^ast.Binary_Expr:
		if n.op.kind != .Add { return false }
		return looks_like_const_string_add(n.left, depth + 1) && looks_like_const_string_add(n.right, depth + 1)
	case ^ast.Ident, ^ast.Selector_Expr:
		return true
	}
	return false
}

@(private)
eval_const_string_bytes :: proc(ctx: ^Capture_Ctx, pkg: string, expr: ^ast.Expr, depth := 0) -> ([]u8, bool) {
	if expr == nil || depth > 32 { return nil, false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Basic_Lit:
		if n.tok.kind != .String { return nil, false }
		return parse_string_bytes(n.tok.text)
	case ^ast.Ident:
		key := canonical_key(ctx, Sym_Key{pkg = pkg, name = n.name})
		if ci, cok := ctx.consts[key]; cok && ci.is_string && ci.expr != nil {
			return eval_const_string_bytes(ctx, ci.pkg, ci.expr, depth + 1)
		}
		return nil, false
	case ^ast.Selector_Expr:
		if pid, pok := ast.unparen_expr(n.expr).derived.(^ast.Ident); pok {
			tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
			ckey := canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name})
			if ci, cok := ctx.consts[ckey]; cok && ci.is_string && ci.expr != nil {
				return eval_const_string_bytes(ctx, ci.pkg, ci.expr, depth + 1)
			}
		}
		return nil, false
	case ^ast.Binary_Expr:
		if n.op.kind != .Add { return nil, false }
		lb, lok := eval_const_string_bytes(ctx, pkg, n.left, depth + 1)
		if !lok { return nil, false }
		rb, rok := eval_const_string_bytes(ctx, pkg, n.right, depth + 1)
		if !rok { return nil, false }
		out := make([]u8, len(lb) + len(rb))
		copy(out[:len(lb)], lb)
		copy(out[len(lb):], rb)
		return out, true
	}
	return nil, false
}

@(private)
is_builder_destroy_stmt :: proc(locals: ^map[string]Local_Info, stmt: ^ast.Stmt) -> bool {
	if stmt == nil { return false }
	es, is_es := stmt.derived.(^ast.Expr_Stmt)
	if !is_es { return false }
	call, is_call := ast.unparen_expr(es.expr).derived.(^ast.Call_Expr)
	if !is_call || len(call.args) != 1 { return false }
	sel, is_sel := ast.unparen_expr(call.expr).derived.(^ast.Selector_Expr)
	if !is_sel || sel.field.name != "builder_destroy" { return false }
	pid, is_pid := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
	if !is_pid || pid.name != "strings" { return false }
	uarg, is_uarg := ast.unparen_expr(call.args[0]).derived.(^ast.Unary_Expr)
	if !is_uarg || uarg.op.kind != .And { return false }
	bid, is_bid := ast.unparen_expr(uarg.expr).derived.(^ast.Ident)
	if !is_bid { return false }
	li, lok := locals[bid.name]
	return lok && li.is_mut && li.type.kind == .STRING_BUILDER
}

@(private)
is_proc_param :: proc(pinfo: ^Proc_Info, name: string) -> bool {
	for prm in pinfo.params {
		if prm.name == name { return true }
	}
	return false
}

@(private)
is_pure_dyn_delete_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	stmt: ^ast.Stmt,
) -> (base_var: string, field_name: string, ok: bool) {
	if ctx.sep_heap || stmt == nil { return "", "", false }
	es, is_es := stmt.derived.(^ast.Expr_Stmt)
	if !is_es { return "", "", false }
	call, is_call := ast.unparen_expr(es.expr).derived.(^ast.Call_Expr)
	if !is_call || len(call.args) != 1 { return "", "", false }
	cid, is_cid := ast.unparen_expr(call.expr).derived.(^ast.Ident)
	if !is_cid || cid.name != "delete" { return "", "", false }
	arg := ast.unparen_expr(call.args[0])
	if vid, is_vid := arg.derived.(^ast.Ident); is_vid {
		li, lok := locals[vid.name]
		if lok && !is_proc_param(pinfo, vid.name) && li.type.kind == .SLICE && li.type.is_dyn {
			return vid.name, "", true
		}
		return "", "", false
	}
	if sel, is_sel := arg.derived.(^ast.Selector_Expr); is_sel {
		sid, is_sid := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
		if !is_sid { return "", "", false }
		li, lok := locals[sid.name]
		if !lok || is_proc_param(pinfo, sid.name) || li.type.kind != .STRUCT { return "", "", false }
		sinfo, sok := find_struct_info(ctx, li.type)
		if !sok { return "", "", false }
		for f in sinfo.fields {
			if f.name == sel.field.name && f.type.kind == .SLICE && f.type.readonly_dyn {
				return sid.name, sel.field.name, true
			}
		}
	}
	return "", "", false
}

@(private)
expr_refs_dyn_target :: proc(expr: ^ast.Expr, base_var, field_name: string) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		return n.name == base_var
	case ^ast.Selector_Expr:
		if field_name != "" {
			if sid, is_sid := ast.unparen_expr(n.expr).derived.(^ast.Ident); is_sid && sid.name == base_var {
				return n.field.name == field_name
			}
		}
		return expr_refs_dyn_target(n.expr, base_var, field_name)
	case ^ast.Unary_Expr:
		return expr_refs_dyn_target(n.expr, base_var, field_name)
	case ^ast.Binary_Expr:
		return expr_refs_dyn_target(n.left, base_var, field_name) || expr_refs_dyn_target(n.right, base_var, field_name)
	case ^ast.Ternary_If_Expr:
		return expr_refs_dyn_target(n.cond, base_var, field_name) || expr_refs_dyn_target(n.x, base_var, field_name) || expr_refs_dyn_target(n.y, base_var, field_name)
	case ^ast.Call_Expr:
		if expr_refs_dyn_target(n.expr, base_var, field_name) { return true }
		for a in n.args { if expr_refs_dyn_target(a, base_var, field_name) { return true } }
		return false
	case ^ast.Index_Expr:
		return expr_refs_dyn_target(n.expr, base_var, field_name) || expr_refs_dyn_target(n.index, base_var, field_name)
	case ^ast.Slice_Expr:
		return expr_refs_dyn_target(n.expr, base_var, field_name) || expr_refs_dyn_target(n.low, base_var, field_name) || expr_refs_dyn_target(n.high, base_var, field_name)
	case ^ast.Deref_Expr:
		return expr_refs_dyn_target(n.expr, base_var, field_name)
	case ^ast.Type_Cast:
		return expr_refs_dyn_target(n.expr, base_var, field_name)
	case ^ast.Comp_Lit:
		for el in n.elems { if expr_refs_dyn_target(el, base_var, field_name) { return true } }
		return false
	case ^ast.Field_Value:
		return expr_refs_dyn_target(n.value, base_var, field_name)
	case ^ast.Basic_Lit, ^ast.Implicit_Selector_Expr:
		return false
	}
	return true // fail-closed on any unrecognized expression node
}

@(private)
stmt_refs_dyn_target :: proc(stmt: ^ast.Stmt, base_var, field_name: string) -> bool {
	if stmt == nil { return false }
	#partial switch s in stmt.derived {
	case ^ast.Empty_Stmt, ^ast.Branch_Stmt:
		return false
	case ^ast.Block_Stmt:
		return stmts_ref_dyn_target(s.stmts, base_var, field_name)
	case ^ast.Return_Stmt:
		for r in s.results { if expr_refs_dyn_target(r, base_var, field_name) { return true } }
		return false
	case ^ast.Expr_Stmt:
		return expr_refs_dyn_target(s.expr, base_var, field_name)
	case ^ast.Value_Decl:
		for v in s.values { if expr_refs_dyn_target(v, base_var, field_name) { return true } }
		return false
	case ^ast.Assign_Stmt:
		for l in s.lhs { if expr_refs_dyn_target(l, base_var, field_name) { return true } }
		for r in s.rhs { if expr_refs_dyn_target(r, base_var, field_name) { return true } }
		return false
	case ^ast.If_Stmt:
		return stmt_refs_dyn_target(s.init, base_var, field_name) || expr_refs_dyn_target(s.cond, base_var, field_name) ||
			stmt_refs_dyn_target(s.body, base_var, field_name) || stmt_refs_dyn_target(s.else_stmt, base_var, field_name)
	case ^ast.Switch_Stmt:
		return stmt_refs_dyn_target(s.init, base_var, field_name) || expr_refs_dyn_target(s.cond, base_var, field_name) ||
			stmt_refs_dyn_target(s.body, base_var, field_name)
	case ^ast.Case_Clause:
		for e in s.list { if expr_refs_dyn_target(e, base_var, field_name) { return true } }
		return stmts_ref_dyn_target(s.body, base_var, field_name)
	case ^ast.For_Stmt:
		return stmt_refs_dyn_target(s.init, base_var, field_name) || expr_refs_dyn_target(s.cond, base_var, field_name) ||
			stmt_refs_dyn_target(s.post, base_var, field_name) || stmt_refs_dyn_target(s.body, base_var, field_name)
	case ^ast.Range_Stmt:
		return stmt_refs_dyn_target(s.init, base_var, field_name) || expr_refs_dyn_target(s.expr, base_var, field_name) ||
			stmt_refs_dyn_target(s.body, base_var, field_name)
	case ^ast.Defer_Stmt:
		return stmt_refs_dyn_target(s.stmt, base_var, field_name)
	}
	return true // fail-closed on any unrecognized statement node
}

@(private)
stmts_ref_dyn_target :: proc(stmts: []^ast.Stmt, base_var, field_name: string) -> bool {
	for s in stmts {
		if stmt_refs_dyn_target(s, base_var, field_name) { return true }
	}
	return false
}

@(private)
resolve_ro_string_global :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key, pos: tokenizer.Pos) -> (^Ro_String_Global_Info, string) {
	key := canonical_key(ctx, key_in)
	rsg, ok := ctx.ro_string_globals[key]
	if !ok {
		return nil, pos_err(pos, "unknown read-only string global '%s'", key_in.name)
	}
	if ctx.visited_ro_string_globals[key] {
		return rsg, ""
	}
	if global_is_mutated_or_addred(ctx, rsg.odin_name) {
		return nil, pos_err(pos, "global '%s' is mutated or address-taken (fail-closed)", rsg.odin_name)
	}
	if rsg.init_expr == nil {
		return nil, pos_err(pos, "invalid read-only string global '%s'", rsg.odin_name)
	}
	if bl, is_bl := rsg.init_expr.derived.(^ast.Basic_Lit); is_bl && bl.tok.kind == .String {
		slean, serr := parse_enum_table_string_lit(rsg.init_expr)
		if serr != "" { return nil, serr }
		rsg.type = Odin_Type{kind = .STRING}
		rsg.lean_val = slean
	} else if comp, is_comp := rsg.init_expr.derived.(^ast.Comp_Lit); is_comp {
		parts := make([]string, len(comp.elems))
		for el, ei in comp.elems {
			if _, is_fv := ast.unparen_expr(el).derived.(^ast.Field_Value); is_fv {
				return nil, pos_err(el.pos, "keyed elements unsupported in read-only []string global '%s'", rsg.odin_name)
			}
			slean, serr := parse_enum_table_string_lit(el)
			if serr != "" { return nil, serr }
			parts[ei] = slean
		}
		str_t := new(Odin_Type)
		str_t^ = Odin_Type{kind = .STRING}
		rsg.type = Odin_Type{kind = .SLICE, elem = str_t}
		if len(parts) == 0 {
			rsg.lean_val = "(#[] : (OdinSlice OdinString))"
		} else {
			rsg.lean_val = fmt.tprintf("(#[%s] : (OdinSlice OdinString))", strings.join(parts, ", "))
		}
	} else {
		return nil, pos_err(pos, "unsupported initializer for read-only string global '%s'", rsg.odin_name)
	}
	ctx.visited_ro_string_globals[key] = true
	append(&ctx.ordered_ro_string_globals, rsg)
	return rsg, ""
}

@(private)
expr_mentions_ident :: proc(expr: ^ast.Expr, name: string) -> bool {
	if expr == nil { return false }
	#partial switch e in expr.derived {
	case ^ast.Ident:
		return e.name == name
	case ^ast.Paren_Expr:
		return expr_mentions_ident(e.expr, name)
	case ^ast.Unary_Expr:
		return expr_mentions_ident(e.expr, name)
	case ^ast.Deref_Expr:
		return expr_mentions_ident(e.expr, name)
	case ^ast.Selector_Expr:
		return expr_mentions_ident(e.expr, name)
	case ^ast.Index_Expr:
		return expr_mentions_ident(e.expr, name) || expr_mentions_ident(e.index, name)
	case ^ast.Binary_Expr:
		return expr_mentions_ident(e.left, name) || expr_mentions_ident(e.right, name)
	case ^ast.Call_Expr:
		if expr_mentions_ident(e.expr, name) { return true }
		for a in e.args {
			if expr_mentions_ident(a, name) { return true }
		}
		return false
	case ^ast.Type_Cast:
		return expr_mentions_ident(e.expr, name)
	case ^ast.Ternary_If_Expr:
		return expr_mentions_ident(e.cond, name) || expr_mentions_ident(e.x, name) || expr_mentions_ident(e.y, name)
	case ^ast.Basic_Lit, ^ast.Implicit_Selector_Expr:
		return false
	}
	return true
}

@(private)
expr_ok_for_byref_range :: proc(expr: ^ast.Expr, base_name, elem_name: string) -> bool {
	if expr == nil { return true }
	#partial switch e in expr.derived {
	case ^ast.Ident:
		return e.name != base_name
	case ^ast.Basic_Lit, ^ast.Implicit_Selector_Expr:
		return true
	case ^ast.Paren_Expr:
		return expr_ok_for_byref_range(e.expr, base_name, elem_name)
	case ^ast.Unary_Expr:
		if e.op.kind == .And && expr_mentions_ident(e.expr, elem_name) {
			return false
		}
		return expr_ok_for_byref_range(e.expr, base_name, elem_name)
	case ^ast.Deref_Expr:
		return expr_ok_for_byref_range(e.expr, base_name, elem_name)
	case ^ast.Binary_Expr:
		return expr_ok_for_byref_range(e.left, base_name, elem_name) &&
			expr_ok_for_byref_range(e.right, base_name, elem_name)
	case ^ast.Selector_Expr:
		return expr_ok_for_byref_range(e.expr, base_name, elem_name)
	case ^ast.Index_Expr:
		return expr_ok_for_byref_range(e.expr, base_name, elem_name) &&
			expr_ok_for_byref_range(e.index, base_name, elem_name)
	case ^ast.Type_Cast:
		return expr_ok_for_byref_range(e.expr, base_name, elem_name)
	case ^ast.Ternary_If_Expr:
		return expr_ok_for_byref_range(e.cond, base_name, elem_name) &&
			expr_ok_for_byref_range(e.x, base_name, elem_name) &&
			expr_ok_for_byref_range(e.y, base_name, elem_name)
	case ^ast.Call_Expr:
		if !expr_ok_for_byref_range(e.expr, base_name, elem_name) { return false }
		for a in e.args {
			if !expr_ok_for_byref_range(a, base_name, elem_name) { return false }
		}
		return true
	}
	return false
}

@(private)
stmt_ok_for_byref_range :: proc(stmt: ^ast.Stmt, base_name, elem_name, idx_name: string) -> bool {
	if stmt == nil { return true }
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		for st in s.stmts {
			if !stmt_ok_for_byref_range(st, base_name, elem_name, idx_name) { return false }
		}
		return true
	case ^ast.Assign_Stmt:
		for lhs in s.lhs {
			if !expr_ok_for_byref_range(lhs, base_name, elem_name) { return false }
		}
		for rhs in s.rhs {
			if !expr_ok_for_byref_range(rhs, base_name, elem_name) { return false }
		}
		return true
	case ^ast.Value_Decl:
		for nm in s.names {
			if id, ok := nm.derived.(^ast.Ident); ok && (id.name == base_name || id.name == elem_name || (idx_name != "" && id.name == idx_name)) {
				return false
			}
		}
		for v in s.values {
			if !expr_ok_for_byref_range(v, base_name, elem_name) { return false }
		}
		return true
	case ^ast.If_Stmt:
		return stmt_ok_for_byref_range(s.init, base_name, elem_name, idx_name) &&
			expr_ok_for_byref_range(s.cond, base_name, elem_name) &&
			stmt_ok_for_byref_range(s.body, base_name, elem_name, idx_name) &&
			stmt_ok_for_byref_range(s.else_stmt, base_name, elem_name, idx_name)
	case ^ast.Expr_Stmt:
		return expr_ok_for_byref_range(s.expr, base_name, elem_name)
	case ^ast.Empty_Stmt:
		return true
	}
	return false
}
