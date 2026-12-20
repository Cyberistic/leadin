package odin_capture

import chash "core:crypto/hash"
import "core:encoding/hex"
import "core:fmt"
import "core:odin/ast"
import "core:odin/parser"
import "core:odin/tokenizer"
import "core:os"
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
		mono_t, is_builtin := builtin_type_by_name(mval)
		if !is_builtin || mval == "rune" {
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
	register_stdlib_types(&ctx)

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

	collect_reachable_read_fields(&ctx, req.procs)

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
						ast_type  = v,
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
						ast_type     = v,
					}
				}
				ctx.enums[key] = info

			case ^ast.Struct_Type:
				info := new(Struct_Info)
				info^ = Struct_Info{
					pkg                = src.pkg_alias,
					odin_name          = ident.name,
					lean_name          = lean_name,
					self_ref_field_idx = -1,
					ast_type           = v,
				}
				ctx.structs[key] = info

			case ^ast.Union_Type:
				info := new(Union_Info)
				info^ = Union_Info{
					pkg       = src.pkg_alias,
					odin_name = ident.name,
					lean_name = lean_name,
					ast_type  = v,
				}
				ctx.unions[key] = info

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

			case ^ast.Proc_Group:
				ctx.proc_groups[key] = v

			case ^ast.Distinct_Type:
				ctx.type_defs[key] = v.type

			case ^ast.Helper_Type:
				ctx.type_defs[key] = v.type

			case ^ast.Proc_Type:
				ctx.type_defs[key] = val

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
type_expr_struct_key :: proc(ctx: ^Capture_Ctx, pkg: string, expr: ^ast.Expr, depth := 0) -> (Sym_Key, bool) {
	if expr == nil || depth > 6 { return {}, false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Pointer_Type:
		return type_expr_struct_key(ctx, pkg, n.elem, depth + 1)
	case ^ast.Array_Type:
		return type_expr_struct_key(ctx, pkg, n.elem, depth + 1)
	case ^ast.Dynamic_Array_Type:
		return type_expr_struct_key(ctx, pkg, n.elem, depth + 1)
	case ^ast.Ident:
		ck := canonical_key(ctx, Sym_Key{pkg = pkg, name = n.name})
		if ck in ctx.structs { return ck, true }
		if td, ok := ctx.type_defs[ck]; ok {
			return type_expr_struct_key(ctx, ck.pkg, td, depth + 1)
		}
	case ^ast.Selector_Expr:
		if pid, pok := ast.unparen_expr(n.expr).derived.(^ast.Ident); pok && n.field != nil {
			tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
			ck := canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name})
			if ck in ctx.structs { return ck, true }
			if td, ok := ctx.type_defs[ck]; ok {
				return type_expr_struct_key(ctx, ck.pkg, td, depth + 1)
			}
		}
	}
	return {}, false
}

@(private)
expr_struct_key :: proc(ctx: ^Capture_Ctx, var_struct: ^map[string]Sym_Key, expr: ^ast.Expr, depth := 0) -> (Sym_Key, bool) {
	if expr == nil || depth > 8 { return {}, false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		sk, ok := var_struct[n.name]
		return sk, ok
	case ^ast.Deref_Expr:
		return expr_struct_key(ctx, var_struct, n.expr, depth + 1)
	case ^ast.Index_Expr:
		return expr_struct_key(ctx, var_struct, n.expr, depth + 1)
	case ^ast.Unary_Expr:
		if n.op.kind == .And {
			return expr_struct_key(ctx, var_struct, n.expr, depth + 1)
		}
	case ^ast.Selector_Expr:
		if n.field == nil { return {}, false }
		base_sk, ok := expr_struct_key(ctx, var_struct, n.expr, depth + 1)
		if !ok { return {}, false }
		sinfo, sok := ctx.structs[base_sk]
		if !sok || sinfo.ast_type == nil || sinfo.ast_type.fields == nil { return {}, false }
		for fld in sinfo.ast_type.fields.list {
			for nm in fld.names {
				if id, iok := nm.derived.(^ast.Ident); iok && id.name == n.field.name {
					return type_expr_struct_key(ctx, sinfo.pkg, fld.type)
				}
			}
		}
	}
	return {}, false
}

@(private)
collect_reachable_read_fields :: proc(ctx: ^Capture_Ctx, req_procs: []string) {
	visited := make(map[Sym_Key]bool)
	queue: [dynamic]Sym_Key
	for pname in req_procs {
		key := Sym_Key{pkg = "", name = pname}
		if dot := strings.index_byte(pname, '.'); dot > 0 && dot < len(pname) - 1 {
			ppkg := pname[:dot]
			if ppkg == ctx.primary_pkg_name || ppkg == "self" { ppkg = "" }
			key = Sym_Key{pkg = ppkg, name = pname[dot + 1:]}
		}
		ck := canonical_key(ctx, key)
		if !visited[ck] {
			visited[ck] = true
			append(&queue, ck)
		}
	}
	Walk_State :: struct {
		ctx:        ^Capture_Ctx,
		pkg:        string,
		visited:    ^map[Sym_Key]bool,
		queue:      ^[dynamic]Sym_Key,
		var_struct: ^map[string]Sym_Key,
	}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		st := (^Walk_State)(visitor.data)
		#partial switch e in n.derived {
		case ^ast.Value_Decl:
			if e.type != nil {
				if sk, ok := type_expr_struct_key(st.ctx, st.pkg, e.type); ok {
					for nm in e.names {
						if id, iok := nm.derived.(^ast.Ident); iok {
							st.var_struct[id.name] = sk
						}
					}
				}
			} else if len(e.names) == len(e.values) {
				for nm, i in e.names {
					if id, iok := nm.derived.(^ast.Ident); iok {
						if sk, ok := expr_struct_key(st.ctx, st.var_struct, e.values[i]); ok {
							st.var_struct[id.name] = sk
						}
					}
				}
			}
		case ^ast.Range_Stmt:
			if len(e.vals) >= 1 {
				if id, iok := e.vals[0].derived.(^ast.Ident); iok {
					if sk, ok := expr_struct_key(st.ctx, st.var_struct, e.expr); ok {
						st.var_struct[id.name] = sk
					}
				}
			}
		case ^ast.Selector_Expr:
			if e.field != nil {
				if sk, ok := expr_struct_key(st.ctx, st.var_struct, e.expr); ok {
					st.ctx.reachable_read_fields[Struct_Field_Key{struct_key = sk, field = e.field.name}] = true
				}
			}
		case ^ast.Call_Expr:
			ce := ast.unparen_expr(e.expr)
			if id, ok := ce.derived.(^ast.Ident); ok {
				ck := canonical_key(st.ctx, Sym_Key{pkg = st.pkg, name = id.name})
				if _, is_p := st.ctx.procs[ck]; is_p && !st.visited[ck] {
					st.visited[ck] = true
					append(st.queue, ck)
				}
			} else if sel, sok := ce.derived.(^ast.Selector_Expr); sok {
				if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && sel.field != nil {
					tpkg := (pid.name == st.ctx.primary_pkg_name) ? "" : pid.name
					ck := canonical_key(st.ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
					if _, is_p := st.ctx.procs[ck]; is_p && !st.visited[ck] {
						st.visited[ck] = true
						append(st.queue, ck)
					}
				}
			}
		}
		return visitor
	}
	for qi := 0; qi < len(queue); qi += 1 {
		pinfo, ok := ctx.procs[queue[qi]]
		if !ok || pinfo.lit == nil || pinfo.lit.body == nil { continue }
		var_struct := make(map[string]Sym_Key)
		if pinfo.lit.type != nil && pinfo.lit.type.params != nil {
			for pf in pinfo.lit.type.params.list {
				if sk, sok := type_expr_struct_key(ctx, pinfo.pkg, pf.type); sok {
					for nm in pf.names {
						if id, iok := nm.derived.(^ast.Ident); iok {
							var_struct[id.name] = sk
						}
					}
				}
			}
		}
		st := Walk_State{ctx = ctx, pkg = pinfo.pkg, visited = &visited, queue = &queue, var_struct = &var_struct}
		v := ast.Visitor{visit = visit, data = &st}
		ast.walk(&v, pinfo.lit.body)
	}
}

@(private)
is_self_ptr_to_struct :: proc(ctx: ^Capture_Ctx, pkg: string, key: Sym_Key, field_ast: ^ast.Expr) -> bool {
	if target, ok := ptr_to_struct_key(ctx, pkg, field_ast); ok {
		return target == key
	}
	return false
}

@(private)
ptr_to_struct_key :: proc(ctx: ^Capture_Ctx, pkg: string, field_ast: ^ast.Expr) -> (Sym_Key, bool) {
	pt, is_ptr := field_ast.derived.(^ast.Pointer_Type)
	if !is_ptr || pt.elem == nil { return {}, false }
	elem := ast.unparen_expr(pt.elem)
	if id, ok := elem.derived.(^ast.Ident); ok {
		ck := canonical_key(ctx, Sym_Key{pkg = pkg, name = id.name})
		if ck in ctx.structs { return ck, true }
	}
	if sel, sok := elem.derived.(^ast.Selector_Expr); sok {
		if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && sel.field != nil {
			tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
			ck := canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
			if ck in ctx.structs { return ck, true }
		}
	}
	return {}, false
}

@(private)
is_opaque_field_type :: proc(ctx: ^Capture_Ctx, pkg: string, field_ast: ^ast.Expr, depth := 0) -> bool {
	if field_ast == nil || depth > 8 { return false }
	e := ast.unparen_expr(field_ast)
	#partial switch n in e.derived {
	case ^ast.Pointer_Type, ^ast.Multi_Pointer_Type, ^ast.Proc_Type:
		return true
	case ^ast.Helper_Type:
		return is_opaque_field_type(ctx, pkg, n.type, depth + 1)
	case ^ast.Distinct_Type:
		return is_opaque_field_type(ctx, pkg, n.type, depth + 1)
	case ^ast.Array_Type:
		if n.len == nil && n.elem != nil {
			if _, elem_is_ptr := ast.unparen_expr(n.elem).derived.(^ast.Pointer_Type); elem_is_ptr {
				return true
			}
		}
	case ^ast.Ident:
		if n.name == "rawptr" { return true }
		ck := canonical_key(ctx, Sym_Key{pkg = pkg, name = n.name})
		if td, ok := ctx.type_defs[ck]; ok {
			return is_opaque_field_type(ctx, ck.pkg, td, depth + 1)
		}
	case ^ast.Selector_Expr:
		if pid, pok := ast.unparen_expr(n.expr).derived.(^ast.Ident); pok && n.field != nil {
			tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
			ck := canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name})
			if td, ok := ctx.type_defs[ck]; ok {
				return is_opaque_field_type(ctx, ck.pkg, td, depth + 1)
			}
		}
	}
	return false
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
			is_self_ptr_field := !ctx.sep_heap && is_self_ptr_to_struct(ctx, info.pkg, key, field_ast)
			is_opaque_ptr := !ctx.sep_heap && !is_self_ptr_field && is_opaque_field_type(ctx, info.pkg, field_ast)
			if is_self_ptr_field {
				for nm in fld.names {
					id, id_ok := nm.derived.(^ast.Ident)
					if !id_ok {
						return nil, pos_err(nm.pos, "unsupported struct field name")
					}
					if ctx.reachable_read_fields[Struct_Field_Key{struct_key = key, field = id.name}] {
						if info.is_recursive {
							return nil, pos_err(nm.pos, "self-recursive struct '%s' with >1 read self-pointer fields is unsupported (fail-closed)", key.name)
						}
						info.is_recursive = true
						info.self_ref_field_idx = len(fields)
						ep := new(Odin_Type)
						ep^ = Odin_Type{kind = .STRUCT, name = info.lean_name, pkg = info.pkg, is_recursive = true}
						append(&fields, Struct_Field{name = id.name, type = Odin_Type{kind = .PTR, elem = ep}})
					} else {
						info.has_opaque = true
						append(&fields, Struct_Field{name = id.name, type = Odin_Type{kind = .OPAQUE}})
					}
				}
				continue
			}
			if !ctx.sep_heap {
				if target_key, is_struct_ptr := ptr_to_struct_key(ctx, info.pkg, field_ast); is_struct_ptr {
					for nm in fld.names {
						id, id_ok := nm.derived.(^ast.Ident)
						if !id_ok {
							return nil, pos_err(nm.pos, "unsupported struct field name")
						}
						if ctx.reachable_read_fields[Struct_Field_Key{struct_key = key, field = id.name}] {
							target_sinfo, terr := resolve_struct(ctx, target_key, nm.pos)
							if terr != "" { return nil, terr }
							if target_sinfo.is_recursive {
								return nil, pos_err(nm.pos, "read-only pointer field '%s.%s' to self-recursive struct '%s' is unsupported (fail-closed)", key.name, id.name, target_sinfo.odin_name)
							}
							info.has_ro_ptr = true
							if target_sinfo.has_f64 { info.has_f64 = true }
							ep := new(Odin_Type)
							ep^ = Odin_Type{kind = .STRUCT, name = target_sinfo.lean_name, pkg = target_sinfo.pkg}
							append(&fields, Struct_Field{name = id.name, type = Odin_Type{kind = .PTR, elem = ep}})
						} else {
							info.has_opaque = true
							append(&fields, Struct_Field{name = id.name, type = Odin_Type{kind = .OPAQUE}})
						}
					}
					continue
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
				if ctx.sep_heap && ft.kind == .SLICE && !ft.is_dyn && ft.elem != nil &&
					ft.elem.kind == .SLICE && !ft.elem.is_dyn && ft.elem.elem != nil && ft.elem.elem.kind == .I64 {
					inner := new(Odin_Type)
					inner^ = Odin_Type{kind = .HEAP_I64_SLICE, nullable = true}
					ft.elem = inner
				}
				if type_contains_opaque(ctx, ft) {
					info.has_opaque = true
				}
				if type_contains_ro_ptr(ctx, ft) {
					info.has_ro_ptr = true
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
	if info.is_recursive && info.has_ro_ptr {
		return nil, pos_err(st.pos, "self-recursive struct '%s' with non-self read-only pointer fields is unsupported (fail-closed)", key.name)
	}
	info.fields = fields[:]
	info.resolved = true
	delete_key(&ctx.visiting_structs, key)
	ctx.visited_structs[key] = true
	append(&ctx.ordered_structs, info)
	return info, ""
}

@(private)
union_variant_ctor_name :: proc(t: Odin_Type) -> string {
	raw := lean_type_name(t)
	sb := strings.builder_make()
	strings.write_string(&sb, "of_")
	for i in 0 ..< len(raw) {
		c := raw[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' {
			strings.write_byte(&sb, c)
		} else if c == ' ' {
			strings.write_byte(&sb, '_')
		}
	}
	return strings.to_string(sb)
}

@(private)
find_union_info :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> (^Union_Info, bool) {
	if t.kind != .UNION { return nil, false }
	if u, ok := ctx.unions[Sym_Key{pkg = t.pkg, name = t.name}]; ok { return u, true }
	for u in ctx.ordered_unions {
		if u.lean_name == t.name { return u, true }
	}
	return nil, false
}

@(private)
resolve_union :: proc(ctx: ^Capture_Ctx, key_in: Sym_Key, pos: tokenizer.Pos) -> (^Union_Info, string) {
	key := canonical_key(ctx, key_in)
	info, ok := ctx.unions[key]
	if !ok {
		return nil, pos_err(pos, "unsupported or unknown union '%s'", key.name)
	}
	if ctx.visited_unions[key] {
		return info, ""
	}
	if ctx.visiting_unions[key] {
		return nil, pos_err(pos, "recursive union '%s' is unsupported", key.name)
	}
	ut := info.ast_type
	if ut.kind != .Normal {
		return nil, pos_err(ut.pos, "union '%s' with #%v tag is unsupported (fail-closed)", key.name, ut.kind)
	}
	if ut.poly_params != nil || ut.align != nil || len(ut.where_clauses) > 0 {
		return nil, pos_err(ut.pos, "polymorphic/aligned/where union '%s' is unsupported", key.name)
	}
	if len(ut.variants) == 0 {
		return nil, pos_err(ut.pos, "empty union '%s' is unsupported", key.name)
	}
	if ctx.sep_heap || ctx.certify_ir {
		return nil, pos_err(ut.pos, "union '%s' is only supported in scalar pure-value mode", key.name)
	}
	ctx.visiting_unions[key] = true

	variants := make([]Union_Variant, len(ut.variants))
	seen_ctors := make(map[string]bool)
	for vexpr, vi in ut.variants {
		vt, verr := resolve_type_expr(ctx, info.pkg, vexpr)
		if verr != "" {
			delete_key(&ctx.visiting_unions, key)
			return nil, verr
		}
		if type_contains_opaque(ctx, vt) || vt.kind == .UNION || vt.kind == .PTR || vt.kind == .RAWPTR {
			delete_key(&ctx.visiting_unions, key)
			return nil, pos_err(vexpr.pos, "unsupported variant type in union '%s'", key.name)
		}
		for prev in variants[:vi] {
			if types_equal(prev.type, vt) {
				delete_key(&ctx.visiting_unions, key)
				return nil, pos_err(vexpr.pos, "duplicate variant type in union '%s'", key.name)
			}
		}
		cname := union_variant_ctor_name(vt)
		if seen_ctors[cname] {
			delete_key(&ctx.visiting_unions, key)
			return nil, pos_err(vexpr.pos, "ambiguous variant constructor '%s' in union '%s'", cname, key.name)
		}
		seen_ctors[cname] = true
		if type_contains_f64(ctx, vt) {
			info.has_f64 = true
		}
		variants[vi] = Union_Variant{ctor_name = cname, type = vt}
	}
	info.variants = variants
	info.resolved = true
	delete_key(&ctx.visiting_unions, key)
	ctx.visited_unions[key] = true
	append(&ctx.ordered_unions, info)
	return info, ""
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
		return Odin_Type{kind = .STRUCT, name = sinfo.lean_name, pkg = sinfo.pkg, is_recursive = sinfo.is_recursive}, ""
	}
	if _, is_u := ctx.unions[key]; is_u {
		uinfo, err := resolve_union(ctx, key, pos)
		if err != "" { return Odin_Type{}, err }
		return Odin_Type{kind = .UNION, name = uinfo.lean_name, pkg = uinfo.pkg}, ""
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
resolve_type_expr :: proc(ctx: ^Capture_Ctx, pkg: string, expr: ^ast.Expr) -> (Odin_Type, string) {
	if expr == nil {
		return Odin_Type{}, "missing type expression"
	}
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		if bt, bok := builtin_type_by_name(n.name); bok {
			return bt, ""
		}
		if n.name == "rawptr" && ctx.sep_heap {
			return Odin_Type{kind = .RAWPTR}, ""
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
		if pident.name == "datetime" && n.field.name == "Ordinal" {
			return Odin_Type{kind = .I64}, ""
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
	has_rec_ptr := false
	has_ro_ptr_param := false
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
				if ctx.sep_heap && pt.elem != nil && is_heap_arr_type(pt.elem^) {
					elem_copy := new(Odin_Type)
					elem_copy^ = pt.elem.elem^
					pt = Odin_Type{kind = .HEAP_ARR_PTR, elem = elem_copy, arr_len = pt.elem.arr_len}
				} else if ctx.sep_heap && pt.elem != nil {
					if sinfo, is_hs := is_heap_struct_type(ctx, pt.elem^); is_hs {
						pt = Odin_Type{kind = .HEAP_STRUCT_PTR, name = sinfo.lean_name, pkg = sinfo.pkg, nullable = is_default_nil}
					} else if _, rok := heap_read_fn(pt.elem.kind); rok {
						pt = Odin_Type{kind = .HEAP_SCALAR_PTR, elem = pt.elem}
					} else {
						mut_ptr_count += 1
						mut_ptr_name = id.name
						mut_ptr_idx = len(params)
						mut_ptr_type = pt
					}
				} else if pt.elem != nil && pt.elem.kind == .STRUCT && pt.elem.is_recursive {
					// Pointers to recursive structs are strictly read-only (mutation fails closed).
					has_rec_ptr = true
				} else if pt.elem != nil && type_contains_ro_ptr(ctx, pt.elem^) {
					// Pointers to structs containing read-only pointer fields are strictly read-only.
					has_ro_ptr_param = true
				} else {
					mut_ptr_count += 1
					mut_ptr_name = id.name
					mut_ptr_idx = len(params)
					mut_ptr_type = pt
				}
			} else if ctx.sep_heap && pt.kind == .SLICE && pt.elem != nil && pt.elem.kind == .U8 && stmt_uses_raw_data_cast_on(lit.body, id.name) {
				pt = Odin_Type{kind = .HEAP_BYTE_SLICE}
			} else if ctx.sep_heap && pt.kind == .SLICE && !pt.is_dyn && pt.elem != nil && pt.elem.kind == .I64 && !is_shadowed_builtin_ident(ctx, info, info.pkg, nil, "raw_data") && stmt_uses_raw_data_on(lit.body, id.name) {
				pt = Odin_Type{kind = .HEAP_I64_SLICE, nullable = true}
			} else if pt.kind == .SLICE && stmt_checks_slice_nil(lit.body, id.name) {
				pt.nullable = true
			}
			if !ctx.sep_heap && type_contains_ro_ptr(ctx, pt) {
				has_ro_ptr_param = true
			}
			if is_default_nil && pt.kind != .HEAP_STRUCT_PTR {
				return pos_err(fld.pos, "default nil value is only supported on sep-heap struct pointers")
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
	if !ctx.sep_heap && mut_ptr_count >= 2 && len(mutated_slices) == 0 && !has_rec_ptr && !has_ro_ptr_param {
		all_ro := true
		for prm in params {
			if prm.type.kind == .PTR && !stmt_ptr_param_strictly_readonly(lit.body, prm.name) {
				all_ro = false
				break
			}
		}
		if all_ro {
			mut_ptr_count = 0
			mut_ptr_name = ""
			mut_ptr_idx = -1
			mut_ptr_type = Odin_Type{}
		}
	}
	mut_count := mut_ptr_count + len(mutated_slices)
	if mut_count > 1 {
		return pos_err(lit.pos, "multiple mutable pointer/slice parameters are unsupported (aliasing fail-closed)")
	}
	if has_rec_ptr && mut_count > 0 {
		return pos_err(lit.pos, "recursive struct pointer parameter with mutable pointer/slice parameter is unsupported (aliasing fail-closed)")
	}
	if has_ro_ptr_param && mut_count > 0 {
		return pos_err(lit.pos, "read-only pointer struct parameter with mutable pointer/slice parameter is unsupported (aliasing fail-closed)")
	}
	if has_ro_ptr_param {
		for prm in params {
			if (type_contains_ro_ptr(ctx, prm.type) || prm.type.kind == .STRUCT || prm.type.kind == .SLICE || prm.type.kind == .ARRAY || prm.type.kind == .PTR) &&
			   stmt_mutates_ident_or_alias(ctx, lit.body, prm.name) {
				return pos_err(lit.pos, "mutation of read-only pointer struct is unsupported (fail-closed)")
			}
		}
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
				info.ret_type = make_pair_type(mut_param_type, Odin_Type{kind = .SEP_HEAP})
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
			if rt.kind == .STRING_BUILDER || (rt.is_dyn && (ctx.sep_heap || rt.nullable || rt.elem == nil)) || (rt.kind == .PTR && rt.elem != nil && (rt.elem.is_dyn || rt.elem.kind == .STRING_BUILDER)) {
				return pos_err(rfld.pos, "dynamic array or strings.Builder return type is unsupported (fail-closed)")
			}
			if !ctx.sep_heap && type_contains_ro_ptr(ctx, rt) {
				return pos_err(rfld.pos, "returning read-only pointer struct type is unsupported (fail-closed)")
			}
			if ctx.sep_heap && rt.kind == .PTR && rt.elem != nil && rt.elem.kind == .ARRAY && rt.elem.elem != nil && (rt.elem.elem.kind == .U64 || rt.elem.elem.kind == .U8) {
				elem_copy := new(Odin_Type)
				elem_copy^ = rt.elem.elem^
				rt = Odin_Type{kind = .HEAP_ARR_PTR, elem = elem_copy, arr_len = rt.elem.arr_len}
			} else if ctx.sep_heap && rt.kind == .SLICE && !rt.is_dyn && rt.elem != nil && rt.elem.kind == .I64 {
				rt = Odin_Type{kind = .HEAP_I64_SLICE, nullable = true}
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
		if len(ret_elems) > 1 {
			for rt in ret_elems {
				if rt.is_dyn {
					return pos_err(lit.pos, "multi-return containing dynamic array [dynamic]T is unsupported (aliasing fail-closed)")
				}
			}
		}
		orig_ret_type := len(ret_elems) == 1 ? ret_elems[0] : Odin_Type{kind = .TUPLE, elems = ret_elems[:]}
		info.orig_ret_type = orig_ret_type
		if mut_count == 1 {
			locals[mut_param_name] = Local_Info{type = mut_param_type, is_mut = true}
			info.ret_type = make_pair_type(orig_ret_type, mut_param_type)
		} else {
			info.ret_type = orig_ret_type
		}
		if info.mutates_heap {
			info.ret_type = make_pair_type(info.ret_type, Odin_Type{kind = .SEP_HEAP})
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
			emit_alloc_const_u64_arr :: proc(ctx: ^Capture_Ctx, info: ^Proc_Info, vals: []u64, sb: ^strings.Builder) -> int {
				slot := info.stack_slots
				info.stack_slots += 1
				val_parts := make([]string, len(vals))
				for v, vi in vals {
					val_parts[vi] = fmt.tprintf("(%d : U64)", v)
				}
				emit_heap_step(ctx, sb, 2, "roalloc", fmt.tprintf("allocConstU64Arr h (stackBase + %d) #[%s]", slot, strings.join(val_parts, ", ")))
				return slot
			}
			for rkey in ro_refs {
				if _, already := info.ro_ptrs[rkey]; already { continue }
				if _, already_s := info.ro_struct_ptrs[rkey]; already_s { continue }
				if ro_is_struct(ctx, rkey) {
					rs, rserr := resolve_ro_struct(ctx, rkey, lit.pos)
					if rserr != "" { return rserr }
					fparts := make([]string, len(rs.fields))
					for rf, fi in rs.fields {
						slot := emit_alloc_const_u64_arr(ctx, info, rf.vals, &sb)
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
				slot := emit_alloc_const_u64_arr(ctx, info, ro.vals, &sb)
				ptmp := next_tmp(ctx, "roptr")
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
record_no_bounds_check_site :: proc(ctx: ^Capture_Ctx, file_path: string, line: int) {
	site := fmt.tprintf("%s:%d", file_path, line)
	for s in ctx.no_bounds_check_sites {
		if s == site { return }
	}
	append(&ctx.no_bounds_check_sites, site)
}

@(private)
is_slice_u8_or_string :: proc(t: Odin_Type) -> bool {
	if t.kind == .STRING { return true }
	return t.kind == .SLICE && t.elem != nil && t.elem^.kind == .U8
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
			row, rerr := parse_enum_table_row(inner_comp, inner_enum, et.odin_name)
			if rerr != "" { return nil, rerr }
			vals_2d[oi] = row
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
		vals_1d, rerr := parse_enum_table_row(comp, outer_enum, et.odin_name)
		if rerr != "" { return nil, rerr }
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

@(private)
is_proc_param :: proc(pinfo: ^Proc_Info, name: string) -> bool {
	for prm in pinfo.params {
		if prm.name == name { return true }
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
