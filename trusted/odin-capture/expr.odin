package odin_capture

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strconv"
import "core:strings"

@(private)
is_make_slice_call :: proc(expr: ^ast.Expr) -> bool {
	if expr == nil { return false }
	call, ok := ast.unparen_expr(expr).derived.(^ast.Call_Expr)
	if !ok || (len(call.args) != 2 && len(call.args) != 3) { return false }
	id, id_ok := ast.unparen_expr(call.expr).derived.(^ast.Ident)
	if !id_ok || id.name != "make" { return false }
	at, is_arr := ast.unparen_expr(call.args[0]).derived.(^ast.Array_Type)
	return is_arr && at.len == nil && at.tag == nil
}

@(private)
make_slice_elem_ok :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> bool {
	if t.kind == .OPAQUE || type_contains_opaque(ctx, t) || type_contains_ro_ptr(ctx, t) || t.is_dyn || t.nullable { return false }
	#partial switch t.kind {
	case .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .F32, .F64, .STRING:
		return true
	case .ENUM:
		if einfo, ok := find_enum_by_lean(ctx, t.name); ok {
			return !einfo.is_backed
		}
		return false
	case .STRUCT, .UNION:
		return true
	case .ARRAY:
		return t.elem != nil && t.arr_len >= 0 && make_slice_elem_ok(ctx, t.elem^)
	case .SLICE:
		return t.elem != nil && make_slice_elem_ok(ctx, t.elem^)
	}
	return false
}

@(private)
is_dyn_backing_type :: proc(t: Odin_Type) -> bool {
	if t.kind == .SLICE && (t.is_dyn || t.readonly_dyn) { return true }
	if t.kind == .PTR && t.elem != nil && t.elem.kind == .SLICE && (t.elem.is_dyn || t.elem.readonly_dyn) { return true }
	return false
}

@(private)
expr_contains_dyn_slice_view :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Slice_Expr:
		if bt, bok := infer_expr_type(ctx, pinfo, locals, n.expr); bok && is_dyn_backing_type(bt) {
			return true
		}
		return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.expr)
	case ^ast.Deref_Expr:
		if bt, bok := infer_expr_type(ctx, pinfo, locals, n.expr); bok && is_dyn_backing_type(bt) {
			return true
		}
		return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.expr)
	case ^ast.Index_Expr:
		return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.expr)
	case ^ast.Selector_Expr:
		return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.expr)
	case ^ast.Ternary_If_Expr:
		return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.x) ||
			expr_contains_dyn_slice_view(ctx, pinfo, locals, n.y)
	case ^ast.Field_Value:
		return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.value)
	case ^ast.Comp_Lit:
		for el in n.elems {
			val := el
			if fv, is_fv := el.derived.(^ast.Field_Value); is_fv { val = fv.value }
			if expr_contains_dyn_slice_view(ctx, pinfo, locals, val) { return true }
			if vt, vok := infer_expr_type(ctx, pinfo, locals, val); vok && is_dyn_backing_type(vt) && !is_make_dyn_call(val) {
				return true
			}
		}
	case ^ast.Type_Cast:
		return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.expr)
	case ^ast.Call_Expr:
		if ce, ok := ast.unparen_expr(n.expr).derived.(^ast.Array_Type); ok && ce.len == nil && len(n.args) == 1 {
			return expr_contains_dyn_slice_view(ctx, pinfo, locals, n.args[0])
		}
		if cid, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok {
			if cid.name == "len" || cid.name == "make" || cid.name == "size_of" {
				return false
			}
		}
		rt, rok := infer_expr_type(ctx, pinfo, locals, e)
		check_args := !rok
		if rok {
			#partial switch rt.kind {
			case .SLICE, .STRUCT, .ARRAY, .TUPLE, .UNION, .PTR:
				check_args = true
			}
		}
		if check_args {
			for a in n.args {
				if expr_contains_dyn_slice_view(ctx, pinfo, locals, a) { return true }
			}
		}
	}
	return false
}

@(private)
is_make_dyn_call :: proc(expr: ^ast.Expr) -> bool {
	if expr == nil { return false }
	call, ok := ast.unparen_expr(expr).derived.(^ast.Call_Expr)
	if !ok || len(call.args) < 1 || len(call.args) > 4 { return false }
	id, id_ok := ast.unparen_expr(call.expr).derived.(^ast.Ident)
	if !id_ok || id.name != "make" { return false }
	dat, is_dyn := ast.unparen_expr(call.args[0]).derived.(^ast.Dynamic_Array_Type)
	return is_dyn && dat.tag == nil
}

@(private)
resolve_make_dyn_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	call: ^ast.Call_Expr,
) -> (elem_t: Odin_Type, len_expr: ^ast.Expr, cap_expr: ^ast.Expr, is_dyn: bool, err: string) {
	if len(call.args) < 1 { return Odin_Type{}, nil, nil, false, "" }
	dat, ok_dyn := ast.unparen_expr(call.args[0]).derived.(^ast.Dynamic_Array_Type)
	if !ok_dyn { return Odin_Type{}, nil, nil, false, "" }
	if ctx.sep_heap {
		return Odin_Type{}, nil, nil, true, pos_err(call.pos, "make() is unsupported in sep-heap mode (fail-closed)")
	}
	if dat.tag != nil {
		return Odin_Type{}, nil, nil, true, pos_err(call.args[0].pos, "make([dynamic]T) does not support tagged dynamic arrays (fail-closed)")
	}
	if len(call.args) > 4 {
		return Odin_Type{}, nil, nil, true, pos_err(call.pos, "make([dynamic]T, ...) supports at most 4 arguments (fail-closed)")
	}
	et, eerr := resolve_type_expr(ctx, pinfo.pkg, dat.elem)
	if eerr != "" { return Odin_Type{}, nil, nil, true, eerr }
	if !make_slice_elem_ok(ctx, et) {
		return Odin_Type{}, nil, nil, true, pos_err(call.args[0].pos, "unsupported element type in make([dynamic]T, ...) (fail-closed)")
	}
	switch len(call.args) {
	case 1:
		return et, nil, nil, true, ""
	case 2:
		if is_erased_alloc_arg(pinfo, call.args[1]) {
			return et, nil, nil, true, ""
		}
		if _, is_fv := ast.unparen_expr(call.args[1]).derived.(^ast.Field_Value); is_fv {
			return Odin_Type{}, nil, nil, true, pos_err(call.args[1].pos, "named arguments in make([dynamic]T, ...) are unsupported (fail-closed)")
		}
		return et, call.args[1], nil, true, ""
	case 3:
		if _, is_fv := ast.unparen_expr(call.args[1]).derived.(^ast.Field_Value); is_fv {
			return Odin_Type{}, nil, nil, true, pos_err(call.args[1].pos, "named arguments in make([dynamic]T, ...) are unsupported (fail-closed)")
		}
		if is_erased_alloc_arg(pinfo, call.args[2]) {
			return et, call.args[1], nil, true, ""
		}
		if _, is_fv := ast.unparen_expr(call.args[2]).derived.(^ast.Field_Value); is_fv {
			return Odin_Type{}, nil, nil, true, pos_err(call.args[2].pos, "named arguments in make([dynamic]T, ...) are unsupported (fail-closed)")
		}
		return et, call.args[1], call.args[2], true, ""
	case 4:
		if _, is_fv := ast.unparen_expr(call.args[1]).derived.(^ast.Field_Value); is_fv {
			return Odin_Type{}, nil, nil, true, pos_err(call.args[1].pos, "named arguments in make([dynamic]T, ...) are unsupported (fail-closed)")
		}
		if _, is_fv := ast.unparen_expr(call.args[2]).derived.(^ast.Field_Value); is_fv {
			return Odin_Type{}, nil, nil, true, pos_err(call.args[2].pos, "named arguments in make([dynamic]T, ...) are unsupported (fail-closed)")
		}
		if !is_erased_alloc_arg(pinfo, call.args[3]) {
			return Odin_Type{}, nil, nil, true, pos_err(call.args[3].pos, "make() allocator argument must be context.allocator, context.temp_allocator, or an erased allocator parameter (fail-closed)")
		}
		return et, call.args[1], call.args[2], true, ""
	}
	return Odin_Type{}, nil, nil, true, pos_err(call.pos, "make([dynamic]T, ...) supports at most 4 arguments (fail-closed)")
}

@(private)
is_lossless_make_int_kind :: proc(k: Type_Kind) -> bool {
	#partial switch k {
	case .I8, .I16, .I32, .I64, .U8, .U16, .U32:
		return true
	}
	return false
}

@(private)
resolve_make_slice_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	call: ^ast.Call_Expr,
) -> (Odin_Type, string) {
	if ctx.sep_heap {
		return Odin_Type{}, pos_err(call.pos, "make() is unsupported in sep-heap mode (fail-closed)")
	}
	if len(call.args) != 2 && len(call.args) != 3 {
		return Odin_Type{}, pos_err(call.pos, "make() only supports 2- or 3-argument slice form make([]T, n [, alloc]) (fail-closed)")
	}
	if len(call.args) == 3 && !is_erased_alloc_arg(pinfo, call.args[2]) {
		return Odin_Type{}, pos_err(call.args[2].pos, "make() allocator argument must be context.allocator, context.temp_allocator, or an erased allocator parameter (fail-closed)")
	}
	at, is_arr := ast.unparen_expr(call.args[0]).derived.(^ast.Array_Type)
	if !is_arr || at.len != nil || at.tag != nil {
		return Odin_Type{}, pos_err(call.args[0].pos, "make() only supports plain slice []T or [dynamic]T types (fail-closed)")
	}
	elem_t, eerr := resolve_type_expr(ctx, pinfo.pkg, at.elem)
	if eerr != "" { return Odin_Type{}, eerr }
	if !make_slice_elem_ok(ctx, elem_t) {
		return Odin_Type{}, pos_err(call.args[0].pos, "unsupported element type in make([]T, n) (fail-closed)")
	}
	return elem_t, ""
}

@(private)
extract_pure_fixed_arr_full_slice :: proc(
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
	elem_t: Odin_Type,
) -> (string, int, bool) {
	sl, is_sl := ast.unparen_expr(expr).derived.(^ast.Slice_Expr)
	if !is_sl || sl.interval.kind != .Colon || sl.low != nil || sl.high != nil {
		return "", 0, false
	}
	id, is_id := ast.unparen_expr(sl.expr).derived.(^ast.Ident)
	if !is_id || is_proc_param(pinfo, id.name) {
		return "", 0, false
	}
	li, lok := locals[id.name]
	if !lok || !li.is_mut || li.type.kind != .ARRAY || li.type.elem == nil || li.type.arr_len < 0 {
		return "", 0, false
	}
	if !types_equal(li.type.elem^, elem_t) {
		return "", 0, false
	}
	return id.name, li.type.arr_len, true
}

@(private)
resolve_proc_group_key :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	gkey: Sym_Key,
	args: []^ast.Expr,
	pos: tokenizer.Pos,
) -> (Sym_Key, bool, string) {
	pg, ok := ctx.proc_groups[gkey]
	if !ok { return {}, false, "" }
	matched_key := Sym_Key{}
	matches := 0
	for mexpr in pg.args {
		mu := ast.unparen_expr(mexpr)
		mkey := Sym_Key{}
		if mid, mok := mu.derived.(^ast.Ident); mok {
			mkey = canonical_key(ctx, Sym_Key{pkg = gkey.pkg, name = mid.name})
		} else if msel, msok := mu.derived.(^ast.Selector_Expr); msok {
			mpid, mpok := ast.unparen_expr(msel.expr).derived.(^ast.Ident)
			if !mpok {
				return {}, true, pos_err(mexpr.pos, "unsupported proc group member in '%s'", gkey.name)
			}
			mpkg := (mpid.name == ctx.primary_pkg_name) ? "" : mpid.name
			mkey = canonical_key(ctx, Sym_Key{pkg = mpkg, name = msel.field.name})
		} else {
			return {}, true, pos_err(mexpr.pos, "unsupported proc group member in '%s'", gkey.name)
		}
		mp, mfound := ctx.procs[mkey]
		if !mfound || mp.lit == nil || mp.lit.type == nil {
			return {}, true, pos_err(mexpr.pos, "unresolved proc group member '%s' in '%s'", mkey.name, gkey.name)
		}
		param_types: [dynamic]Odin_Type
		param_ok := true
		if mp.lit.type.params != nil {
			for pf in mp.lit.type.params.list {
				if pf.default_value != nil { param_ok = false; break }
				if _, is_ell := ast.unparen_expr(pf.type).derived.(^ast.Ellipsis); is_ell { param_ok = false; break }
				pt, perr := resolve_type_expr(ctx, mp.pkg, pf.type)
				if perr != "" { param_ok = false; break }
				cnt := max(len(pf.names), 1)
				for _ in 0 ..< cnt { append(&param_types, pt) }
			}
		}
		if !param_ok || len(param_types) != len(args) {
			continue
		}
		args_match := true
		for ai in 0 ..< len(args) {
			at, aok := infer_expr_type(ctx, pinfo, locals, args[ai])
			if !aok || !types_equal(at, param_types[ai]) {
				args_match = false
				break
			}
		}
		if args_match {
			matched_key = mkey
			matches += 1
		}
	}
	if matches == 1 {
		return matched_key, true, ""
	}
	if matches == 0 {
		return {}, true, pos_err(pos, "no matching overload in proc group '%s' (fail-closed)", gkey.name)
	}
	return {}, true, pos_err(pos, "ambiguous overload in proc group '%s' (fail-closed)", gkey.name)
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
	if key == canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = pinfo.odin_name}) {
		return nil, call, false, ""
	}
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
	e := ast.unparen_expr(expr)
	if fv, fok := e.derived.(^ast.Field_Value); fok {
		if fid, id_ok := ast.unparen_expr(fv.field).derived.(^ast.Ident); id_ok && fid.name == "allocator" {
			e = ast.unparen_expr(fv.value)
		} else {
			return false
		}
	}
	if is_context_alloc_expr(e) { return true }
	if pinfo != nil {
		if id, iok := e.derived.(^ast.Ident); iok {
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
append_default_call_args :: proc(
	ctx: ^Capture_Ctx,
	callee: ^Proc_Info,
	start_ri: int,
	pos: tokenizer.Pos,
	arg_strs: ^[dynamic]string,
) -> string {
	for ri := start_ri; ri < len(callee.params); ri += 1 {
		if callee.params[ri].default_nil {
			append(arg_strs, fmt.tprintf("(none : %s)", lean_type_name(callee.params[ri].type)))
		} else if callee.params[ri].default_expr != nil {
			ds, _, dok := resolve_default_param_expr(ctx, callee.pkg, callee.params[ri].default_expr)
			if !dok {
				return pos_err(pos, "failed to resolve default argument in call to '%s'", callee.odin_name)
			}
			append(arg_strs, ds)
		} else {
			return pos_err(pos, "missing required argument in call to '%s'", callee.odin_name)
		}
	}
	return ""
}

@(private)
prepare_mut_call_args :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	callee: ^Proc_Info,
	mcall: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> ([]string, string) {
	if verr := verify_mono_call_args(ctx, pinfo, callee, mcall.args, mcall.pos); verr != "" {
		return nil, verr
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
		if herr != "" { return nil, herr }
		if pt.kind == .HEAP_STRUCT_PTR && pt.nullable && ht.kind == .HEAP_STRUCT_PTR && !ht.nullable {
			hs = fmt.tprintf("(some %s)", hs)
		}
		append(&arg_strs, hs)
		ri += 1
	}
	if derr := append_default_call_args(ctx, callee, ri, mcall.pos, &arg_strs); derr != "" {
		return nil, derr
	}
	return arg_strs[:], ""
}

@(private)
translate_slice_bounds :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	low_expr, high_expr: ^ast.Expr,
	default_hi: string,
) -> (string, string, string) {
	lo := "(0 : I64)"
	if low_expr != nil {
		ls, _, lerr := translate_expr(ctx, pinfo, locals, low_expr, Odin_Type{kind = .I64})
		if lerr != "" { return "", "", lerr }
		lo = ls
	}
	hi := default_hi
	if high_expr != nil {
		hs, _, herr := translate_expr(ctx, pinfo, locals, high_expr, Odin_Type{kind = .I64})
		if herr != "" { return "", "", herr }
		hi = hs
	}
	return lo, hi, ""
}

@(private)
eval_i64_index :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	idx_expr: ^ast.Expr,
) -> (string, string) {
	idx_t, iok := infer_expr_type(ctx, pinfo, locals, idx_expr)
	if !iok { idx_t = Odin_Type{kind = .I64} }
	idx_s, actual_t, ierr := translate_expr(ctx, pinfo, locals, idx_expr, idx_t)
	if ierr != "" { return "", ierr }
	if actual_t.kind != .I64 {
		casted, cerr := emit_scalar_cast(actual_t, Odin_Type{kind = .I64}, idx_s, idx_expr.pos)
		if cerr != "" { return "", cerr }
		idx_s = casted
	}
	return idx_s, ""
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
			if is_ro_addr_expr(locals, arg) {
				return "", pos_err(arg.pos, "cannot pass local read-only address-of binding to procedure '%s' (fail-closed)", callee.odin_name)
			}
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
		if is_ro_addr_expr(locals, arg) {
			return "", pos_err(arg.pos, "cannot pass local read-only address-of binding to procedure '%s' (fail-closed)", callee.odin_name)
		}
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
	if derr := append_default_call_args(ctx, callee, ri, pos, &arg_strs); derr != "" {
		return "", derr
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
	mut_arg_fixed_arr_len := -1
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
		} else if !ctx.sep_heap && callee.mut_param_type.kind == .SLICE && callee.mut_param_type.elem != nil {
			if arr_nm, arr_len, aok := extract_pure_fixed_arr_full_slice(pinfo, locals, arg_expr, callee.mut_param_type.elem^); aok {
				for other_arg, oi in call.args {
					if oi != orig_mut_idx && expr_refs_dyn_target(other_arg, arr_nm, "") {
						return "", pos_err(arg_expr.pos, "aliasing fixed-array slice '%s[:]' in mutating call to '%s' is unsupported (fail-closed)", arr_nm, callee.odin_name)
					}
				}
				mut_arg_name = arr_nm
				mut_arg_fixed_arr_len = arr_len
			} else {
				return "", pos_err(arg_expr.pos, "argument to mutating procedure '%s' must be a mutable local variable or full local fixed-array slice arr[:]", callee.odin_name)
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
		if herr := require_mut_heap_local(locals, call.pos, fmt.tprintf("heap-mutating procedure '%s' requires a mutable SepHeap local 'h'", callee.odin_name)); herr != "" {
			return "", herr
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
			emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("writeBytesSlice h (%s) %d (0 : I64) (%d : I64) (%s)", mut_heap_arr_ptr, mut_heap_arr_len, mut_heap_arr_len, mut_val))
		} else {
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := %s\n", local_lean_name(locals, mut_arg_name), mut_val)
		}
	} else if callee.mutates_heap {
		write_indent(sb, indent)
		fmt.sbprintf(sb, "h := %s%s\n", tmp, callee.is_void ? "" : ".2")
	} else {
		val_ref := callee.is_void ? tmp : fmt.tprintf("%s.2", tmp)
		write_indent(sb, indent)
		if mut_arg_is_addr_local {
			fmt.sbprintf(sb, "%s := (← derefMut (%s))\n", local_lean_name(locals, mut_arg_name), val_ref)
		} else if mut_arg_fixed_arr_len >= 0 {
			fmt.sbprintf(sb, "%s := (← arrayToFixed %d (%s))\n", local_lean_name(locals, mut_arg_name), mut_arg_fixed_arr_len, val_ref)
		} else {
			fmt.sbprintf(sb, "%s := %s\n", local_lean_name(locals, mut_arg_name), val_ref)
		}
	}
	return tmp, ""
}

@(private)
hoist_to_tmp_ident :: proc(
	ctx: ^Capture_Ctx,
	locals: ^map[string]Local_Info,
	prefix: string,
	val_s: string,
	val_t: Odin_Type,
	pos: tokenizer.Pos,
	indent: int,
	sb: ^strings.Builder,
	tmp_names: ^[dynamic]string,
) -> ^ast.Ident {
	tname := next_tmp(ctx, prefix)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : %s := %s\n", tname, lean_type_name(val_t), val_s)
	locals[tname] = Local_Info{type = val_t, is_mut = false}
	append(tmp_names, tname)
	id := new(ast.Ident)
	id.name = tname
	id.pos = pos
	id.derived = id
	return id
}

@(private)
hoist_scalar_cast :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	arg: ^ast.Expr,
	to_t: Odin_Type,
	pos: tokenizer.Pos,
	indent: int,
	sb: ^strings.Builder,
) -> (string, Odin_Type, string) {
	inferred, iok := infer_expr_type(ctx, pinfo, locals, arg)
	inner, from_t, ierr := hoist_mut_expr(ctx, pinfo, locals, arg, iok ? inferred : to_t, indent, sb)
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
		if id, id_ok := ce.derived.(^ast.Ident); id_ok && len(n.args) == 1 {
			if bt, bok := builtin_type_by_name(id.name); bok && bt.kind != .STRING && bt.kind != .F32 && id.name != "rune" {
				return hoist_scalar_cast(ctx, pinfo, locals, n.args[0], bt, n.pos, indent, sb)
			}
			ekey := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})
			if einfo, is_enum := ctx.enums[ekey]; is_enum && einfo.is_backed {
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
			arg_strs, aerr := prepare_mut_call_args(ctx, pinfo, locals, callee, mcall, indent, sb)
			if aerr != "" { return "", Odin_Type{}, aerr }
			tmp, uerr := emit_mut_user_call(ctx, pinfo, locals, callee, mcall, indent, sb, "mcall", arg_strs)
			if uerr != "" { return "", Odin_Type{}, uerr }
			ret_proj := (callee.mutates_heap && callee.mut_param_name != "") ? fmt.tprintf("%s.1.1", tmp) : fmt.tprintf("%s.1", tmp)
			return ret_proj, callee.orig_ret_type, ""
		}
		last_mut := -1
		for a, ai in n.args {
			if expr_has_mut_call(ctx, pinfo, a) { last_mut = ai }
		}
		if last_mut >= 0 {
			new_args := make([]^ast.Expr, len(n.args))
			tmp_names: [dynamic]string
			defer for tn in tmp_names { delete_key(locals, tn) }
			for a, ai in n.args {
				if ai <= last_mut {
					inferred, _ := infer_expr_type(ctx, pinfo, locals, a)
					hs, ht, herr := hoist_mut_expr(ctx, pinfo, locals, a, inferred, indent, sb)
					if herr != "" { return "", Odin_Type{}, herr }
					new_args[ai] = hoist_to_tmp_ident(ctx, locals, "marg", hs, ht, a.pos, indent, sb, &tmp_names)
				} else {
					new_args[ai] = a
				}
			}
			syn := n^
			syn.args = new_args
			syn.derived = &syn
			return translate_expr(ctx, pinfo, locals, &syn, expected)
		}
	case ^ast.Selector_Expr:
		if expr_has_mut_call(ctx, pinfo, n.expr) {
			bs, bt, berr := hoist_mut_expr(ctx, pinfo, locals, n.expr, Odin_Type{}, indent, sb)
			if berr != "" { return "", Odin_Type{}, berr }
			tmp_names: [dynamic]string
			defer for tn in tmp_names { delete_key(locals, tn) }
			syn := n^
			syn.expr = hoist_to_tmp_ident(ctx, locals, "msel", bs, bt, n.expr.pos, indent, sb, &tmp_names)
			syn.derived = &syn
			return translate_expr(ctx, pinfo, locals, &syn, expected)
		}
	case ^ast.Binary_Expr:
		if (n.op.kind == .Cmp_And || n.op.kind == .Cmp_Or) && expr_has_mut_call(ctx, pinfo, n.right) {
			return "", Odin_Type{}, pos_err(n.op.pos, "short-circuit '%s' with mutating RHS call is unsupported", n.op.text)
		}
		if expr_has_mut_call(ctx, pinfo, n.left) || expr_has_mut_call(ctx, pinfo, n.right) {
			left_e := n.left
			right_e := n.right
			tmp_names: [dynamic]string
			defer for tn in tmp_names { delete_key(locals, tn) }
			if expr_has_mut_call(ctx, pinfo, n.left) {
				ls, lt, lerr := hoist_mut_expr(ctx, pinfo, locals, n.left, Odin_Type{}, indent, sb)
				if lerr != "" { return "", Odin_Type{}, lerr }
				left_e = hoist_to_tmp_ident(ctx, locals, "mbin", ls, lt, n.left.pos, indent, sb, &tmp_names)
			}
			if expr_has_mut_call(ctx, pinfo, n.right) {
				rs, rt, rerr := hoist_mut_expr(ctx, pinfo, locals, n.right, Odin_Type{}, indent, sb)
				if rerr != "" { return "", Odin_Type{}, rerr }
				right_e = hoist_to_tmp_ident(ctx, locals, "mbin", rs, rt, n.right.pos, indent, sb, &tmp_names)
			}
			syn := n^
			syn.left = left_e
			syn.right = right_e
			syn.derived = &syn
			return translate_expr(ctx, pinfo, locals, &syn, expected)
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
				return hoist_scalar_cast(ctx, pinfo, locals, n.expr, to_t, n.pos, indent, sb)
			}
		}
	}
	return translate_expr(ctx, pinfo, locals, expr, expected)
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
infer_global_sym_type :: proc(ctx: ^Capture_Ctx, key: Sym_Key, pos: tokenizer.Pos) -> (Odin_Type, bool) {
	if ci, cok := ctx.consts[key]; cok {
		return ci.type, true
	}
	if _, is_ro := ctx.ro_arrays[key]; is_ro {
		if ro, rerr := resolve_ro_array(ctx, key, pos); rerr == "" { return ro.type, true }
	}
	if _, is_et := ctx.enum_tables[key]; is_et {
		if et, eterr := resolve_enum_table(ctx, key, pos); eterr == "" { return et.type, true }
	}
	if _, is_rsg := ctx.ro_string_globals[key]; is_rsg {
		if rsg, rerr := resolve_ro_string_global(ctx, key, pos); rerr == "" { return rsg.type, true }
	}
	return Odin_Type{}, false
}

@(private)
translate_global_sym :: proc(
	ctx: ^Capture_Ctx,
	key: Sym_Key,
	expected: Odin_Type,
	label: string,
	pos: tokenizer.Pos,
) -> (string, Odin_Type, bool, string) {
	if ci, cok := ctx.consts[key]; cok {
		if ci.is_string && ci.expr != nil {
			bs, bok := eval_const_string_bytes(ctx, ci.pkg, ci.expr)
			if !bok {
				return "", Odin_Type{}, true, pos_err(pos, "unsupported string constant '%s'", label)
			}
			return bytes_to_lean_odin_string(bs), Odin_Type{kind = .STRING}, true, ""
		}
		t := (expected.kind != .INVALID && is_int_kind(expected.kind)) ? expected : ci.type
		val := ci.has_u64 ? i64(ci.val_u64) : ci.val_i64
		return fmt.tprintf("(%d : %s)", val, lean_type_name(t)), t, true, ""
	}
	if _, is_ro := ctx.ro_arrays[key]; is_ro {
		ro, rerr := resolve_ro_array(ctx, key, pos)
		if rerr != "" { return "", Odin_Type{}, true, rerr }
		return ro.lean_name, ro.type, true, ""
	}
	if _, is_et := ctx.enum_tables[key]; is_et {
		et, eterr := resolve_enum_table(ctx, key, pos)
		if eterr != "" { return "", Odin_Type{}, true, eterr }
		return et.lean_name, et.type, true, ""
	}
	if _, is_rsg := ctx.ro_string_globals[key]; is_rsg {
		rsg, rerr := resolve_ro_string_global(ctx, key, pos)
		if rerr != "" { return "", Odin_Type{}, true, rerr }
		return rsg.lean_name, rsg.type, true, ""
	}
	return "", Odin_Type{}, false, ""
}

@(private)
is_shadowed_builtin_ident :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, pkg: string, locals: ^map[string]Local_Info, name: string) -> bool {
	if locals != nil && (name in locals^) { return true }
	if pinfo != nil && ((name in pinfo.local_procs) || (name in pinfo.local_pure_procs)) { return true }
	key := canonical_key(ctx, Sym_Key{pkg = pkg, name = name})
	return (key in ctx.structs) || (key in ctx.enums) || (key in ctx.unions) ||
		(key in ctx.consts) || (key in ctx.type_defs) || (key in ctx.procs) || (key in ctx.proc_groups) ||
		(key in ctx.ro_arrays) || (key in ctx.ro_structs) || (key in ctx.enum_tables) ||
		(key in ctx.ro_string_globals) || (key in ctx.aliases)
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
		return infer_global_sym_type(ctx, canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = n.name}), n.pos)

	case ^ast.Selector_Expr:
		if base_id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok {
			if _, is_local := locals[base_id.name]; !is_local {
				tpkg := (base_id.name == ctx.primary_pkg_name) ? "" : base_id.name
				if gt, gok := infer_global_sym_type(ctx, canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name}), n.pos); gok {
					return gt, true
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
		if inner, is_inner := ast.unparen_expr(n.expr).derived.(^ast.Index_Expr); is_inner {
			ibt, ibok := infer_expr_type(ctx, pinfo, locals, inner.expr)
			if ibok && ibt.kind == .HEAP_ARR_PTR && ibt.elem != nil && ibt.elem.kind == .ARRAY && ibt.elem.elem != nil && ibt.elem.elem.kind == .I8 {
				return Odin_Type{kind = .I8}, true
			}
		}
		bt, bok := infer_expr_type(ctx, pinfo, locals, n.expr)
		if bok && bt.kind == .HEAP_ARR_PTR && bt.elem != nil {
			if bt.elem.kind == .ARRAY { return Odin_Type{}, false }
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
		if bok && !ctx.sep_heap && bt.kind == .PTR && bt.elem != nil && bt.elem.kind == .SLICE && bt.elem.is_dyn && bt.elem.elem != nil {
			return make_slice_type(bt.elem.elem^), true
		}
		if bok && (bt.kind == .SLICE || bt.kind == .STRING) {
			ret_t := bt
			ret_t.nullable = false
			ret_t.is_dyn = false
			return ret_t, true
		}
		if bok && bt.kind == .HEAP_I64_SLICE && bt.nullable {
			return bt, true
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
			if bt, bok := builtin_type_by_name(id.name); bok {
				return bt, true
			}
			switch id.name {
			case "rawptr":
				if ctx.sep_heap { return Odin_Type{kind = .RAWPTR}, true }
				return Odin_Type{}, false
			case "len": return Odin_Type{kind = .I64}, true
			case "size_of":
				if !is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "size_of") && len(n.args) == 1 {
					return Odin_Type{kind = .I64}, true
				}
				return Odin_Type{}, false
			case "make":
				if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "make") {
					return Odin_Type{}, false
				}
				if elem_t, _, _, is_dyn, merr := resolve_make_dyn_call(ctx, pinfo, n); is_dyn {
					if merr == "" { return make_slice_type(elem_t, true), true }
					return Odin_Type{}, false
				}
				if elem_t, merr := resolve_make_slice_call(ctx, pinfo, n); merr == "" {
					return make_slice_type(elem_t), true
				}
				return Odin_Type{}, false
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
			if gkey, is_pg, gerr := resolve_proc_group_key(ctx, pinfo, locals, key, n.args, n.pos); is_pg {
				if gerr == "" {
					if err := resolve_proc(ctx, gkey); err == "" {
						target := ctx.procs[gkey]
						return target.orig_ret_type.kind != .INVALID ? target.orig_ret_type : target.ret_type, true
					}
				}
				return Odin_Type{}, false
			}
			if key == canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = pinfo.odin_name}) {
				return pinfo.orig_ret_type.kind != .INVALID ? pinfo.orig_ret_type : pinfo.ret_type, true
			}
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
				if st, sok2 := infer_stdlib_call_type(ctx, pinfo, locals, pid.name, sel.field.name, n.args); sok2 {
					return st, true
				}
				tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
				key := canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
				if gkey, is_pg, gerr := resolve_proc_group_key(ctx, pinfo, locals, key, n.args, n.pos); is_pg {
					if gerr == "" {
						if err := resolve_proc(ctx, gkey); err == "" {
							target := ctx.procs[gkey]
							return target.orig_ret_type.kind != .INVALID ? target.orig_ret_type : target.ret_type, true
						}
					}
					return Odin_Type{}, false
				}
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
Scalar_Cast_Rule :: struct {
	from: Type_Kind,
	to:   Type_Kind,
	fn:   string,
}

@(private)
SCALAR_CAST_RULES := [?]Scalar_Cast_Rule{
	{.I64,  .F64,  "i64ToF64"},  {.U64,  .F64,  "u64ToF64"},  {.F64,  .I64,  "f64ToI64"},
	{.I64,  .U64,  "i64ToU64"},  {.U64,  .I64,  "u64ToI64"},
	{.I64,  .U8,   "i64ToU8"},   {.U8,   .I64,  "u8ToI64"},
	{.U8,   .U64,  "u8ToU64"},   {.U64,  .U8,   "u64ToU8"},
	{.I64,  .I32,  "i64ToI32"},  {.U64,  .I32,  "u64ToI32"},  {.I32,  .I64,  "i32ToI64"},
	{.I64,  .U32,  "i64ToU32"},  {.U32,  .I64,  "u32ToI64"},
	{.U32,  .U64,  "u32ToU64"},  {.U64,  .U32,  "u64ToU32"},
	{.I64,  .U16,  "i64ToU16"},  {.U16,  .I64,  "u16ToI64"},
	{.U16,  .U32,  "u16ToU32"},  {.U32,  .U16,  "u32ToU16"},
	{.U16,  .U64,  "u16ToU64"},  {.U64,  .U16,  "u64ToU16"},
	{.U16,  .U8,   "u16ToU8"},   {.U8,   .U16,  "u8ToU16"},
	{.U8,   .U32,  "u8ToU32"},   {.U32,  .U8,   "u32ToU8"},
	{.BOOL, .I64,  "boolToI64"}, {.BOOL, .U8,   "boolToU8"},  {.BOOL, .U64,  "boolToU64"},
	{.I64,  .I16,  "i64ToI16"},  {.I16,  .I64,  "i16ToI64"},  {.I16,  .U16,  "i16ToU16"},
	{.I64,  .I8,   "i64ToI8"},   {.I8,   .I64,  "i8ToI64"},   {.I8,   .U64,  "i8ToU64"},
	{.I8,   .U8,   "i8ToU8"},    {.U8,   .I8,   "u8ToI8"},
	{.I64,  .I128, "i64ToI128"}, {.I128, .I64,  "i128ToI64"},
	{.U64,  .I128, "u64ToI128"}, {.I128, .U64,  "i128ToU64"}, {.U8,   .I128, "u8ToI128"},
	{.I64,  .U128, "i64ToU128"}, {.U128, .I64,  "u128ToI64"},
	{.U64,  .U128, "u64ToU128"}, {.U128, .U64,  "u128ToU64"}, {.U128, .U8,   "u128ToU8"},
	{.I128, .U128, "i128ToU128"},{.U128, .I128, "u128ToI128"},
	{.U32,  .U128, "u32ToU128"}, {.U8,   .U128, "u8ToU128"},
	{.U32,  .I32,  "u32ToI32"},  {.I32,  .U32,  "i32ToU32"},
	{.F32,  .F64,  "f32ToF64"},
}

@(private)
maybe_wrap_union :: proc(ctx: ^Capture_Ctx, expected: Odin_Type, s: string, t: Odin_Type, pos: tokenizer.Pos) -> (string, Odin_Type, string) {
	if expected.kind != .UNION || types_equal(expected, t) {
		return s, t, ""
	}
	uinfo, ok := find_union_info(ctx, expected)
	if !ok {
		return "", Odin_Type{}, pos_err(pos, "unknown union '%s'", expected.name)
	}
	for v in uinfo.variants {
		if types_equal(v.type, t) {
			return fmt.tprintf("(%s.%s (%s))", uinfo.lean_name, v.ctor_name, s), expected, ""
		}
	}
	return "", Odin_Type{}, pos_err(pos, "type %v is not a variant of union '%s'", t.kind, uinfo.odin_name)
}

@(private)
emit_scalar_cast :: proc(from_t, to_t: Odin_Type, inner: string, pos: tokenizer.Pos) -> (string, string) {
	if types_equal(from_t, to_t) {
		return inner, ""
	}
	if from_t.kind == .I32 && to_t.kind == .U8 {
		return fmt.tprintf("(i64ToU8 (i32ToI64 (%s)))", inner), ""
	}
	for r in SCALAR_CAST_RULES {
		if r.from == from_t.kind && r.to == to_t.kind {
			return fmt.tprintf("(%s (%s))", r.fn, inner), ""
		}
	}
	return "", pos_err(pos, "unsupported cast from %v to %v", from_t.kind, to_t.kind)
}

@(private)
int_op_prefix :: proc(k: Type_Kind) -> (string, bool) {
	#partial switch k {
	case .I128: return "i128", true
	case .U128: return "u128", true
	case .I64:  return "i64", true
	case .U64:  return "u64", true
	case .I32:  return "i32", true
	case .U32:  return "u32", true
	case .U16:  return "u16", true
	case .U8:   return "u8", true
	}
	return "", false
}

@(private)
emit_div_op :: proc(t: Odin_Type, is_rem: bool, ls, rs: string, pos: tokenizer.Pos) -> (string, string) {
	if t.kind == .F64 && !is_rem {
		return fmt.tprintf("(%s / %s)", ls, rs), ""
	}
	pfx, ok := int_op_prefix(t.kind)
	if !ok { return "", pos_err(pos, "unsupported div/rem operand type") }
	return fmt.tprintf("(← %s%s (%s) (%s))", pfx, is_rem ? "Rem" : "Div", ls, rs), ""
}

@(private)
emit_shift_op :: proc(t: Odin_Type, is_left: bool, ls, rs: string, pos: tokenizer.Pos) -> (string, string) {
	pfx, ok := int_op_prefix(t.kind)
	if !ok { return "", pos_err(pos, "unsupported shift operand type") }
	return fmt.tprintf("(← %s%s (%s) (%s))", pfx, is_left ? "Shl" : "Shr", ls, rs), ""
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
			if expected.kind == .HEAP_I64_SLICE && expected.nullable {
				return "((none : Option Ptr), (0 : I64))", expected, ""
			}
			if expected.kind == .I64 && expected.name == "entity.Percent_Error" {
				return "(0 : I64)", expected, ""
			}
			if expected.kind == .UNION {
				return fmt.tprintf("(%s.nil)", expected.name), expected, ""
			}
			if expected.kind == .CSTRING {
				return "(none : Option OdinString)", expected, ""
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
		if gs, gt, gfound, gerr := translate_global_sym(ctx, canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = n.name}), expected, n.name, expr.pos); gfound {
			return gs, gt, gerr
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unknown identifier '%s'", n.name)

	case ^ast.Implicit_Selector_Expr:
		if expected.kind == .I64 && expected.name == "datetime.Error" && n.field.name == "None" {
			return "(0 : I64)", expected, ""
		}
		if expected.kind != .ENUM {
			return "", Odin_Type{}, pos_err(expr.pos, "implicit selector '.%s' without enum type context", n.field.name)
		}
		return fmt.tprintf("%s.%s", expected.name, n.field.name), expected, ""

	case ^ast.Selector_Expr:
		if base_id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok {
			if _, is_local := locals[base_id.name]; !is_local {
				tpkg := (base_id.name == ctx.primary_pkg_name) ? "" : base_id.name
				ckey := canonical_key(ctx, Sym_Key{pkg = tpkg, name = n.field.name})
				if gs, gt, gfound, gerr := translate_global_sym(ctx, ckey, expected, fmt.tprintf("%s.%s", base_id.name, n.field.name), expr.pos); gfound {
					return gs, gt, gerr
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
		if expr_contains_dyn_slice_view(ctx, pinfo, locals, expr) {
			return "", Odin_Type{}, pos_err(expr.pos, "storing a sub-slice of a dynamic array in a compound literal is unsupported (aliasing fail-closed)")
		}
		lit_t := expected
		if n.type != nil {
			resolved, rerr := resolve_comp_lit_type(ctx, pinfo.pkg, n)
			if rerr != "" { return "", Odin_Type{}, rerr }
			lit_t = resolved
		}
		if type_contains_ro_ptr(ctx, lit_t) {
			return "", Odin_Type{}, pos_err(expr.pos, "constructing literal with read-only pointer fields is unsupported (fail-closed)")
		}
		for elem in n.elems {
			if is_ro_addr_expr(locals, elem) {
				return "", Odin_Type{}, pos_err(elem.pos, "cannot store local read-only address-of binding in compound literal (fail-closed)")
			}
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
		if lit_t.kind == .STRING {
			if len(n.elems) == 0 {
				return "(#[] : OdinString)", lit_t, ""
			}
			return "", Odin_Type{}, pos_err(expr.pos, "non-empty string compound literal is unsupported")
		}
		if lit_t.kind != .STRUCT {
			return "", Odin_Type{}, pos_err(expr.pos, "compound literals are only supported for structs and fixed arrays")
		}
		sinfo, sok := find_struct_info(ctx, lit_t)
		if !sok {
			return "", Odin_Type{}, pos_err(expr.pos, "missing struct definition for compound literal")
		}
		if sinfo.is_recursive {
			return "", Odin_Type{}, pos_err(expr.pos, "constructing recursive struct '%s' literal is unsupported (fail-closed)", sinfo.odin_name)
		}
		if sinfo.has_ro_ptr {
			return "", Odin_Type{}, pos_err(expr.pos, "constructing struct '%s' with read-only pointer fields is unsupported (fail-closed)", sinfo.odin_name)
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
				if is_ro_addr_expr(locals, fv.value) {
					return "", Odin_Type{}, pos_err(fv.value.pos, "cannot store local read-only address-of binding in struct literal (fail-closed)")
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
				if is_ro_addr_expr(locals, elem) {
					return "", Odin_Type{}, pos_err(elem.pos, "cannot store local read-only address-of binding in struct literal (fail-closed)")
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
		if inner, is_inner := ast.unparen_expr(n.expr).derived.(^ast.Index_Expr); is_inner {
			ibt, ibok := infer_expr_type(ctx, pinfo, locals, inner.expr)
			if ibok && ibt.kind == .HEAP_ARR_PTR && ibt.elem != nil && ibt.elem.kind == .ARRAY && ibt.elem.elem != nil && ibt.elem.elem.kind == .I8 {
				li_h, lok_h := locals["h"]
				if !lok_h || li_h.type.kind != .SEP_HEAP {
					return "", Odin_Type{}, pos_err(expr.pos, "heap indexed load requires a SepHeap local 'h'")
				}
				ibs, _, iberr := translate_expr(ctx, pinfo, locals, inner.expr, Odin_Type{})
				if iberr != "" { return "", Odin_Type{}, iberr }
				ridx_s, rierr := eval_i64_index(ctx, pinfo, locals, inner.index)
				if rierr != "" { return "", Odin_Type{}, rierr }
				cidx_s, cierr := eval_i64_index(ctx, pinfo, locals, n.index)
				if cierr != "" { return "", Odin_Type{}, cierr }
				return fmt.tprintf("(← readArrI8 h ((← indexHeapArr2DI8 (%s) %d %d (%s))) %d (%s))", ibs, ibt.arr_len, ibt.elem.arr_len, ridx_s, ibt.elem.arr_len, cidx_s), Odin_Type{kind = .I8}, ""
			}
		}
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
		if bt.kind == .HEAP_ARR_PTR || bt.kind == .HEAP_BYTE_SLICE || bt.kind == .HEAP_I64_SLICE {
			li_h, lok_h := locals["h"]
			if !lok_h || li_h.type.kind != .SEP_HEAP {
				return "", Odin_Type{}, pos_err(expr.pos, "heap indexed load requires a SepHeap local 'h'")
			}
			if actual_idx_t.kind != .I64 {
				casted, cerr := emit_scalar_cast(actual_idx_t, Odin_Type{kind = .I64}, idxs, n.index.pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				idxs = casted
			}
			if bt.kind == .HEAP_ARR_PTR && bt.elem != nil {
				if bt.elem.kind == .ARRAY {
					return "", Odin_Type{}, pos_err(expr.pos, "2D heap array must be indexed with both [row][col] (fail-closed)")
				}
				read_fn := ""
				#partial switch bt.elem.kind {
				case .U64: read_fn = "readArrU64LE"
				case .I64: read_fn = "readArrI64LE"
				case .U32: read_fn = "readArrU32LE"
				case .U8:  read_fn = "readArrByte"
				case .I8:  read_fn = "readArrI8"
				case:
					return "", Odin_Type{}, pos_err(expr.pos, "unsupported heap array load element type %v", bt.elem.kind)
				}
				return fmt.tprintf("(← %s h (%s) %d (%s))", read_fn, bs, bt.arr_len, idxs), bt.elem^, ""
			}
			if bt.kind == .HEAP_BYTE_SLICE {
				return fmt.tprintf("(← if (%s).2 < (0 : I64) then .ub \"negative heap slice length\" else readArrByte h (%s).1 ((%s).2).toInt.toNat (%s))", bs, bs, bs, idxs), Odin_Type{kind = .U8}, ""
			}
			if bt.nullable {
				return fmt.tprintf("(← readSliceI64LEOpt h (%s).1 (%s).2 (%s))", bs, bs, idxs), Odin_Type{kind = .I64}, ""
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
		if bt.kind == .HEAP_I64_SLICE && bt.nullable {
			lo, hi, bnd_err := translate_slice_bounds(ctx, pinfo, locals, n.low, n.high, fmt.tprintf("(%s).2", bs))
			if bnd_err != "" { return "", Odin_Type{}, bnd_err }
			return fmt.tprintf("(← subSliceI64Opt (%s) (%s) (%s))", bs, lo, hi), bt, ""
		}
		if bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
			lo, hi, bnd_err := translate_slice_bounds(ctx, pinfo, locals, n.low, n.high, fmt.tprintf("(%d : I64)", bt.arr_len))
			if bnd_err != "" { return "", Odin_Type{}, bnd_err }
			return fmt.tprintf("(← readBytesSlice h (%s) %d (%s) (%s))", bs, bt.arr_len, lo, hi), make_slice_type(Odin_Type{kind = .U8}), ""
		}
		if bt.kind == .ARRAY && bt.elem != nil {
			lo, hi, bnd_err := translate_slice_bounds(ctx, pinfo, locals, n.low, n.high, fmt.tprintf("(%d : I64)", bt.arr_len))
			if bnd_err != "" { return "", Odin_Type{}, bnd_err }
			return fmt.tprintf("(← sliceSub ((%s).toArray) (%s) (%s))", bs, lo, hi), make_slice_type(bt.elem^), ""
		}
		if !ctx.sep_heap && bt.kind == .PTR && bt.elem != nil && bt.elem.kind == .SLICE && bt.elem.is_dyn && bt.elem.elem != nil {
			out_t := make_slice_type(bt.elem.elem^)
			dtmp := next_tmp(ctx, "ds")
			lo, hi, bnd_err := translate_slice_bounds(ctx, pinfo, locals, n.low, n.high, fmt.tprintf("(← sliceLen (%s))", dtmp))
			if bnd_err != "" { return "", Odin_Type{}, bnd_err }
			return fmt.tprintf("(← do let %s : %s := (← derefMut (%s)); sliceSub (%s) (%s) (%s))",
				dtmp, lean_type_name(out_t), bs, dtmp, lo, hi), out_t, ""
		}
		if bt.kind != .SLICE && bt.kind != .STRING {
			return "", Odin_Type{}, pos_err(expr.pos, "sub-slicing is only supported on slices and strings")
		}
		if bt.kind == .SLICE && bt.nullable {
			bs = fmt.tprintf("(← derefMut (%s))", bs)
			bt.nullable = false
		}
		bt.is_dyn = false
		lo, hi, bnd_err := translate_slice_bounds(ctx, pinfo, locals, n.low, n.high, fmt.tprintf("(← sliceLen (%s))", bs))
		if bnd_err != "" { return "", Odin_Type{}, bnd_err }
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
			if expected.kind == .CSTRING {
				return fmt.tprintf("(some %s : Option OdinString)", bytes_to_lean_odin_string(bytes)), Odin_Type{kind = .CSTRING}, ""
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
		if is_ro_addr_expr(locals, n.x) || is_ro_addr_expr(locals, n.y) {
			return "", Odin_Type{}, pos_err(expr.pos, "cannot use local read-only address-of binding in ternary expression (fail-closed)")
		}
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
			// transmute(u64)f where f : f64 -> f64ToU64Bits f
			if to_t.kind == .U64 {
				inferred, iok := infer_expr_type(ctx, pinfo, locals, n.expr)
				inner, from_t, ierr := translate_expr(ctx, pinfo, locals, n.expr, iok ? inferred : Odin_Type{kind = .F64})
				if ierr != "" { return "", Odin_Type{}, ierr }
				if from_t.kind == .F64 {
					pinfo.uses_f64 = true
					return fmt.tprintf("(f64ToU64Bits (%s))", inner), to_t, ""
				}
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported transmute from %v to u64", from_t.kind)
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
			if t.kind == .F32 { return "", Odin_Type{}, pos_err(expr.pos, "arithmetic on f32 is unsupported (fail-closed)") }
			return fmt.tprintf("(-(%s))", inner), t, ""
		case .Xor:
			inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, expected)
			if err != "" { return "", Odin_Type{}, err }
			if t.kind == .F32 { return "", Odin_Type{}, pos_err(expr.pos, "bitwise ops on f32 are unsupported (fail-closed)") }
			return fmt.tprintf("(~~~(%s))", inner), t, ""
		case .And:
			if ctx.sep_heap {
				lookup_ro_heap_ptr :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, rkey: Sym_Key) -> (string, Odin_Type, bool) {
					if ptr_name, rok := pinfo.ro_ptrs[rkey]; rok {
						ro := ctx.ro_arrays[rkey]
						ec := new(Odin_Type)
						ec^ = ro.type.elem^
						return ptr_name, Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = ro.type.arr_len}, true
					}
					if sptr_name, srok := pinfo.ro_struct_ptrs[rkey]; srok {
						rs := ctx.ro_structs[rkey]
						return sptr_name, Odin_Type{kind = .HEAP_STRUCT_PTR, name = rs.struct_type.name, pkg = rs.struct_type.pkg}, true
					}
					return "", Odin_Type{}, false
				}
				inner := ast.unparen_expr(n.expr)
				if id, is_id := inner.derived.(^ast.Ident); is_id {
					if li, lok := locals[id.name]; lok && (li.type.kind == .HEAP_ARR_PTR || li.type.kind == .HEAP_STRUCT_PTR) {
						return local_lean_name(locals, id.name), li.type, ""
					}
					if ps, pt, ok := lookup_ro_heap_ptr(ctx, pinfo, canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = id.name})); ok {
						return ps, pt, ""
					}
				} else if sel, is_sel := inner.derived.(^ast.Selector_Expr); is_sel {
					if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
						if _, is_local := locals[pid.name]; !is_local {
							tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
							if ps, pt, ok := lookup_ro_heap_ptr(ctx, pinfo, canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})); ok {
								return ps, pt, ""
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
			if !is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "raw_data") {
				if la, lok := raw_data_slice_arg(n.left); lok {
					if ra, rok := raw_data_slice_arg(n.right); rok {
						if !ctx.sep_heap {
							return "", Odin_Type{}, pos_err(expr.pos, "raw_data pointer comparison requires --profile=sep-heap (fail-closed)")
						}
						if n.op.kind != .Cmp_Eq && n.op.kind != .Not_Eq {
							return "", Odin_Type{}, pos_err(expr.pos, "ordering comparison on raw_data pointers is unsupported (fail-closed)")
						}
						ls, lt, lerr := translate_expr(ctx, pinfo, locals, la, Odin_Type{kind = .HEAP_I64_SLICE, nullable = true})
						if lerr != "" { return "", Odin_Type{}, lerr }
						rs, rt, rerr := translate_expr(ctx, pinfo, locals, ra, Odin_Type{kind = .HEAP_I64_SLICE, nullable = true})
						if rerr != "" { return "", Odin_Type{}, rerr }
						if lt.kind != .HEAP_I64_SLICE || !lt.nullable || rt.kind != .HEAP_I64_SLICE || !rt.nullable {
							return "", Odin_Type{}, pos_err(expr.pos, "raw_data pointer comparison only supports nullable sep-heap []i64 slices (fail-closed)")
						}
						op := n.op.kind == .Cmp_Eq ? "==" : "!="
						return fmt.tprintf("((%s).1 %s (%s).1)", ls, op, rs), Odin_Type{kind = .BOOL}, ""
					}
				}
			}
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
			if lt.kind == .PTR || lt.kind == .CSTRING || (lt.kind == .HEAP_STRUCT_PTR && lt.nullable) || (lt.kind == .SLICE && lt.nullable) {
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
			if lt.kind == .HEAP_I64_SLICE || lt.kind == .HEAP_BYTE_SLICE || lt.kind == .HEAP_ARR_PTR || lt.kind == .HEAP_SCALAR_PTR || lt.kind == .RAWPTR {
				return "", Odin_Type{}, pos_err(expr.pos, "direct comparison on %v is unsupported (fail-closed)", lt.kind)
			}
			if type_contains_opaque(ctx, lt) || type_contains_opaque(ctx, rt) {
				return "", Odin_Type{}, pos_err(expr.pos, "comparison on type containing opaque map/dynamic-array field is unsupported")
			}
			if type_contains_ro_ptr(ctx, lt) || type_contains_ro_ptr(ctx, rt) {
				return "", Odin_Type{}, pos_err(expr.pos, "comparison on type containing read-only pointer field is unsupported (fail-closed)")
			}
			if lt.kind == .F32 || lt.kind == .UNION {
				return "", Odin_Type{}, pos_err(expr.pos, "comparison on %v is unsupported (fail-closed)", lt.kind)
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
			if t.kind == .F32 {
				return "", Odin_Type{}, pos_err(expr.pos, "arithmetic/bitwise ops on f32 are unsupported (fail-closed)")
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
			if from_t.kind == .CSTRING {
				return fmt.tprintf("(odinCStringToString (%s))", inner), Odin_Type{kind = .STRING}, ""
			}
			if from_t.kind != .STRING && !(from_t.kind == .SLICE && from_t.elem != nil && from_t.elem^.kind == .U8) {
				return "", Odin_Type{}, pos_err(n.pos, "string() argument must be a string, cstring, or []u8")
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

		case "size_of":
			if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "size_of") {
				return "", Odin_Type{}, pos_err(n.pos, "shadowed size_of identifier is unsupported (fail-closed)")
			}
			if len(n.args) != 1 {
				return "", Odin_Type{}, pos_err(n.pos, "size_of expects exactly 1 type argument (fail-closed)")
			}
			sz, _, serr := eval_expr_sizeof(ctx, pinfo.pkg, locals, n.args[0], n.pos)
			if serr != "" { return "", Odin_Type{}, serr }
			t := expected.kind != .INVALID && is_int_kind(expected.kind) ? expected : Odin_Type{kind = .I64}
			return fmt.tprintf("(%d : %s)", sz, lean_type_name(t)), t, ""

		case "make":
			if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "make") {
				return "", Odin_Type{}, pos_err(n.pos, "shadowed make identifier is unsupported (fail-closed)")
			}
			if elem_t, len_expr, cap_expr, is_dyn, derr := resolve_make_dyn_call(ctx, pinfo, n); is_dyn {
				if derr != "" { return "", Odin_Type{}, derr }
				if type_contains_f64(ctx, elem_t) { pinfo.uses_f64 = true }
				z := zero_value_lean(elem_t)
				if len_expr == nil {
					return fmt.tprintf("(← odinMakeDynSlice ((0 : I64)) ((0 : I64)) (%s))", z), make_slice_type(elem_t, true), ""
				}
				ns, nt, nerr := translate_expr(ctx, pinfo, locals, len_expr, Odin_Type{kind = .I64})
				if nerr != "" { return "", Odin_Type{}, nerr }
				if !is_lossless_make_int_kind(nt.kind) {
					return "", Odin_Type{}, pos_err(len_expr.pos, "make([dynamic]T, ...) length argument must be a lossless i64-representable integer (fail-closed)")
				}
				if nt.kind != .I64 {
					casted, cerr := emit_scalar_cast(nt, Odin_Type{kind = .I64}, ns, len_expr.pos)
					if cerr != "" { return "", Odin_Type{}, cerr }
					ns = casted
				}
				if cap_expr == nil {
					ltmp := next_tmp(ctx, "mklen")
					return fmt.tprintf("(← do let %s : I64 := (%s); odinMakeDynSlice (%s) (%s) (%s))", ltmp, ns, ltmp, ltmp, z), make_slice_type(elem_t, true), ""
				}
				cs, ct, cerr := translate_expr(ctx, pinfo, locals, cap_expr, Odin_Type{kind = .I64})
				if cerr != "" { return "", Odin_Type{}, cerr }
				if !is_lossless_make_int_kind(ct.kind) {
					return "", Odin_Type{}, pos_err(cap_expr.pos, "make([dynamic]T, ...) capacity argument must be a lossless i64-representable integer (fail-closed)")
				}
				if ct.kind != .I64 {
					casted, cast_err := emit_scalar_cast(ct, Odin_Type{kind = .I64}, cs, cap_expr.pos)
					if cast_err != "" { return "", Odin_Type{}, cast_err }
					cs = casted
				}
				return fmt.tprintf("(← odinMakeDynSlice (%s) (%s) (%s))", ns, cs, z), make_slice_type(elem_t, true), ""
			}
			elem_t, merr := resolve_make_slice_call(ctx, pinfo, n)
			if merr != "" { return "", Odin_Type{}, merr }
			ns, nt, nerr := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .I64})
			if nerr != "" { return "", Odin_Type{}, nerr }
			if nt.kind != .I64 {
				casted, cerr := emit_scalar_cast(nt, Odin_Type{kind = .I64}, ns, n.args[1].pos)
				if cerr != "" { return "", Odin_Type{}, cerr }
				ns = casted
			}
			if type_contains_f64(ctx, elem_t) { pinfo.uses_f64 = true }
			return fmt.tprintf("(← odinMakeSlice (%s) (%s))", ns, zero_value_lean(elem_t)), make_slice_type(elem_t), ""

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
				if t.kind != .I64 && t.kind != .F64 {
					return "", Odin_Type{}, pos_err(n.pos, "2-arg min/max only supported on i64/int and f64")
				}
				a0, _, e0 := translate_expr(ctx, pinfo, locals, n.args[0], t)
				if e0 != "" { return "", Odin_Type{}, e0 }
				a1, _, e1 := translate_expr(ctx, pinfo, locals, n.args[1], t)
				if e1 != "" { return "", Odin_Type{}, e1 }
				fn := ""
				if t.kind == .F64 {
					pinfo.uses_f64 = true
					fn = id.name == "min" ? "odinMinF64" : "odinMaxF64"
				} else {
					fn = id.name == "min" ? "odinMinI64" : "odinMaxI64"
				}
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
		if gkey, is_pg, gerr := resolve_proc_group_key(ctx, pinfo, locals, callee_key, n.args, n.pos); is_pg {
			if gerr != "" { return "", Odin_Type{}, gerr }
			callee_key = gkey
		}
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
			return "", Odin_Type{}, pos_err(n.pos, "unsupported indirect call")
		}
		if ss, st, handled, serr := translate_stdlib_call(ctx, pinfo, locals, pid.name, sel.field.name, n, expected); handled {
			return ss, st, serr
		}

		tpkg := (pid.name == ctx.primary_pkg_name) ? "" : pid.name
		callee_key := canonical_key(ctx, Sym_Key{pkg = tpkg, name = sel.field.name})
		if gkey, is_pg, gerr := resolve_proc_group_key(ctx, pinfo, locals, callee_key, n.args, n.pos); is_pg {
			if gerr != "" { return "", Odin_Type{}, gerr }
			callee_key = gkey
		}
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
sizeof_align_type :: proc(ctx: ^Capture_Ctx, t: Odin_Type, pos: tokenizer.Pos, depth := 0) -> (i64, i64, string) {
	if depth > 16 {
		return 0, 0, pos_err(pos, "size_of recursion depth exceeded (fail-closed)")
	}
	#partial switch t.kind {
	case .BOOL, .I8, .U8:        return 1, 1, ""
	case .I16, .U16:             return 2, 2, ""
	case .I32, .U32, .F32:       return 4, 4, ""
	case .I64, .U64, .F64, .CSTRING, .RAWPTR: return 8, 8, ""
	case .I128, .U128:           return 16, 16, ""
	case .STRING:                return 16, 8, ""
	case .ENUM:
		einfo, ok := find_enum_by_lean(ctx, t.name)
		if !ok { return 0, 0, pos_err(pos, "size_of: unknown enum '%s'", t.name) }
		if einfo.ast_type != nil && einfo.ast_type.base_type != nil {
			bid, bok := ast.unparen_expr(einfo.ast_type.base_type).derived.(^ast.Ident)
			if !bok { return 0, 0, pos_err(pos, "size_of: unsupported enum base type on '%s'", einfo.odin_name) }
			sz, sok := sizeof_scalar_name(bid.name)
			if !sok { return 0, 0, pos_err(pos, "size_of: unsupported enum base type '%s'", bid.name) }
			return i64(sz), i64(sz), ""
		}
		return 8, 8, ""
	case .STRUCT:
		sinfo, ok := find_struct_info(ctx, t)
		if !ok { return 0, 0, pos_err(pos, "size_of: unknown struct '%s'", t.name) }
		if sinfo.has_opaque || sinfo.is_recursive || sinfo.has_ro_ptr || sinfo.is_heap_struct || sinfo.ast_type == nil {
			return 0, 0, pos_err(pos, "size_of on opaque/recursive/heap struct '%s' is unsupported (fail-closed)", sinfo.odin_name)
		}
		st := sinfo.ast_type
		if st.is_packed || st.is_raw_union || st.align != nil || st.min_field_align != nil || st.max_field_align != nil {
			return 0, 0, pos_err(pos, "size_of on packed/raw_union/custom-aligned struct '%s' is unsupported (fail-closed)", sinfo.odin_name)
		}
		off: i64 = 0
		max_align: i64 = 1
		for fld in sinfo.fields {
			fsz, fal, ferr := sizeof_align_type(ctx, fld.type, pos, depth + 1)
			if ferr != "" { return 0, 0, ferr }
			off = ((off + fal - 1) / fal) * fal
			off += fsz
			if fal > max_align { max_align = fal }
		}
		total := ((off + max_align - 1) / max_align) * max_align
		return total, max_align, ""
	}
	return 0, 0, pos_err(pos, "size_of on unsupported type kind %v (fail-closed)", t.kind)
}

@(private)
eval_expr_sizeof :: proc(ctx: ^Capture_Ctx, pkg: string, locals: ^map[string]Local_Info, arg: ^ast.Expr, pos: tokenizer.Pos) -> (i64, i64, string) {
	e := ast.unparen_expr(arg)
	#partial switch n in e.derived {
	case ^ast.Ident:
		if locals != nil && (n.name in locals^) {
			return 0, 0, pos_err(pos, "size_of on shadowed local/parameter '%s' is unsupported (fail-closed)", n.name)
		}
		is_pkg_decl := is_shadowed_builtin_ident(ctx, nil, pkg, nil, n.name)
		if sz, ok := sizeof_scalar_name(n.name); ok {
			if is_pkg_decl {
				return 0, 0, pos_err(pos, "size_of on package-shadowed built-in '%s' is unsupported (fail-closed)", n.name)
			}
			return i64(sz), i64(sz), ""
		}
		switch n.name {
		case "string", "rawptr", "cstring":
			if is_pkg_decl {
				return 0, 0, pos_err(pos, "size_of on package-shadowed built-in '%s' is unsupported (fail-closed)", n.name)
			}
			if n.name == "string" { return 16, 8, "" }
			return 8, 8, ""
		}
		rt, rerr := resolve_named_type(ctx, pkg, n.name, pos)
		if rerr != "" { return 0, 0, pos_err(pos, "size_of unsupported type '%s' (fail-closed)", n.name) }
		return sizeof_align_type(ctx, rt, pos)
	case ^ast.Selector_Expr:
		if id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok && locals != nil && (id.name in locals^) {
			return 0, 0, pos_err(pos, "size_of on field selector of local '%s' is unsupported (fail-closed)", id.name)
		}
		rt, rerr := resolve_type_expr(ctx, pkg, e)
		if rerr != "" { return 0, 0, rerr }
		return sizeof_align_type(ctx, rt, pos)
	}
	return 0, 0, pos_err(pos, "size_of only supports scalar, string, enum, and plain struct type names (fail-closed)")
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
	self_key := canonical_key(ctx, Sym_Key{pkg = pinfo.pkg, name = pinfo.odin_name})
	if callee_key == self_key {
		if ctx.sep_heap || ctx.certify_ir || pinfo.mut_param_name != "" || pinfo.uses_heap || pinfo.mutates_heap || pinfo.is_void {
			return "", Odin_Type{}, pos_err(pos, "recursive procedure '%s' with mutable/heap/void signature is unsupported (fail-closed)", pinfo.odin_name)
		}
		pinfo.is_self_recursive = true
		pinfo.needs_fuel = true
		call_lean, cerr := build_user_call_str(ctx, pinfo, locals, pinfo, args, pos)
		if cerr != "" { return "", Odin_Type{}, cerr }
		return call_lean, pinfo.ret_type, ""
	}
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
