package odin_capture

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strings"

@(private)
is_heap_struct_scalar_field :: proc(t: Odin_Type) -> bool {
	#partial switch t.kind {
	case .BOOL, .U8, .U32, .I32, .I64, .U64, .ENUM:
		return true
	}
	return false
}

@(private)
is_heap_struct_arr_type :: proc(t: Odin_Type) -> bool {
	return t.kind == .ARRAY && t.elem != nil && (t.elem.kind == .U64 || t.elem.kind == .U32 || t.elem.kind == .U8)
}

@(private)
heap_struct_field_byte_size :: proc(t: Odin_Type) -> (int, bool) {
	if is_heap_struct_arr_type(t) {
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
		if is_heap_struct_arr_type(fld.type) {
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
unwrap_ident_call1 :: proc(e: ^ast.Expr, name: string) -> (^ast.Expr, bool) {
	c, is_call := ast.unparen_expr(e).derived.(^ast.Call_Expr)
	if !is_call || len(c.args) != 1 { return nil, false }
	id, is_id := ast.unparen_expr(c.expr).derived.(^ast.Ident)
	if !is_id || id.name != name { return nil, false }
	return c.args[0], true
}

@(private)
unwrap_uintptr_call_arg :: proc(e: ^ast.Expr) -> (^ast.Expr, bool) {
	return unwrap_ident_call1(e, "uintptr")
}

@(private)
raw_data_slice_arg :: proc(e: ^ast.Expr) -> (^ast.Expr, bool) {
	return unwrap_ident_call1(e, "raw_data")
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
emit_heap_step :: proc(ctx: ^Capture_Ctx, sb: ^strings.Builder, indent: int, prefix, rhs: string) {
	tmp := next_tmp(ctx, prefix)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : SepHeap := (← %s)\n", tmp, rhs)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "h := %s\n", tmp)
}

@(private)
emit_alloc_stack_slot :: proc(ctx: ^Capture_Ctx, pinfo: ^Proc_Info, sb: ^strings.Builder, indent, total_bytes: int) -> int {
	slot := pinfo.stack_slots
	pinfo.stack_slots += 1
	if pinfo.cur_guard != "" {
		pinfo.slot_guards[slot] = pinfo.cur_guard
	}
	emit_heap_step(ctx, sb, indent, "alloc", fmt.tprintf("allocBlock h (stackBase + %d) %d", slot, total_bytes))
	return slot
}

@(private)
require_mut_heap_local :: proc(locals: ^map[string]Local_Info, pos: tokenizer.Pos, msg: string) -> string {
	li, lok := locals["h"]
	if !lok || li.type.kind != .SEP_HEAP || !li.is_mut {
		return pos_err(pos, "%s", msg)
	}
	return ""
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
				emit_heap_step(ctx, sb, indent + 2, "free", fmt.tprintf("freeBlock h (stackBase + %d)", slot))
				slot -= 1
			}
		} else {
			emit_heap_step(ctx, sb, indent, "free", fmt.tprintf("freeBlock h (stackBase + %d)", slot))
			slot -= 1
		}
	}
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
	if t.kind != .ARRAY || t.elem == nil { return false }
	#partial switch t.elem.kind {
	case .U64, .U32, .U8, .I64, .I8:
		return true
	case .ARRAY:
		return t.elem.elem != nil && t.elem.elem.kind == .I8
	}
	return false
}

@(private)
// Keep zero-initialized `[8]u8` locals as value vectors for the `load64(&seed[0])`
// idiom in `load64_stack_array_name`.
is_stack_arr_decl :: proc(t: Odin_Type, values: []^ast.Expr) -> bool {
	if !is_heap_struct_arr_type(t) { return false }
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
				} else if inner_idx, is_inner := base_u.derived.(^ast.Index_Expr); is_inner {
					if iid, is_iid := ast.unparen_expr(inner_idx.expr).derived.(^ast.Ident); is_iid {
						if _, is_hap := find_heap_arr_param(pinfo, iid.name); is_hap {
							uses^ = true; muts^ = true
						}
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
	emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("%s h (%s) (%s)", write_fn, ps, vs))
	return true, ""
}

@(private)
extract_heap_local_ptr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr, kind: Type_Kind) -> (string, Odin_Type, bool) {
	e := ast.unparen_expr(expr)
	if un, is_un := e.derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
		e = ast.unparen_expr(un.expr)
	}
	if id, is_id := e.derived.(^ast.Ident); is_id {
		if li, ok := locals[id.name]; ok && li.type.kind == kind {
			return local_lean_name(locals, id.name), li.type, true
		}
	}
	return "", Odin_Type{}, false
}

@(private)
extract_heap_struct_addr_ptr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> (string, Odin_Type, bool) {
	return extract_heap_local_ptr(locals, expr, .HEAP_STRUCT_PTR)
}

@(private)
heap_arr_byte_size :: proc(t: Odin_Type) -> (int, bool) {
	if t.kind != .HEAP_ARR_PTR || t.elem == nil { return 0, false }
	if t.elem.kind == .U8 || t.elem.kind == .I8 { return t.arr_len, true }
	if t.elem.kind == .U32 { return t.arr_len * 4, true }
	if t.elem.kind == .U64 || t.elem.kind == .I64 { return t.arr_len * 8, true }
	if t.elem.kind == .ARRAY && t.elem.elem != nil && t.elem.elem.kind == .I8 { return t.arr_len * t.elem.arr_len, true }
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
	if p, t, ok := extract_heap_local_ptr(locals, expr, .HEAP_ARR_PTR); ok {
		return p, t, true
	}
	e := ast.unparen_expr(expr)
	if un, is_un := e.derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
		if sel, is_sel := ast.unparen_expr(un.expr).derived.(^ast.Selector_Expr); is_sel {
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
	return "", Odin_Type{}, false
}

@(private)
extract_heap_arr_addr_ptr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> (string, Odin_Type, bool) {
	return extract_heap_local_ptr(locals, expr, .HEAP_ARR_PTR)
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
			emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("copyBytes h (%s) (%s) %d", dp, sp, dt.arr_len))
			return true
		}
		if sl, is_sl := ast.unparen_expr(call.args[0]).derived.(^ast.Slice_Expr); is_sl && sl.interval.kind == .Colon {
			bs, bt, berr := translate_expr(ctx, pinfo, locals, sl.expr, Odin_Type{})
			if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
				lo, hi, bnd_err := translate_slice_bounds(ctx, pinfo, locals, sl.low, sl.high, fmt.tprintf("(%d : I64)", bt.arr_len))
				if bnd_err != "" { return false }
				ss, sst, serr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .SLICE})
				if serr == "" && sst.kind == .SLICE && sst.elem != nil && sst.elem.kind == .U8 {
					emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("writeBytesSlice h (%s) %d (%s) (%s) (%s)", bs, bt.arr_len, lo, hi, ss))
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
				emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("zeroBytes h (%s) %d", ptr, nbytes))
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
					emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("zeroBytes h ((%s).%s) %d", base_s, lean_ident(fld.name), nbytes))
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
				emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("zeroBytes h (%s) %d", ptrs[pi], sizes[pi]))
			}
			return true
		}
	}
	_ = pinfo
	return false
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
translate_rawptr_conv :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	arg: ^ast.Expr,
	pos: tokenizer.Pos,
) -> (string, Odin_Type, string) {
	a := ast.unparen_expr(arg)
	if bin, is_bin := a.derived.(^ast.Binary_Expr); is_bin && bin.op.kind == .Add {
		left_inner, lok := unwrap_uintptr_call_arg(bin.left)
		right_inner, rok := unwrap_uintptr_call_arg(bin.right)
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
	if inner, is_uintptr := unwrap_uintptr_call_arg(a); is_uintptr {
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
