package odin_capture

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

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
		if base_var, field_name, is_owned_slice, dok := is_pure_dyn_delete_stmt(ctx, pinfo, locals, s); dok {
			is_named_ret := false
			for rn in pinfo.named_ret_names {
				if rn == base_var { is_named_ret = true; break }
			}
			if is_proc_body && loop_depth == 0 && !is_owned_slice {
				if !is_named_ret &&
				   !stmts_ref_dyn_target(stmts[si + 1:], base_var, field_name) &&
				   !stmts_ref_dyn_target(pinfo.defers[:], base_var, field_name) {
					continue
				}
				return pos_err(s.pos, "delete of dynamic array followed by subsequent use is unsupported (fail-closed)")
			}
			if is_owned_slice && !is_named_ret && len(pinfo.defers) == 0 && pinfo.mut_param_name == "" && !pinfo.mutates_heap && si + 1 < len(stmts) {
				if ret, is_ret := stmts[si + 1].derived.(^ast.Return_Stmt); is_ret && !stmt_refs_dyn_target(ret, base_var, "") {
					all_safe := true
					for rv in ret.results {
						if !is_non_aliasing_return_expr(locals, rv) {
							all_safe = false
							break
						}
					}
					if all_safe {
						continue
					}
				}
			}
			if is_owned_slice {
				return pos_err(s.pos, "delete of local slice is only supported immediately before a non-aliasing return (fail-closed)")
			}
		}
		if err := translate_stmt(ctx, pinfo, locals, s, indent, loop_depth, loop_mut_vars, sb); err != "" {
			return err
		}
	}
	return ""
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
		for rv in s.results {
			if is_ro_addr_expr(locals, rv) {
				return pos_err(rv.pos, "cannot return local read-only address-of binding (fail-closed)")
			}
		}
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
			expr_lean, expr_t, err := hoist_mut_expr(ctx, pinfo, locals, s.results[0], pinfo.orig_ret_type, indent, sb)
			if err != "" { return err }
			if pinfo.orig_ret_type.is_dyn && (!expr_t.is_dyn || expr_t.readonly_dyn) {
				return pos_err(s.results[0].pos, "dynamic array return requires an owned [dynamic]T value (fail-closed)")
			}
			if !pinfo.orig_ret_type.is_dyn && expr_t.is_dyn {
				return pos_err(s.results[0].pos, "returning a dynamic array as a non-dynamic type is unsupported (aliasing fail-closed)")
			}
			if expr_contains_dyn_slice_view(ctx, pinfo, locals, s.results[0]) && !is_safe_owned_local_dyn_return(ctx, pinfo, locals, s.results[0]) {
				return pos_err(s.results[0].pos, "returning a sub-slice of a dynamic array is unsupported (aliasing fail-closed)")
			}
			expr_lean, expr_t, err = maybe_wrap_union(ctx, pinfo.orig_ret_type, expr_lean, expr_t, s.results[0].pos)
			if err != "" { return err }
			_ = expr_t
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
				el, et, err := hoist_mut_expr(ctx, pinfo, locals, r, pinfo.orig_ret_type.elems[i], indent, sb)
				if err != "" { return err }
				if pinfo.orig_ret_type.elems[i].is_dyn && (!et.is_dyn || et.readonly_dyn) {
					return pos_err(r.pos, "dynamic array return requires an owned [dynamic]T value (fail-closed)")
				}
				if !pinfo.orig_ret_type.elems[i].is_dyn && et.is_dyn {
					return pos_err(r.pos, "returning a dynamic array as a non-dynamic type is unsupported (aliasing fail-closed)")
				}
				if expr_contains_dyn_slice_view(ctx, pinfo, locals, r) {
					return pos_err(r.pos, "returning a sub-slice of a dynamic array is unsupported (aliasing fail-closed)")
				}
				el, et, err = maybe_wrap_union(ctx, pinfo.orig_ret_type.elems[i], el, et, r.pos)
				if err != "" { return err }
				_ = et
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
		if _, _, is_owned_slice, dok := is_pure_dyn_delete_stmt(ctx, pinfo, locals, s.stmt); dok && !is_owned_slice {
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
		then_start := len(sb.buf)
		if berr := translate_stmt(ctx, pinfo, &then_locals, s.body, indent + 2, loop_depth, loop_mut_vars, sb); berr != "" {
			pinfo.cur_guard = saved_guard
			return berr
		}
		if len(sb.buf) == then_start {
			write_indent(sb, indent + 2)
			strings.write_string(sb, "pure ()\n")
		}
		pinfo.cur_guard = saved_guard
		if s.else_stmt != nil {
			write_indent(sb, indent)
			strings.write_string(sb, "else do\n")
			else_locals := clone_locals(&if_locals)
			else_start := len(sb.buf)
			if eerr := translate_stmt(ctx, pinfo, &else_locals, s.else_stmt, indent + 2, loop_depth, loop_mut_vars, sb); eerr != "" {
				return eerr
			}
			if len(sb.buf) == else_start {
				write_indent(sb, indent + 2)
				strings.write_string(sb, "pure ()\n")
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
	// Stage 24/25: pure value-mode `append(target, ...)` and Stage 30 `clear(&dyn)` on local dynamic arrays
	if !ctx.sep_heap {
		if id, id_ok := ce.derived.(^ast.Ident); id_ok && id.name == "append" {
			if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "append") {
				return pos_err(call.pos, "shadowed append identifier is unsupported (fail-closed)")
			}
			return translate_append_stmt(ctx, pinfo, locals, call, indent, sb)
		}
		if id, id_ok := ce.derived.(^ast.Ident); id_ok && id.name == "clear" {
			if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "clear") {
				return pos_err(call.pos, "shadowed clear identifier is unsupported (fail-closed)")
			}
			if len(call.args) != 1 {
				return pos_err(call.pos, "clear() expects exactly 1 argument (fail-closed)")
			}
			un, is_un := ast.unparen_expr(call.args[0]).derived.(^ast.Unary_Expr)
			if !is_un || un.op.kind != .And {
				return pos_err(call.args[0].pos, "clear() only supports address of a local mutable dynamic array &v (fail-closed)")
			}
			vid, is_vid := ast.unparen_expr(un.expr).derived.(^ast.Ident)
			if !is_vid {
				return pos_err(call.args[0].pos, "clear() only supports address of a local mutable dynamic array &v (fail-closed)")
			}
			li, lok := locals[vid.name]
			if !lok || !li.is_mut || is_proc_param(pinfo, vid.name) || li.type.kind != .SLICE || !li.type.is_dyn || li.type.nullable || li.type.elem == nil {
				return pos_err(call.args[0].pos, "clear() only supports address of a local mutable dynamic array &v (fail-closed)")
			}
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := (#[] : %s)\n", local_lean_name(locals, vid.name), lean_type_name(li.type))
			return ""
		}
	}
	// strings.write_* / endian.unchecked_put_* / fmt.sbprintf / slice.sort
	if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok {
		if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok {
			if pid.name == "fmt" && sel.field.name == "sbprintf" {
				if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "fmt") {
					return pos_err(call.pos, "shadowed fmt package identifier in fmt.sbprintf is unsupported (fail-closed)")
				}
				return translate_fmt_sbprintf_stmt(ctx, pinfo, locals, call, indent, sb)
			}
			if pid.name == "slice" && sel.field.name == "sort" {
				if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "slice") {
					return pos_err(call.pos, "shadowed slice package identifier in slice.sort is unsupported (fail-closed)")
				}
				return translate_slice_sort_stmt(ctx, pinfo, locals, call, indent, sb)
			}
			if len(call.args) == 2 {
				if pid.name == "strings" && (sel.field.name == "write_byte" || sel.field.name == "write_string" || sel.field.name == "write_bytes" || sel.field.name == "write_i64") {
					return translate_strings_write_stmt(ctx, pinfo, locals, call, sel.field.name, indent, sb)
				}
				if pid.name == "endian" && (sel.field.name == "unchecked_put_u64le" || sel.field.name == "unchecked_put_u32le" || sel.field.name == "unchecked_put_u32be") {
					return translate_endian_put_stmt(ctx, pinfo, locals, call, sel.field.name, es.pos, indent, sb)
				}
			}
		}
	}
	if sel, sel_ok := ce.derived.(^ast.Selector_Expr); sel_ok && len(call.args) == 3 {
		if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && pid.name == "endian" {
			if sel.field.name == "put_i32" || sel.field.name == "put_i64" || sel.field.name == "put_f64" {
				return translate_endian_checked_put_stmt(ctx, pinfo, locals, call, sel.field.name, es.pos, indent, sb)
			}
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
		arg_strs, aerr := prepare_mut_call_args(ctx, pinfo, locals, callee, mcall, indent, sb)
		if aerr != "" { return aerr }
		prefix := callee.mutates_heap ? "hupd" : "mupd"
		_, uerr := emit_mut_user_call(ctx, pinfo, locals, callee, mcall, indent, sb, prefix, arg_strs)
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
				ct, uv, iv, hu, hi, cok := parse_const_int_expr(vd.values[0], ctx, pinfo.pkg)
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
	is_all_undef_init :: proc(vd: ^ast.Value_Decl) -> bool {
		if len(vd.values) == 0 { return true }
		if len(vd.values) != len(vd.names) { return false }
		for v in vd.values {
			if _, is_u := ast.unparen_expr(v).derived.(^ast.Undef); !is_u { return false }
		}
		return true
	}
	if ctx.sep_heap && is_stack_arr_decl(explicit_t, vd.values) && is_all_undef_init(vd) {
		elem_bytes := explicit_t.elem.kind == .U64 ? 8 : (explicit_t.elem.kind == .U32 ? 4 : 1)
		total_bytes := explicit_t.arr_len * elem_bytes
		for nm in vd.names {
			id, id_ok := nm.derived.(^ast.Ident)
			if !id_ok || id.name == "_" { return pos_err(nm.pos, "unsupported stack array variable name") }
			slot := emit_alloc_stack_slot(ctx, pinfo, sb, indent, total_bytes)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : Ptr := %c alloc := stackBase + %d, offset := (0 : I64) }\n", lean_ident(id.name), '{', slot)
			ec := new(Odin_Type)
			ec^ = explicit_t.elem^
			locals[id.name] = Local_Info{type = Odin_Type{kind = .HEAP_ARR_PTR, elem = ec, arr_len = explicit_t.arr_len}, is_mut = false}
		}
		return ""
	}

	// Stack-allocated local heap struct(s) under sep-heap: `tmp: Group_Element = ---`
	if ctx.sep_heap {
		if sinfo, is_hs := is_heap_struct_type(ctx, explicit_t); is_hs && is_all_undef_init(vd) {
			for nm in vd.names {
				id, id_ok := nm.derived.(^ast.Ident)
				if !id_ok || id.name == "_" { return pos_err(nm.pos, "unsupported stack struct variable name") }
				fparts := make([]string, len(sinfo.fields))
				for fld, fi in sinfo.fields {
					total_bytes, bok := heap_struct_field_byte_size(fld.type)
					if !bok { return pos_err(nm.pos, "unsupported heap struct field type in '%s'", sinfo.odin_name) }
					slot := emit_alloc_stack_slot(ctx, pinfo, sb, indent, total_bytes)
					fparts[fi] = fmt.tprintf("%s := %c alloc := stackBase + %d, offset := (0 : I64) }", lean_ident(fld.name), '{', slot)
				}
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : %s := %c %s }\n", lean_ident(id.name), sinfo.lean_name, '{', strings.join(fparts, ", "))
				locals[id.name] = Local_Info{type = Odin_Type{kind = .HEAP_STRUCT_PTR, name = sinfo.lean_name, pkg = sinfo.pkg}, is_mut = false}
			}
			return ""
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
			locals[id.name] = Local_Info{type = explicit_t, is_mut = true, lean_name = ln, fresh_local_struct = (explicit_t.kind == .STRUCT)}
		}
		return ""
	}

	// Multi-return destructuring: `res, over := intrinsics.overflow_mul(a, b)`
	if len(vd.names) > 1 && len(vd.values) == 1 {
		if is_ro_addr_expr(locals, vd.values[0]) {
			return pos_err(vd.values[0].pos, "cannot copy local read-only address-of binding (fail-closed)")
		}
		if expr_contains_dyn_slice_view(ctx, pinfo, locals, vd.values[0]) {
			return pos_err(vd.values[0].pos, "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)")
		}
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
				if et.kind == .OPAQUE {
					return pos_err(nm.pos, "cannot bind opaque tuple element '%s' (must discard with '_')", id.name)
				}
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
	if handled, rerr := try_translate_local_ro_addr_decl(ctx, pinfo, locals, vd, indent, sb); handled {
		return rerr
	}

	tmps := make([]string, len(vd.names))
	types := make([]Odin_Type, len(vd.names))
	for i in 0 ..< len(vd.names) {
		if is_ro_addr_expr(locals, vd.values[i]) {
			return pos_err(vd.values[i].pos, "cannot copy local read-only address-of binding (fail-closed)")
		}
		if expr_contains_dyn_slice_view(ctx, pinfo, locals, vd.values[i]) {
			return pos_err(vd.values[i].pos, "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)")
		}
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
			if explicit_t.kind == .UNION {
				rl, rt, rerr = maybe_wrap_union(ctx, explicit_t, rl, rt, vd.values[i].pos)
				if rerr != "" { return rerr }
			}
			rhs_lean = rl
			rhs_t = rt
		}
		if explicit_t.kind != .INVALID && !types_equal(explicit_t, rhs_t) {
			return pos_err(vd.values[i].pos, "type mismatch in local variable initialization")
		}
		if rhs_t.is_dyn && !is_make_dyn_call(vd.values[i]) {
			if _, is_call := ast.unparen_expr(vd.values[i]).derived.(^ast.Call_Expr); !is_call {
				return pos_err(vd.values[i].pos, "aliasing copy of dynamic array into a new local is unsupported (fail-closed)")
			}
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
			locals[id.name] = Local_Info{type = types[i], is_mut = true, lean_name = ln, owned_slice = is_make_slice_call(vd.values[i]), fresh_local_struct = (types[i].kind == .STRUCT && is_fresh_struct_init(vd.values[i]))}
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
	if type_contains_ro_ptr(ctx, cur_t) {
		return "", pos_err(pos, "mutation of read-only pointer struct is unsupported (fail-closed)")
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
		if op == .Quo_Eq {
			div_s, derr := emit_div_op(cur_t, false, cur_expr, rhs_val, pos)
			if derr != "" { return "", derr }
			upd := next_tmp(ctx, "upd")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := %s\n", upd, lean_type_name(cur_t), div_s)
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
		if cur_t.elem.kind == .STRUCT && cur_t.elem.is_recursive {
			return "", pos_err(pos, "mutation through recursive struct pointer '%s' is unsupported (fail-closed)", cur_t.elem.name)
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
		if sinfo.is_recursive {
			return "", pos_err(pos, "mutation of recursive struct '%s' is unsupported (fail-closed)", sinfo.odin_name)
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
			if is_ro_addr_expr(locals, asgn.rhs[0]) {
				return pos_err(asgn.rhs[0].pos, "cannot assign local read-only address-of binding (fail-closed)")
			}
			if expr_contains_dyn_slice_view(ctx, pinfo, locals, asgn.rhs[0]) {
				return pos_err(asgn.rhs[0].pos, "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)")
			}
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
			if rt.elems[i].kind == .OPAQUE {
				return pos_err(lhs_u.pos, "cannot assign opaque tuple element (must discard with '_')")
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
	if asgn.op.kind != .Eq && asgn.op.kind != .Shl_Eq && asgn.op.kind != .Shr_Eq && asgn.op.kind != .Quo_Eq {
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
				if herr := require_mut_heap_local(locals, lhs_e.pos, "heap assignment requires a mutable SepHeap local 'h'"); herr != "" {
					return herr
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
				emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("%s h (%s) (%s)", write_fn, ps, rhs_lean))
				return ""
			}
		}
	}

	rhs_tmps := make([]string, len(asgn.lhs))
	for i in 0 ..< len(asgn.lhs) {
		if is_ro_addr_expr(locals, asgn.rhs[i]) {
			return pos_err(asgn.rhs[i].pos, "cannot assign local read-only address-of binding (fail-closed)")
		}
		if expr_contains_dyn_slice_view(ctx, pinfo, locals, asgn.rhs[i]) {
			return pos_err(asgn.rhs[i].pos, "storing a sub-slice of a dynamic array into a local is unsupported (aliasing fail-closed)")
		}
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

	apply_compound_heap_val :: proc(
		ctx: ^Capture_Ctx,
		sb: ^strings.Builder,
		indent: int,
		asgn: ^ast.Assign_Stmt,
		val_t: Odin_Type,
		read_rhs: string,
		rhs_val: string,
	) -> (string, string) {
		if asgn.op.kind == .Eq { return rhs_val, "" }
		op_s, op_ok := compound_assign_op_str(asgn.op.kind)
		if !op_ok { return "", pos_err(asgn.pos, "unsupported compound assignment operator '%s'", asgn.op.text) }
		old_tmp := next_tmp(ctx, "hold")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (← %s)\n", old_tmp, lean_type_name(val_t), read_rhs)
		return fmt.tprintf("(%s %s %s)", old_tmp, op_s, rhs_val), ""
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
								if herr := require_mut_heap_local(locals, lhs_e.pos, "heap struct field assignment requires a mutable SepHeap local 'h'"); herr != "" {
									return herr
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
									emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("writeByte h %s %s", ptr_expr, strings.to_string(ms)))
									continue assign_loop
								}
								rfn, rok := heap_read_fn(fld.type.kind)
								wfn, wok := heap_write_fn(fld.type.kind)
								if !rok || !wok {
									return pos_err(lhs_e.pos, "unsupported heap struct field type %v", fld.type.kind)
								}
								val_s, cerr := apply_compound_heap_val(ctx, sb, indent, asgn, fld.type, fmt.tprintf("%s h %s", rfn, ptr_expr), rhs_tmps[i])
								if cerr != "" { return cerr }
								emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("%s h %s (%s)", wfn, ptr_expr, val_s))
								continue assign_loop
							}
						}
					}
				}
			}
			if idx, is_idx := lhs_e.derived.(^ast.Index_Expr); is_idx {
				if inner, is_inner := ast.unparen_expr(idx.expr).derived.(^ast.Index_Expr); is_inner {
					ibs, ibt, iberr := translate_expr(ctx, pinfo, locals, inner.expr, Odin_Type{})
					if iberr == "" && ibt.kind == .HEAP_ARR_PTR && ibt.elem != nil && ibt.elem.kind == .ARRAY && ibt.elem.elem != nil && ibt.elem.elem.kind == .I8 {
						if herr := require_mut_heap_local(locals, lhs_e.pos, "heap array assignment requires a mutable SepHeap local 'h'"); herr != "" {
							return herr
						}
						ridx_s, rierr := eval_i64_index(ctx, pinfo, locals, inner.index)
						if rierr != "" { return rierr }
						cidx_s, cierr := eval_i64_index(ctx, pinfo, locals, idx.index)
						if cierr != "" { return cierr }
						row_expr := fmt.tprintf("(← indexHeapArr2DI8 (%s) %d %d (%s))", ibs, ibt.arr_len, ibt.elem.arr_len, ridx_s)
						if asgn.op.kind != .Eq {
							row_tmp := next_tmp(ctx, "hrow")
							write_indent(sb, indent)
							fmt.sbprintf(sb, "let %s : Ptr := %s\n", row_tmp, row_expr)
							row_expr = row_tmp
						}
						val_s, cerr := apply_compound_heap_val(ctx, sb, indent, asgn, Odin_Type{kind = .I8}, fmt.tprintf("readArrI8 h (%s) %d (%s)", row_expr, ibt.elem.arr_len, cidx_s), rhs_tmps[i])
						if cerr != "" { return cerr }
						emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("writeArrI8 h (%s) %d (%s) (%s)", row_expr, ibt.elem.arr_len, cidx_s, val_s))
						continue
					}
				}
				bs, bt, berr := translate_expr(ctx, pinfo, locals, idx.expr, Odin_Type{})
				if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil {
					if herr := require_mut_heap_local(locals, lhs_e.pos, "heap array assignment requires a mutable SepHeap local 'h'"); herr != "" {
						return herr
					}
					elem_t := bt.elem^
					read_fn, write_fn := "", ""
					#partial switch elem_t.kind {
					case .U64: read_fn, write_fn = "readArrU64LE", "writeArrU64LE"
					case .I64: read_fn, write_fn = "readArrI64LE", "writeArrI64LE"
					case .U32: read_fn, write_fn = "readArrU32LE", "writeArrU32LE"
					case .U8:  read_fn, write_fn = "readArrByte",  "writeArrByte"
					case .I8:  read_fn, write_fn = "readArrI8",    "writeArrI8"
					case:
						return pos_err(lhs_e.pos, "unsupported heap array store element type %v", elem_t.kind)
					}
					idx_s, ierr := eval_i64_index(ctx, pinfo, locals, idx.index)
					if ierr != "" { return ierr }
					val_s, cerr := apply_compound_heap_val(ctx, sb, indent, asgn, elem_t, fmt.tprintf("%s h (%s) %d (%s)", read_fn, bs, bt.arr_len, idx_s), rhs_tmps[i])
					if cerr != "" { return cerr }
					emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("%s h (%s) %d (%s) (%s)", write_fn, bs, bt.arr_len, idx_s, val_s))
					continue
				}
				if berr == "" && bt.kind == .HEAP_I64_SLICE {
					if bt.nullable {
						return pos_err(lhs_e.pos, "mutation of nullable heap i64 slice is unsupported (fail-closed)")
					}
					if herr := require_mut_heap_local(locals, lhs_e.pos, "heap i64 slice assignment requires a mutable SepHeap local 'h'"); herr != "" {
						return herr
					}
					idx_s, ierr := eval_i64_index(ctx, pinfo, locals, idx.index)
					if ierr != "" { return ierr }
					val_s, cerr := apply_compound_heap_val(ctx, sb, indent, asgn, Odin_Type{kind = .I64}, fmt.tprintf("readSliceI64LE h (%s).1 (%s).2 (%s)", bs, bs, idx_s), rhs_tmps[i])
					if cerr != "" { return cerr }
					emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("writeSliceI64LE h (%s).1 (%s).2 (%s) (%s)", bs, bs, idx_s, val_s))
					continue assign_loop
				}
			}
			if deref, is_deref := lhs_e.derived.(^ast.Deref_Expr); is_deref {
				ps, pt, perr := translate_expr(ctx, pinfo, locals, deref.expr, Odin_Type{})
				if perr == "" && pt.kind == .HEAP_SCALAR_PTR && pt.elem != nil {
					if herr := require_mut_heap_local(locals, lhs_e.pos, "heap scalar pointer assignment requires a mutable SepHeap local 'h'"); herr != "" {
						return herr
					}
					rfn, rok := heap_read_fn(pt.elem.kind)
					wfn, wok := heap_write_fn(pt.elem.kind)
					if !rok || !wok {
						return pos_err(lhs_e.pos, "unsupported heap scalar pointer element type %v", pt.elem.kind)
					}
					val_s, cerr := apply_compound_heap_val(ctx, sb, indent, asgn, pt.elem^, fmt.tprintf("%s h (%s)", rfn, ps), rhs_tmps[i])
					if cerr != "" { return cerr }
					emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("%s h (%s) (%s)", wfn, ps, val_s))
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
			if len(frames) == 0 && li.type.is_dyn && !is_make_dyn_call(asgn.rhs[i]) {
				if _, is_call := ast.unparen_expr(asgn.rhs[i]).derived.(^ast.Call_Expr); !is_call {
					return pos_err(asgn.rhs[i].pos, "aliasing copy of dynamic array in assignment is unsupported (fail-closed)")
				}
			}
			rl_name := local_lean_name(locals, root_name)
			new_root, uerr := update_place_frames(ctx, pinfo, locals, rl_name, li.type, frames, asgn.op.kind, rhs_tmps[i], indent, lhs_e.pos, sb)
			if uerr != "" { return uerr }
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := %s\n", rl_name, new_root)
			if len(frames) == 0 && li.owned_slice && !is_make_slice_call(asgn.rhs[i]) {
				li.owned_slice = false
				locals[root_name] = li
			}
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
	vals_1d, rerr := parse_enum_table_row(comp, outer_enum, id.name)
	if rerr != "" { return true, rerr }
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

// Stage 30: local read-only address-of bindings (`x := &container[idx]`) in pure scalar procs.
@(private)
try_translate_local_ro_addr_decl :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	vd: ^ast.Value_Decl,
	indent: int,
	sb: ^strings.Builder,
) -> (bool, string) {
	if ctx.sep_heap || len(vd.names) != 1 || len(vd.values) != 1 {
		return false, ""
	}
	un, is_un := ast.unparen_expr(vd.values[0]).derived.(^ast.Unary_Expr)
	if !is_un || un.op.kind != .And {
		return false, ""
	}
	if vd.type != nil {
		return true, pos_err(vd.pos, "explicit type on read-only local address-of binding is unsupported (fail-closed)")
	}
	if pinfo.mut_param_name != "" || pinfo.mutates_heap {
		return true, pos_err(vd.pos, "read-only local address-of binding is unsupported in mutating procedure (aliasing fail-closed)")
	}
	id, id_ok := vd.names[0].derived.(^ast.Ident)
	if !id_ok || id.name == "_" {
		return true, pos_err(vd.names[0].pos, "unsupported variable name for read-only local address-of binding")
	}
	idx, is_idx := ast.unparen_expr(un.expr).derived.(^ast.Index_Expr)
	if !is_idx {
		return true, pos_err(un.pos, "read-only local address-of binding only supports struct array/slice indexing '&arr[i]' (fail-closed)")
	}
	root_name, has_root := expr_place_root_ident(idx.expr)
	if !has_root {
		return true, pos_err(idx.expr.pos, "read-only local address-of binding requires a named read-only container (fail-closed)")
	}
	base_li, in_locals := locals[root_name]
	if !in_locals {
		return true, pos_err(idx.expr.pos, "read-only local address-of binding container '%s' not found (fail-closed)", root_name)
	}
	if base_li.is_mut || stmt_mutates_ident_or_alias(ctx, pinfo.lit.body, root_name) {
		return true, pos_err(un.pos, "cannot take read-only address of mutated container '%s' (aliasing fail-closed)", root_name)
	}
	val_lean, val_t, verr := translate_expr(ctx, pinfo, locals, idx, Odin_Type{})
	if verr != "" { return true, verr }
	if val_t.kind != .STRUCT || val_t.is_recursive {
		return true, pos_err(un.pos, "read-only local address-of binding only supports non-recursive struct elements (fail-closed)")
	}
	if type_contains_f64(ctx, val_t) { pinfo.uses_f64 = true }
	ep := new(Odin_Type)
	ep^ = val_t
	ptr_t := Odin_Type{kind = .PTR, elem = ep}
	tmp := next_tmp(ctx, "roaddr")
	ln := alloc_mut_local_lean_name(ctx, pinfo, locals, id.name)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : %s := %s\n", tmp, lean_type_name(val_t), val_lean)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : %s := (some %s)\n", ln, lean_type_name(ptr_t), tmp)
	locals[id.name] = Local_Info{type = ptr_t, is_mut = false, lean_name = ln, ro_addr = true}
	return true, ""
}

@(private)
is_fresh_struct_init :: proc(expr: ^ast.Expr) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	if cl, is_cl := e.derived.(^ast.Comp_Lit); is_cl {
		return len(cl.elems) == 0
	}
	if ce, is_ce := e.derived.(^ast.Call_Expr); is_ce {
		return len(ce.args) == 0
	}
	return false
}

@(private)
type_contains_dyn :: proc(ctx: ^Capture_Ctx, t: Odin_Type, depth := 0) -> bool {
	if depth > 16 { return true }
	if t.kind == .SLICE { return t.is_dyn || t.readonly_dyn }
	if (t.kind == .ARRAY || t.kind == .PTR) && t.elem != nil {
		return type_contains_dyn(ctx, t.elem^, depth + 1)
	}
	if t.kind == .STRUCT {
		sinfo, ok := find_struct_info(ctx, t)
		if !ok { return true }
		for f in sinfo.fields {
			if type_contains_dyn(ctx, f.type, depth + 1) { return true }
		}
		return false
	}
	if t.kind == .UNION {
		for u in ctx.ordered_unions {
			if u.lean_name == t.name {
				for v in u.variants {
					if type_contains_dyn(ctx, v.type, depth + 1) { return true }
				}
				return false
			}
		}
		return true
	}
	return false
}

@(private)
stmt_reassigns_ident_or_field :: proc(s: ^ast.Stmt, name: string, field: string) -> bool {
	if s == nil { return false }
	#partial switch n in s.derived {
	case ^ast.Block_Stmt:
		for st in n.stmts {
			if stmt_reassigns_ident_or_field(st, name, field) { return true }
		}
	case ^ast.Assign_Stmt:
		for l in n.lhs {
			le := ast.unparen_expr(l)
			if id, ok := le.derived.(^ast.Ident); ok && id.name == name { return true }
			if sel, ok := le.derived.(^ast.Selector_Expr); ok {
				if sid, sok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); sok && sid.name == name && sel.field.name == field {
					return true
				}
			}
		}
	case ^ast.If_Stmt:
		return stmt_reassigns_ident_or_field(n.init, name, field) ||
			stmt_reassigns_ident_or_field(n.body, name, field) ||
			stmt_reassigns_ident_or_field(n.else_stmt, name, field)
	case ^ast.For_Stmt:
		return stmt_reassigns_ident_or_field(n.init, name, field) ||
			stmt_reassigns_ident_or_field(n.post, name, field) ||
			stmt_reassigns_ident_or_field(n.body, name, field)
	case ^ast.Range_Stmt:
		return stmt_reassigns_ident_or_field(n.body, name, field)
	case ^ast.Switch_Stmt:
		return stmt_reassigns_ident_or_field(n.init, name, field) ||
			stmt_reassigns_ident_or_field(n.body, name, field)
	case ^ast.Type_Switch_Stmt:
		return stmt_reassigns_ident_or_field(n.body, name, field)
	case ^ast.Case_Clause:
		for st in n.body {
			if stmt_reassigns_ident_or_field(st, name, field) { return true }
		}
	case ^ast.Defer_Stmt:
		return true
	}
	return false
}

// Returns true iff `expr` is a direct full-slice `v[:]` or `w.f[:]` of an owned mutable local
// `[dynamic]T` (not a parameter, not `^[dynamic]T`, not a sub-slice, not aliased from a struct
// parameter/copy/reassignment, and not referenced by any `defer`) in a single-return non-mutating proc.
@(private)
is_safe_owned_local_dyn_return :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
) -> bool {
	if ctx.sep_heap || pinfo.mut_param_name != "" || pinfo.mutates_heap { return false }
	sl, is_sl := ast.unparen_expr(expr).derived.(^ast.Slice_Expr)
	if !is_sl || sl.interval.kind != .Colon || sl.low != nil || sl.high != nil { return false }
	base := ast.unparen_expr(sl.expr)
	if id, is_id := base.derived.(^ast.Ident); is_id {
		li, ok := locals[id.name]
		if !ok || !li.is_mut || is_proc_param(pinfo, id.name) { return false }
		if li.type.kind != .SLICE || !li.type.is_dyn || li.type.readonly_dyn || li.type.nullable { return false }
		return !stmt_has_defer_referencing(pinfo.lit.body, id.name)
	} else if sel, is_sel := base.derived.(^ast.Selector_Expr); is_sel {
		sid, is_sid := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
		if !is_sid { return false }
		li, ok := locals[sid.name]
		if !ok || !li.is_mut || !li.fresh_local_struct || is_proc_param(pinfo, sid.name) || li.type.kind != .STRUCT { return false }
		for p in pinfo.params {
			if type_contains_dyn(ctx, p.type) { return false }
		}
		bt, bok := infer_expr_type(ctx, pinfo, locals, base)
		if !bok || bt.kind != .SLICE || (!bt.is_dyn && !bt.readonly_dyn) || bt.nullable { return false }
		return !stmt_reassigns_ident_or_field(pinfo.lit.body, sid.name, sel.field.name)
	}
	return false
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
