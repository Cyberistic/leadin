package odin_capture

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strconv"
import "core:strings"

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
push_loop_label :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	label_expr: ^ast.Expr,
	body: ^ast.Stmt,
	indent: int,
	loop_depth: int,
	locals: ^map[string]Local_Info,
	sb: ^strings.Builder,
) -> (bool, string) {
	if label_expr == nil { return false, "" }
	lid, lok := label_expr.derived.(^ast.Ident)
	if !lok {
		return false, pos_err(label_expr.pos, "unsupported loop label")
	}
	for existing in pinfo.loop_labels {
		if existing.label == lid.name {
			return false, pos_err(label_expr.pos, "duplicate loop label '%s' is unsupported", lid.name)
		}
	}
	brk_var := ""
	if stmt_has_nested_labeled_break(body, lid.name, 0) {
		brk_var = next_tmp(ctx, fmt.tprintf("brk_%s", lid.name))
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let mut %s : OdinBool := false\n", brk_var)
		locals[brk_var] = Local_Info{type = Odin_Type{kind = .BOOL}, is_mut = true}
	}
	append(&pinfo.loop_labels, Loop_Label_Info{label = lid.name, brk_var = brk_var, depth = loop_depth + 1})
	return true, ""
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
	pushed_label, lerr := push_loop_label(ctx, pinfo, fs.label, fs.body, indent, loop_depth, &for_locals, sb)
	if lerr != "" { return lerr }
	defer if pushed_label { pop(&pinfo.loop_labels) }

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
			lo_s, _, lerr2 := translate_expr(ctx, pinfo, &for_locals, lo_expr, Odin_Type{kind = .I64})
			if lerr2 != "" { return lerr2 }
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
	defer pinfo.emitted_mut_locals = saved_emitted
	saved_post := pinfo.cur_loop_post
	pinfo.cur_loop_post = fs.post
	if fs.body != nil {
		if berr := translate_stmt(ctx, pinfo, &body_locals, fs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
			pinfo.cur_loop_post = saved_post
			return berr
		}
	}
	pinfo.cur_loop_post = saved_post
	if fs.post != nil {
		if perr := translate_stmt(ctx, pinfo, &body_locals, fs.post, indent + 4, loop_depth + 1, mut_vars, &body_sb); perr != "" {
			return perr
		}
	}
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
	pushed_label, lerr := push_loop_label(ctx, pinfo, rs.label, rs.body, indent, loop_depth, &range_locals, sb)
	if lerr != "" { return lerr }
	defer if pushed_label { pop(&pinfo.loop_labels) }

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
		lo_s, lo_t, lo_err := translate_expr(ctx, pinfo, &range_locals, be.left, range_t)
		if lo_err != "" { return lo_err }
		hi_s, hi_t, herr := translate_expr(ctx, pinfo, &range_locals, be.right, range_t)
		if herr != "" { return herr }
		if lo_t.kind != range_t.kind || hi_t.kind != range_t.kind {
			return pos_err(rexpr.pos, "mismatched integer range bound types")
		}

		body_st := next_tmp(ctx, "bst")
		body_sb := strings.builder_make()
		emit_unpack_state(&body_sb, indent + 4, body_st, &range_locals, mut_vars, .AS_LET_MUT)
		body_locals := clone_locals(&range_locals)
		body_locals[idx_name] = Local_Info{type = range_t, is_mut = false}
		saved_emitted := pinfo.emitted_mut_locals
		pinfo.emitted_mut_locals = fresh_emitted_mut_locals(&range_locals, mut_vars)
		defer pinfo.emitted_mut_locals = saved_emitted
		saved_post := pinfo.cur_loop_post
		pinfo.cur_loop_post = nil
		defer pinfo.cur_loop_post = saved_post
		if berr := translate_stmt(ctx, pinfo, &body_locals, rs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
			return berr
		}
		write_indent(&body_sb, indent + 4)
		fmt.sbprintf(&body_sb, "return LoopStep.cont %s\n", st_init)

		fn_name := be.op.kind == .Range_Half ? "rangeLoop" : "rangeLoopIncl"
		if range_t.kind == .U64 {
			fn_name = be.op.kind == .Range_Half ? "rangeLoopU64" : "rangeLoopU64Incl"
		} else if range_t.kind == .U8 {
			fn_name = be.op.kind == .Range_Half ? "rangeLoopU8" : "rangeLoopU8Incl"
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
				return pos_err(rs.vals[0].pos, "by-ref range loop is unsupported in sep-heap mode")
			}
			if len(rs.vals) > 2 {
				return pos_err(rs.pos, "range loop supports at most 2 variables")
			}
			elem_id, elem_ok := ast.unparen_expr(un0.expr).derived.(^ast.Ident)
			if !elem_ok || elem_id.name == "_" {
				return pos_err(rs.vals[0].pos, "unsupported by-ref range element variable")
			}
			elem_name := elem_id.name
			loop_idx := next_tmp(ctx, "idx")
			idx_name := ""
			if len(rs.vals) == 2 {
				id1, ok1 := rs.vals[1].derived.(^ast.Ident)
				if !ok1 { return pos_err(rs.vals[1].pos, "unsupported range index variable") }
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
					arr_t = bli.type
				}
			}
			if base_name == "" || arr_t.arr_len < 0 {
				return pos_err(rexpr.pos, "by-ref range loop only supports mutable fixed arrays or pointers to fixed arrays")
			}
			if elem_name == base_name || (idx_name != "" && (idx_name == base_name || elem_name == idx_name)) {
				return pos_err(rs.pos, "by-ref range loop variable shadows base array")
			}
			if _, shadows := range_locals[elem_name]; shadows {
				return pos_err(rs.vals[0].pos, "by-ref range element variable shadows existing local")
			}
			if idx_name != "" {
				if _, shadows := range_locals[idx_name]; shadows {
					return pos_err(rs.vals[1].pos, "by-ref range index variable shadows existing local")
				}
			}
			if !stmt_ok_for_byref_range(rs.body, base_name, elem_name, idx_name) {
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
			defer pinfo.emitted_mut_locals = saved_emitted
			saved_post := pinfo.cur_loop_post
			pinfo.cur_loop_post = nil
			defer pinfo.cur_loop_post = saved_post
			if berr := translate_stmt(ctx, pinfo, &body_locals, rs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
				return berr
			}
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
	for lname, li in range_locals {
		if is_dyn_backing_type(li.type) && node_refs_ident(rexpr, lname) && stmt_mutates_dyn_var(rs.body, lname) {
			return pos_err(rs.pos, "mutating dynamic array '%s' while iterating over it is unsupported (fail-closed)", lname)
		}
	}
	inferred, iok := infer_expr_type(ctx, pinfo, &range_locals, rexpr)
	if !iok {
		return pos_err(rexpr.pos, "cannot infer range expression type")
	}
	sl_s, sl_t, serr := translate_expr(ctx, pinfo, &range_locals, rexpr, inferred)
	if serr != "" { return serr }
	if sl_t.kind != .SLICE && sl_t.kind != .STRING && sl_t.kind != .ARRAY {
		return pos_err(rexpr.pos, "range loop only supports slices, strings, fixed arrays, and integer ranges")
	}
	if (sl_t.kind == .SLICE || sl_t.kind == .ARRAY) && sl_t.elem == nil {
		return pos_err(rexpr.pos, "internal: missing element type for range expression")
	}
	elem_t := sl_t.kind == .STRING ? Odin_Type{kind = .U8} : sl_t.elem^

	elem_name := next_tmp(ctx, "elem")
	idx_name := next_tmp(ctx, "idx")
	if len(rs.vals) >= 1 {
		id0, ok0 := rs.vals[0].derived.(^ast.Ident)
		if !ok0 { return pos_err(rs.vals[0].pos, "unsupported range element variable") }
		if id0.name != "_" { elem_name = id0.name }
	}
	if len(rs.vals) >= 2 {
		id1, ok1 := rs.vals[1].derived.(^ast.Ident)
		if !ok1 { return pos_err(rs.vals[1].pos, "unsupported range index variable") }
		if id1.name != "_" { idx_name = id1.name }
	}
	if len(rs.vals) > 2 {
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
	defer pinfo.emitted_mut_locals = saved_emitted
	saved_post := pinfo.cur_loop_post
	pinfo.cur_loop_post = nil
	defer pinfo.cur_loop_post = saved_post
	if berr := translate_stmt(ctx, pinfo, &body_locals, rs.body, indent + 4, loop_depth + 1, mut_vars, &body_sb); berr != "" {
		return berr
	}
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
