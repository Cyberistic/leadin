package odin_capture

import "core:odin/ast"

@(private)
stmt_uses_raw_data_cast_on :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	State :: struct { target: string, found: bool }
	st := State{target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.found { return nil }
		if _, is_pl := n.derived.(^ast.Proc_Lit); is_pl { return nil }
		if call, ok := n.derived.(^ast.Call_Expr); ok {
			if _, is_pt := ast.unparen_expr(call.expr).derived.(^ast.Pointer_Type); is_pt && len(call.args) == 1 {
				if se, sok := raw_data_slice_arg(call.args[0]); sok {
					if sid, id_ok := ast.unparen_expr(se).derived.(^ast.Ident); id_ok && sid.name == s.target {
						s.found = true
						return nil
					}
				}
			}
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, stmt)
	return st.found
}

@(private)
stmt_uses_raw_data_on :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	State :: struct { target: string, found: bool, shadowed: bool }
	st := State{target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.shadowed { return nil }
		if vd, is_vd := n.derived.(^ast.Value_Decl); is_vd {
			for nm in vd.names {
				if id, ok := ast.unparen_expr(nm).derived.(^ast.Ident); ok && id.name == "raw_data" {
					s.shadowed = true
					return nil
				}
			}
		}
		if _, is_pl := n.derived.(^ast.Proc_Lit); is_pl { return nil }
		if call, ok := n.derived.(^ast.Call_Expr); ok {
			if se, sok := raw_data_slice_arg(call); sok {
				if sid, id_ok := ast.unparen_expr(se).derived.(^ast.Ident); id_ok && sid.name == s.target {
					s.found = true
				}
			}
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, stmt)
	return st.found && !st.shadowed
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
	State :: struct { target: string, found: bool }
	st := State{target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.found { return nil }
		if _, is_pl := n.derived.(^ast.Proc_Lit); is_pl { return nil }
		if asgn, ok := n.derived.(^ast.Assign_Stmt); ok && asgn.op.kind == .Eq && len(asgn.lhs) == 1 && len(asgn.rhs) == 1 {
			if lid, lok := ast.unparen_expr(asgn.lhs[0]).derived.(^ast.Ident); lok && lid.name == s.target {
				if sl, sok := ast.unparen_expr(asgn.rhs[0]).derived.(^ast.Slice_Expr); sok {
					if sid, id_ok := ast.unparen_expr(sl.expr).derived.(^ast.Ident); id_ok && sid.name == s.target {
						s.found = true
						return nil
					}
				}
			}
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, stmt)
	return st.found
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
				   (sel.field.name == "unchecked_put_u64le" || sel.field.name == "unchecked_put_u32le" || sel.field.name == "unchecked_put_u32be") {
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
	} else if call, cok := e.derived.(^ast.Call_Expr); cok && len(call.args) == 2 {
		if sel, sok := ast.unparen_expr(call.expr).derived.(^ast.Selector_Expr); sok && sel.field.name == "reinterpret" {
			if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && pid.name == "slice" {
				e = ast.unparen_expr(call.args[1])
			}
		}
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
					if pid.name == "endian" && (sel.field.name == "unchecked_put_u32le" || sel.field.name == "unchecked_put_u32be" || sel.field.name == "unchecked_put_u64le" || sel.field.name == "put_i32" || sel.field.name == "put_i64" || sel.field.name == "put_f64") {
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
stmt_mutates_or_addrs_global :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	State :: struct { target: string, found: bool }
	st := State{target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.found { return nil }
		#partial switch v in n.derived {
		case ^ast.Unary_Expr:
			if v.op.kind == .And && expr_root_ident_matches(v.expr, s.target) {
				s.found = true
				return nil
			}
		case ^ast.Call_Expr:
			if cid, cok := ast.unparen_expr(v.expr).derived.(^ast.Ident); cok && cid.name == "copy" && len(v.args) >= 1 {
				if expr_root_ident_matches(v.args[0], s.target) {
					s.found = true
					return nil
				}
			}
		case ^ast.Assign_Stmt:
			for l in v.lhs {
				if expr_root_ident_matches(l, s.target) {
					s.found = true
					return nil
				}
			}
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, stmt)
	return st.found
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
is_pure_dyn_delete_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	stmt: ^ast.Stmt,
) -> (base_var: string, field_name: string, is_owned_slice: bool, ok: bool) {
	if ctx.sep_heap || stmt == nil { return "", "", false, false }
	es, is_es := stmt.derived.(^ast.Expr_Stmt)
	if !is_es { return "", "", false, false }
	call, is_call := ast.unparen_expr(es.expr).derived.(^ast.Call_Expr)
	if !is_call || (len(call.args) != 1 && len(call.args) != 2) { return "", "", false, false }
	if len(call.args) == 2 && !is_erased_alloc_arg(pinfo, call.args[1]) {
		return "", "", false, false
	}
	cid, is_cid := ast.unparen_expr(call.expr).derived.(^ast.Ident)
	if !is_cid || cid.name != "delete" { return "", "", false, false }
	arg := ast.unparen_expr(call.args[0])
	if vid, is_vid := arg.derived.(^ast.Ident); is_vid {
		li, lok := locals[vid.name]
		if lok && !is_proc_param(pinfo, vid.name) && li.type.kind == .SLICE {
			if li.type.is_dyn {
				return vid.name, "", false, true
			}
			if li.owned_slice {
				return vid.name, "", true, true
			}
		}
		return "", "", false, false
	}
	if sel, is_sel := arg.derived.(^ast.Selector_Expr); is_sel {
		sid, is_sid := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
		if !is_sid { return "", "", false, false }
		li, lok := locals[sid.name]
		if !lok || is_proc_param(pinfo, sid.name) || li.type.kind != .STRUCT { return "", "", false, false }
		sinfo, sok := find_struct_info(ctx, li.type)
		if !sok { return "", "", false, false }
		for f in sinfo.fields {
			if f.name == sel.field.name && f.type.kind == .SLICE && f.type.readonly_dyn {
				return sid.name, sel.field.name, false, true
			}
		}
	}
	return "", "", false, false
}

@(private)
is_non_aliasing_return_expr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Basic_Lit, ^ast.Implicit_Selector_Expr:
		return true
	case ^ast.Ident:
		if n.name == "nil" || n.name == "true" || n.name == "false" {
			return true
		}
		if li, lok := locals[n.name]; lok {
			return is_int_kind(li.type.kind) || li.type.kind == .BOOL || li.type.kind == .F32 || li.type.kind == .F64 || li.type.kind == .ENUM
		}
		return false
	case ^ast.Unary_Expr:
		if n.op.kind == .Sub || n.op.kind == .Add || n.op.kind == .Not || n.op.kind == .Xor {
			return is_non_aliasing_return_expr(locals, n.expr)
		}
		return false
	}
	return false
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

@(private)
expr_place_root_ident :: proc(expr: ^ast.Expr) -> (string, bool) {
	if expr == nil { return "", false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		return n.name, true
	case ^ast.Selector_Expr:
		return expr_place_root_ident(n.expr)
	case ^ast.Index_Expr:
		return expr_place_root_ident(n.expr)
	case ^ast.Deref_Expr:
		return expr_place_root_ident(n.expr)
	}
	return "", false
}

@(private)
is_ro_addr_expr :: proc(locals: ^map[string]Local_Info, expr: ^ast.Expr) -> bool {
	if locals == nil || expr == nil { return false }
	if id, ok := ast.unparen_expr(expr).derived.(^ast.Ident); ok {
		if li, lok := locals[id.name]; lok && li.ro_addr {
			return true
		}
	}
	return false
}

// Returns true if evaluating `expr` can produce a pointer, slice, or aggregate value aliasing
// backing storage of `name`. Pure scalar operations (arithmetic, comparisons, len/cap/size_of,
// scalar builtin casts) cannot produce aliases; all other expressions default to fail-closed
// `node_refs_ident`.
@(private)
expr_may_alias_ident :: proc(expr: ^ast.Expr, name: string) -> bool {
	if expr == nil { return false }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Basic_Lit:
		return false
	case ^ast.Ident:
		return n.name == name
	case ^ast.Binary_Expr:
		return false
	case ^ast.Unary_Expr:
		if n.op.kind == .And {
			return expr_may_alias_ident(n.expr, name)
		}
		return false
	case ^ast.Selector_Expr:
		return expr_may_alias_ident(n.expr, name)
	case ^ast.Deref_Expr:
		return expr_may_alias_ident(n.expr, name)
	case ^ast.Index_Expr:
		return expr_may_alias_ident(n.expr, name)
	case ^ast.Slice_Expr:
		return expr_may_alias_ident(n.expr, name)
	case ^ast.Ternary_If_Expr:
		return expr_may_alias_ident(n.x, name) || expr_may_alias_ident(n.y, name)
	case ^ast.Ternary_When_Expr:
		return expr_may_alias_ident(n.x, name) || expr_may_alias_ident(n.y, name)
	case ^ast.Comp_Lit:
		for elem in n.elems {
			if fv, is_fv := elem.derived.(^ast.Field_Value); is_fv {
				if expr_may_alias_ident(fv.value, name) { return true }
			} else if expr_may_alias_ident(elem, name) {
				return true
			}
		}
		return false
	case ^ast.Type_Cast:
		if tid, tok := ast.unparen_expr(n.type).derived.(^ast.Ident); tok {
			if _, is_bt := builtin_type_by_name(tid.name); is_bt { return false }
		}
		return expr_may_alias_ident(n.expr, name)
	case ^ast.Call_Expr:
		if cid, cok := ast.unparen_expr(n.expr).derived.(^ast.Ident); cok {
			_, is_bt := builtin_type_by_name(cid.name)
			if is_bt || cid.name == "len" || cid.name == "cap" || cid.name == "min" || cid.name == "max" || cid.name == "abs" || cid.name == "clamp" || cid.name == "size_of" {
				return false
			}
		}
		for arg in n.args {
			if fv, is_fv := arg.derived.(^ast.Field_Value); is_fv {
				if expr_may_alias_ident(fv.value, name) { return true }
			} else if expr_may_alias_ident(arg, name) {
				return true
			}
		}
		return false
	}
	return node_refs_ident(e, name)
}

@(private)
stmt_mutates_ident :: proc(ctx: ^Capture_Ctx, stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	State :: struct {
		ctx:    ^Capture_Ctx,
		target: string,
		found:  bool,
	}
	st := State{ctx = ctx, target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.found { return nil }
		if _, is_pl := n.derived.(^ast.Proc_Lit); is_pl { return nil }
		#partial switch e in n.derived {
		case ^ast.Assign_Stmt:
			for lhs in e.lhs {
				if root, rok := expr_place_root_ident(lhs); rok && root == s.target {
					s.found = true
					return nil
				}
			}
		case ^ast.Range_Stmt:
			if len(e.vals) >= 1 {
				if un, is_un := ast.unparen_expr(e.vals[0]).derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
					if expr_may_alias_ident(e.expr, s.target) {
						s.found = true
						return nil
					}
				}
			}
		case ^ast.Call_Expr:
			is_pure_call := false
			ce := ast.unparen_expr(e.expr)
			if cid, cok := ce.derived.(^ast.Ident); cok {
				_, is_bt := builtin_type_by_name(cid.name)
				if is_bt || cid.name == "len" || cid.name == "cap" || cid.name == "min" || cid.name == "max" || cid.name == "abs" || cid.name == "clamp" || cid.name == "size_of" {
					is_pure_call = true
				} else if s.ctx != nil {
					ckey := canonical_key(s.ctx, Sym_Key{pkg = "", name = cid.name})
					if _, has_c := s.ctx.procs[ckey]; has_c && !s.ctx.visiting_procs[ckey] {
						if resolve_proc(s.ctx, ckey) == "" {
							target_p := s.ctx.procs[ckey]
							if target_p.mut_param_name == "" && !target_p.mutates_heap {
								is_pure_call = true
							}
						}
					}
				}
			} else if csel, csok := ce.derived.(^ast.Selector_Expr); csok && s.ctx != nil {
				if cpid, cpok := ast.unparen_expr(csel.expr).derived.(^ast.Ident); cpok {
					tpkg := (cpid.name == s.ctx.primary_pkg_name) ? "" : cpid.name
					ckey := canonical_key(s.ctx, Sym_Key{pkg = tpkg, name = csel.field.name})
					if _, has_c := s.ctx.procs[ckey]; has_c && !s.ctx.visiting_procs[ckey] {
						if resolve_proc(s.ctx, ckey) == "" {
							target_p := s.ctx.procs[ckey]
							if target_p.mut_param_name == "" && !target_p.mutates_heap {
								is_pure_call = true
							}
						}
					}
				}
			}
			if !is_pure_call {
				for arg in e.args {
					if expr_may_alias_ident(arg, s.target) {
						s.found = true
						return nil
					}
				}
			}
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, stmt)
	return st.found
}

@(private)
stmt_mutates_ident_or_alias :: proc(ctx: ^Capture_Ctx, stmt: ^ast.Stmt, root_name: string) -> bool {
	if stmt == nil { return false }
	tracked := make(map[string]bool)
	tracked[root_name] = true
	State :: struct {
		tracked: ^map[string]bool,
		changed: bool,
	}
	rhs_aliases_tracked :: proc(tracked: ^map[string]bool, expr: ^ast.Expr) -> bool {
		for tname in tracked {
			if expr_may_alias_ident(expr, tname) { return true }
		}
		return false
	}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		if _, is_pl := n.derived.(^ast.Proc_Lit); is_pl { return nil }
		s := cast(^State)visitor.data
		#partial switch e in n.derived {
		case ^ast.Value_Decl:
			if len(e.names) == len(e.values) {
				for nm, i in e.names {
					if id, iok := nm.derived.(^ast.Ident); iok && id.name != "_" && !s.tracked[id.name] {
						if rhs_aliases_tracked(s.tracked, e.values[i]) {
							s.tracked[id.name] = true
							s.changed = true
						}
					}
				}
			} else if len(e.values) > 0 {
				any_alias := false
				for rv in e.values {
					if rhs_aliases_tracked(s.tracked, rv) {
						any_alias = true
						break
					}
				}
				if any_alias {
					for nm in e.names {
						if id, iok := nm.derived.(^ast.Ident); iok && id.name != "_" && !s.tracked[id.name] {
							s.tracked[id.name] = true
							s.changed = true
						}
					}
				}
			}
		case ^ast.Assign_Stmt:
			if e.op.kind == .Eq {
				if len(e.lhs) == len(e.rhs) {
					for lhs, i in e.lhs {
						if root, rok := expr_place_root_ident(lhs); rok && root != "_" && !s.tracked[root] {
							if rhs_aliases_tracked(s.tracked, e.rhs[i]) {
								s.tracked[root] = true
								s.changed = true
							}
						}
					}
				} else if len(e.rhs) > 0 {
					any_alias := false
					for rv in e.rhs {
						if rhs_aliases_tracked(s.tracked, rv) {
							any_alias = true
							break
						}
					}
					if any_alias {
						for lhs in e.lhs {
							if root, rok := expr_place_root_ident(lhs); rok && root != "_" && !s.tracked[root] {
								s.tracked[root] = true
								s.changed = true
							}
						}
					}
				}
			}
		case ^ast.Range_Stmt:
			if len(e.vals) >= 1 && rhs_aliases_tracked(s.tracked, e.expr) {
				val0 := ast.unparen_expr(e.vals[0])
				if un, is_un := val0.derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
					val0 = ast.unparen_expr(un.expr)
				}
				if id, iok := val0.derived.(^ast.Ident); iok && id.name != "_" && !s.tracked[id.name] {
					s.tracked[id.name] = true
					s.changed = true
				}
			}
		}
		return visitor
	}
	for {
		st := State{tracked = &tracked, changed = false}
		v := ast.Visitor{visit = visit, data = &st}
		ast.walk(&v, stmt)
		if !st.changed { break }
	}
	for tname in tracked {
		if stmt_mutates_ident(ctx, stmt, tname) { return true }
	}
	return false
}

@(private)
expr_ptr_param_strictly_readonly :: proc(expr: ^ast.Expr, name: string) -> bool {
	if expr == nil || !node_refs_ident(expr, name) { return true }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		return n.name != name
	case ^ast.Selector_Expr:
		if bid, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok && bid.name == name {
			return true
		}
		return expr_ptr_param_strictly_readonly(n.expr, name)
	case ^ast.Deref_Expr:
		if bid, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok && bid.name == name {
			return true
		}
		return expr_ptr_param_strictly_readonly(n.expr, name)
	case ^ast.Index_Expr:
		if !expr_ptr_param_strictly_readonly(n.index, name) { return false }
		if bid, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok && bid.name == name {
			return true
		}
		return expr_ptr_param_strictly_readonly(n.expr, name)
	case ^ast.Slice_Expr:
		return expr_ptr_param_strictly_readonly(n.expr, name) &&
			expr_ptr_param_strictly_readonly(n.low, name) &&
			expr_ptr_param_strictly_readonly(n.high, name)
	case ^ast.Unary_Expr:
		if n.op.kind == .And { return false }
		return expr_ptr_param_strictly_readonly(n.expr, name)
	case ^ast.Binary_Expr:
		if n.op.kind == .Cmp_Eq || n.op.kind == .Not_Eq {
			lid, lok := ast.unparen_expr(n.left).derived.(^ast.Ident)
			rid, rok := ast.unparen_expr(n.right).derived.(^ast.Ident)
			if lok && lid.name == name { return rok && rid.name == "nil" }
			if rok && rid.name == name { return lok && lid.name == "nil" }
		}
		return expr_ptr_param_strictly_readonly(n.left, name) &&
			expr_ptr_param_strictly_readonly(n.right, name)
	case ^ast.Ternary_If_Expr:
		return expr_ptr_param_strictly_readonly(n.cond, name) &&
			expr_ptr_param_strictly_readonly(n.x, name) &&
			expr_ptr_param_strictly_readonly(n.y, name)
	case ^ast.Type_Cast:
		return expr_ptr_param_strictly_readonly(n.expr, name)
	case ^ast.Call_Expr:
		if cid, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok && cid.name == "len" && len(n.args) == 1 {
			return expr_ptr_param_strictly_readonly(n.args[0], name)
		}
		return false
	}
	return false
}

@(private)
stmt_ptr_param_strictly_readonly :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return true }
	#partial switch s in stmt.derived {
	case ^ast.Empty_Stmt, ^ast.Branch_Stmt:
		return true
	case ^ast.Block_Stmt:
		for st in s.stmts {
			if !stmt_ptr_param_strictly_readonly(st, name) { return false }
		}
		return true
	case ^ast.Assign_Stmt:
		for lhs in s.lhs {
			if node_refs_ident(lhs, name) { return false }
		}
		for rhs in s.rhs {
			if node_refs_ident(rhs, name) { return false }
		}
		return true
	case ^ast.Value_Decl:
		for nm in s.names {
			if id, ok := nm.derived.(^ast.Ident); ok && id.name == name { return false }
		}
		for v in s.values {
			if node_refs_ident(v, name) { return false }
		}
		return true
	case ^ast.If_Stmt:
		return stmt_ptr_param_strictly_readonly(s.init, name) &&
			expr_ptr_param_strictly_readonly(s.cond, name) &&
			stmt_ptr_param_strictly_readonly(s.body, name) &&
			stmt_ptr_param_strictly_readonly(s.else_stmt, name)
	case ^ast.For_Stmt:
		return stmt_ptr_param_strictly_readonly(s.init, name) &&
			expr_ptr_param_strictly_readonly(s.cond, name) &&
			stmt_ptr_param_strictly_readonly(s.post, name) &&
			stmt_ptr_param_strictly_readonly(s.body, name)
	case ^ast.Range_Stmt:
		elem_bound := ""
		for v, vi in s.vals {
			if un, is_un := ast.unparen_expr(v).derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
				if node_refs_ident(s.expr, name) { return false }
				if id, ok := ast.unparen_expr(un.expr).derived.(^ast.Ident); ok && id.name == name { return false }
			} else if id, ok := ast.unparen_expr(v).derived.(^ast.Ident); ok {
				if id.name == name { return false }
				if vi == 0 && id.name != "_" { elem_bound = id.name }
			}
		}
		if node_refs_ident(s.expr, name) && elem_bound != "" && !stmt_val_strictly_readonly(s.body, elem_bound) {
			return false
		}
		return stmt_ptr_param_strictly_readonly(s.init, name) &&
			expr_ptr_param_strictly_readonly(s.expr, name) &&
			stmt_ptr_param_strictly_readonly(s.body, name)
	case ^ast.Switch_Stmt:
		return stmt_ptr_param_strictly_readonly(s.init, name) &&
			expr_ptr_param_strictly_readonly(s.cond, name) &&
			stmt_ptr_param_strictly_readonly(s.body, name)
	case ^ast.Case_Clause:
		for c in s.list {
			if !expr_ptr_param_strictly_readonly(c, name) { return false }
		}
		for st in s.body {
			if !stmt_ptr_param_strictly_readonly(st, name) { return false }
		}
		return true
	case ^ast.Return_Stmt:
		for r in s.results {
			if !expr_ptr_param_strictly_readonly(r, name) { return false }
		}
		return true
	case ^ast.Expr_Stmt:
		return expr_ptr_param_strictly_readonly(s.expr, name)
	case ^ast.Defer_Stmt:
		return stmt_ptr_param_strictly_readonly(s.stmt, name)
	}
	return !node_refs_ident(stmt, name)
}

// Conservative check that a range-bound element value derived from a read-only
// pointer param cannot be mutated, address-taken, aliased into a local, or
// passed to a non-len call (prevents transitive slice mutation via `[][]T`).
@(private)
stmt_val_strictly_readonly :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil || !node_refs_ident(stmt, name) { return true }
	#partial switch s in stmt.derived {
	case ^ast.Empty_Stmt, ^ast.Branch_Stmt:
		return true
	case ^ast.Block_Stmt:
		for st in s.stmts {
			if !stmt_val_strictly_readonly(st, name) { return false }
		}
		return true
	case ^ast.Assign_Stmt:
		return false
	case ^ast.Value_Decl:
		return false
	case ^ast.If_Stmt:
		return stmt_val_strictly_readonly(s.init, name) &&
			expr_val_strictly_readonly(s.cond, name) &&
			stmt_val_strictly_readonly(s.body, name) &&
			stmt_val_strictly_readonly(s.else_stmt, name)
	case ^ast.For_Stmt:
		return stmt_val_strictly_readonly(s.init, name) &&
			expr_val_strictly_readonly(s.cond, name) &&
			stmt_val_strictly_readonly(s.post, name) &&
			stmt_val_strictly_readonly(s.body, name)
	case ^ast.Range_Stmt:
		for v in s.vals {
			if un, is_un := ast.unparen_expr(v).derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
				if node_refs_ident(s.expr, name) { return false }
			}
		}
		return stmt_val_strictly_readonly(s.init, name) &&
			expr_val_strictly_readonly(s.expr, name) &&
			stmt_val_strictly_readonly(s.body, name)
	case ^ast.Switch_Stmt:
		return stmt_val_strictly_readonly(s.init, name) &&
			expr_val_strictly_readonly(s.cond, name) &&
			stmt_val_strictly_readonly(s.body, name)
	case ^ast.Case_Clause:
		for c in s.list {
			if !expr_val_strictly_readonly(c, name) { return false }
		}
		for st in s.body {
			if !stmt_val_strictly_readonly(st, name) { return false }
		}
		return true
	case ^ast.Return_Stmt:
		for r in s.results {
			if !expr_val_strictly_readonly(r, name) { return false }
		}
		return true
	}
	return false
}

@(private)
expr_val_strictly_readonly :: proc(expr: ^ast.Expr, name: string) -> bool {
	if expr == nil || !node_refs_ident(expr, name) { return true }
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		return true
	case ^ast.Binary_Expr:
		return expr_val_strictly_readonly(n.left, name) && expr_val_strictly_readonly(n.right, name)
	case ^ast.Unary_Expr:
		if n.op.kind == .And { return false }
		return expr_val_strictly_readonly(n.expr, name)
	case ^ast.Selector_Expr:
		return expr_val_strictly_readonly(n.expr, name)
	case ^ast.Index_Expr:
		return expr_val_strictly_readonly(n.expr, name) && expr_val_strictly_readonly(n.index, name)
	case ^ast.Ternary_If_Expr:
		return expr_val_strictly_readonly(n.cond, name) && expr_val_strictly_readonly(n.x, name) && expr_val_strictly_readonly(n.y, name)
	case ^ast.Type_Cast:
		return expr_val_strictly_readonly(n.expr, name)
	case ^ast.Call_Expr:
		if cid, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok && cid.name == "len" && len(n.args) == 1 {
			return expr_val_strictly_readonly(n.args[0], name)
		}
		return false
	}
	return false
}

// Conservative check that a statement does not mutate a dynamic-array variable `name`
// (local `[dynamic]T` or `^[dynamic]T`) during `for x in ...` iteration: rejects any
// assignment LHS referencing `name`, address-of `&name...`, mutating by-ref loop over
// `name`, or non-`len` call referencing `name`.
@(private)
stmt_mutates_dyn_var :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil || !node_refs_ident(stmt, name) { return false }
	State :: struct { target: string, mutated: bool }
	st := State{target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.mutated { return nil }
		if _, is_pl := n.derived.(^ast.Proc_Lit); is_pl { return nil }
		#partial switch x in n.derived {
		case ^ast.Assign_Stmt:
			for lhs in x.lhs {
				if node_refs_ident(lhs, s.target) {
					s.mutated = true
					return nil
				}
			}
		case ^ast.Unary_Expr:
			if x.op.kind == .And && node_refs_ident(x.expr, s.target) {
				s.mutated = true
				return nil
			}
		case ^ast.Range_Stmt:
			if len(x.vals) >= 1 {
				if un, is_un := ast.unparen_expr(x.vals[0]).derived.(^ast.Unary_Expr); is_un && un.op.kind == .And {
					if node_refs_ident(x.expr, s.target) {
						s.mutated = true
						return nil
					}
				}
			}
		case ^ast.Call_Expr:
			is_len := false
			if cid, ok := ast.unparen_expr(x.expr).derived.(^ast.Ident); ok && cid.name == "len" {
				is_len = true
			}
			if !is_len {
				for a in x.args {
					if node_refs_ident(a, s.target) {
						s.mutated = true
						return nil
					}
				}
			}
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, stmt)
	return st.mutated
}

@(private)
stmt_has_defer_referencing :: proc(stmt: ^ast.Stmt, name: string) -> bool {
	if stmt == nil { return false }
	State :: struct { target: string, found: bool }
	st := State{target = name}
	visit :: proc(visitor: ^ast.Visitor, n: ^ast.Node) -> ^ast.Visitor {
		if n == nil { return nil }
		s := cast(^State)visitor.data
		if s.found { return nil }
		if _, is_pl := n.derived.(^ast.Proc_Lit); is_pl { return nil }
		if df, is_df := n.derived.(^ast.Defer_Stmt); is_df {
			if node_refs_ident(df.stmt, s.target) {
				s.found = true
				return nil
			}
		}
		return visitor
	}
	v := ast.Visitor{visit = visit, data = &st}
	ast.walk(&v, stmt)
	return st.found
}
