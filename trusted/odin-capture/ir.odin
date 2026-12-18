package odin_capture

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strconv"
import "core:strings"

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
