package odin_capture

import "core:fmt"
import "core:odin/ast"
import "core:strconv"
import "core:strings"

@(private)
sizeof_scalar_name :: proc(name: string) -> (u64, bool) {
	switch name {
	case "i8", "u8", "byte", "bool":         return 1, true
	case "i16", "u16":                       return 2, true
	case "i32", "u32", "f32", "rune":        return 4, true
	case "i64", "u64", "int", "uint", "f64": return 8, true
	case "i128", "u128":                     return 16, true
	}
	return 0, false
}

@(private)
parse_const_int_expr :: proc(expr: ^ast.Expr, ctx: ^Capture_Ctx = nil, pkg: string = "") -> (Odin_Type, u64, i64, bool, bool, bool) {
	e := ast.unparen_expr(expr)
	explicit_t := Odin_Type{kind = .I64}
	inner := e
	#partial switch n in e.derived {
	case ^ast.Ident:
		if ctx != nil {
			key := canonical_key(ctx, Sym_Key{pkg = pkg, name = n.name})
			if ci, ok := ctx.consts[key]; ok && (ci.has_u64 || ci.has_i64) {
				return ci.type, ci.val_u64, ci.val_i64, ci.has_u64, ci.has_i64, true
			}
		}
		return {}, 0, 0, false, false, false
	case ^ast.Binary_Expr:
		_, lu, li, lhu, lhi, lok := parse_const_int_expr(n.left, ctx, pkg)
		_, ru, ri, rhu, rhi, rok := parse_const_int_expr(n.right, ctx, pkg)
		if !lok || !rok { return {}, 0, 0, false, false, false }
		lv := lhi ? li : i64(lu)
		rv := rhi ? ri : i64(ru)
		luv := lhu ? lu : u64(li)
		ruv := rhu ? ru : u64(ri)
		#partial switch n.op.kind {
		case .Add: return explicit_t, luv + ruv, lv + rv, true, true, true
		case .Sub: return explicit_t, luv - ruv, lv - rv, true, true, true
		case .Mul: return explicit_t, luv * ruv, lv * rv, true, true, true
		case .Shl:
			if rv < 0 || rv >= 64 { return {}, 0, 0, false, false, false }
			return explicit_t, luv << u64(rv), lv << u64(rv), true, true, true
		}
		return {}, 0, 0, false, false, false
	case ^ast.Call_Expr:
		if sel, is_sel := ast.unparen_expr(n.expr).derived.(^ast.Selector_Expr); is_sel && len(n.args) == 1 {
			if pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); pok && pid.name == "datetime" && sel.field.name == "Ordinal" {
				explicit_t = Odin_Type{kind = .I64}
				inner = ast.unparen_expr(n.args[0])
			} else {
				return {}, 0, 0, false, false, false
			}
		} else {
			id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident)
			if !ok || len(n.args) != 1 { return {}, 0, 0, false, false, false }
			if id.name == "size_of" {
				tid, tok := ast.unparen_expr(n.args[0]).derived.(^ast.Ident)
				if !tok { return {}, 0, 0, false, false, false }
				sz, sok := sizeof_scalar_name(tid.name)
				if !sok { return {}, 0, 0, false, false, false }
				return explicit_t, sz, i64(sz), true, true, true
			}
			kt, kok := scalar_int_kind_by_name(id.name)
			if !kok { return {}, 0, 0, false, false, false }
			explicit_t = Odin_Type{kind = kt}
			inner = ast.unparen_expr(n.args[0])
		}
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
	if ct, uv, iv, hu, _, cok := parse_const_int_expr(e); cok {
		val := hu ? i64(uv) : iv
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
parse_enum_table_string_lit :: proc(e: ^ast.Expr) -> (string, string) {
	lit, lok := ast.unparen_expr(e).derived.(^ast.Basic_Lit)
	if !lok || lit.tok.kind != .String {
		return "", pos_err(e.pos, "enum table element must be a string literal")
	}
	bytes, pok := parse_string_bytes(lit.tok.text)
	if !pok {
		return "", pos_err(e.pos, "unsupported string literal %s in enum table", lit.tok.text)
	}
	return bytes_to_lean_odin_string(bytes), ""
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
parse_enum_table_row :: proc(comp: ^ast.Comp_Lit, einfo: ^Enum_Info, label: string) -> ([]string, string) {
	vals := make([]string, len(einfo.variants))
	seen := make([]bool, len(einfo.variants))
	for i in 0 ..< len(einfo.variants) {
		vals[i] = "(#[] : OdinString)"
	}
	for el in comp.elems {
		fv, is_fv := el.derived.(^ast.Field_Value)
		if !is_fv {
			return nil, pos_err(el.pos, "enum table '%s' entries must use explicit enum keys", label)
		}
		idx, kerr := parse_enum_table_key(fv.field, einfo)
		if kerr != "" { return nil, kerr }
		if seen[idx] {
			return nil, pos_err(el.pos, "duplicate key in enum table '%s'", label)
		}
		seen[idx] = true
		slean, serr := parse_enum_table_string_lit(fv.value)
		if serr != "" { return nil, serr }
		vals[idx] = slean
	}
	return vals, ""
}
