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

	ctx := Capture_Ctx{}

	if err = load_source(&ctx, "", req.source_path); err != "" {
		return res, err
	}
	for ex in req.extra_sources {
		if ex.alias == "" || ex.path == "" {
			return res, "capture: extra_sources entries require both alias and path"
		}
		if err = load_source(&ctx, ex.alias, ex.path); err != "" {
			return res, err
		}
	}

	for src in ctx.sources {
		if err = index_file(&ctx, src); err != "" {
			return res, err
		}
	}

	for pname in req.procs {
		key := Sym_Key{pkg = "", name = pname}
		if err = resolve_proc(&ctx, key); err != "" {
			return res, err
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

	ctypes := make([]string, len(ctx.ordered_enums))
	for e, i in ctx.ordered_enums {
		ctypes[i] = e.odin_name
	}
	res.captured_types = ctypes

	res.no_bounds_check_sites = ctx.no_bounds_check_sites[:]
	return res, ""
}

@(private)
load_source :: proc(ctx: ^Capture_Ctx, alias, path: string) -> string {
	raw, rerr := os.read_entire_file(path, context.allocator)
	if rerr != nil {
		return fmt.tprintf("capture: failed to read %s: %v", path, rerr)
	}
	digest: [32]u8
	chash.hash_bytes_to_buffer(.SHA256, raw, digest[:])
	hex_bytes := hex.encode(digest[:])
	sha := string(hex_bytes)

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
index_file :: proc(ctx: ^Capture_Ctx, src: Parsed_Source) -> string {
	for decl in src.file.decls {
		vd, ok := decl.derived.(^ast.Value_Decl)
		if !ok {
			continue
		}
		if vd.is_mutable || len(vd.names) != len(vd.values) {
			continue
		}
		for i in 0 ..< len(vd.names) {
			ident, id_ok := vd.names[i].derived.(^ast.Ident)
			if !id_ok {
				continue
			}
			val := ast.unparen_expr(vd.values[i])
			key := Sym_Key{pkg = src.pkg_alias, name = ident.name}
			lean_name := make_lean_name(src.pkg_alias, ident.name)

			#partial switch v in val.derived {
			case ^ast.Enum_Type:
				variants := make([]string, len(v.fields))
				for fld, fi in v.fields {
					if fi_ident, is_id := fld.derived.(^ast.Ident); is_id {
						variants[fi] = fi_ident.name
					} else {
						// Defer error to resolution if this enum is actually requested
						variants[fi] = ""
					}
				}
				info := new(Enum_Info)
				info^ = Enum_Info{
					pkg       = src.pkg_alias,
					odin_name = ident.name,
					lean_name = lean_name,
					variants  = variants,
				}
				ctx.enums[key] = info

			case ^ast.Proc_Lit:
				info := new(Proc_Info)
				info^ = Proc_Info{
					pkg       = src.pkg_alias,
					odin_name = ident.name,
					lean_name = lean_name,
					file_path = src.path,
					lit       = v,
				}
				ctx.procs[key] = info
			}
		}
	}
	return ""
}

@(private)
make_lean_name :: proc(pkg, name: string) -> string {
	if pkg == "" {
		return name
	}
	return fmt.tprintf("%s_%s", pkg, name)
}

@(private)
resolve_enum :: proc(ctx: ^Capture_Ctx, key: Sym_Key, pos: tokenizer.Pos) -> (^Enum_Info, string) {
	info, ok := ctx.enums[key]
	if !ok {
		return nil, pos_err(pos, "unsupported or unknown enum '%s'", key.name)
	}
	for v in info.variants {
		if v == "" {
			return nil, pos_err(pos, "enum '%s' has non-trivial variant values (unsupported)", key.name)
		}
	}
	if !ctx.visited_enums[key] {
		ctx.visited_enums[key] = true
		append(&ctx.ordered_enums, info)
	}
	return info, ""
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
		case "bool": return Odin_Type{kind = .BOOL}, ""
		case "u8":   return Odin_Type{kind = .U8}, ""
		case "i32":  return Odin_Type{kind = .I32}, ""
		case "u32":  return Odin_Type{kind = .U32}, ""
		case "i64", "int":   return Odin_Type{kind = .I64}, ""
		case "u64", "uint":  return Odin_Type{kind = .U64}, ""
		case "f64":  return Odin_Type{kind = .F64}, ""
		}
		key := Sym_Key{pkg = pkg, name = n.name}
		if einfo, err := resolve_enum(ctx, key, e.pos); err == "" {
			return Odin_Type{kind = .ENUM, name = einfo.lean_name, pkg = pkg}, ""
		}
		return Odin_Type{}, pos_err(e.pos, "unsupported type identifier '%s'", n.name)

	case ^ast.Selector_Expr:
		pident, p_ok := ast.unparen_expr(n.expr).derived.(^ast.Ident)
		if !p_ok {
			return Odin_Type{}, pos_err(e.pos, "unsupported qualified type expression")
		}
		key := Sym_Key{pkg = pident.name, name = n.field.name}
		if einfo, err := resolve_enum(ctx, key, e.pos); err == "" {
			return Odin_Type{kind = .ENUM, name = einfo.lean_name, pkg = pident.name}, ""
		}
		return Odin_Type{}, pos_err(e.pos, "unsupported qualified type '%s.%s'", pident.name, n.field.name)
	}
	return Odin_Type{}, pos_err(e.pos, "unsupported type AST node %T", e.derived)
}

@(private)
resolve_proc :: proc(ctx: ^Capture_Ctx, key: Sym_Key) -> string {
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

	lit := info.lit
	if lit.body == nil {
		return pos_err(lit.pos, "foreign procedure '%s' without body is unsupported", info.odin_name)
	}
	if lit.type == nil || lit.type.params == nil || lit.type.results == nil {
		return pos_err(lit.pos, "procedure '%s' must have explicit params and single return type", info.odin_name)
	}
	if lit.type.generic || lit.type.diverging {
		return pos_err(lit.pos, "generic or diverging procedure '%s' is unsupported", info.odin_name)
	}
	if len(lit.type.results.list) != 1 || len(lit.type.results.list[0].names) > 1 {
		return pos_err(lit.pos, "procedure '%s' must return exactly one value in Stage 0", info.odin_name)
	}

	ret_t, rerr := resolve_type_expr(ctx, info.pkg, lit.type.results.list[0].type)
	if rerr != "" {
		return rerr
	}
	info.ret_type = ret_t

	params: [dynamic]Proc_Param
	locals := make(map[string]Odin_Type)
	for fld in lit.type.params.list {
		if fld.default_value != nil {
			return pos_err(fld.pos, "default parameter values are unsupported")
		}
		pt, perr := resolve_type_expr(ctx, info.pkg, fld.type)
		if perr != "" {
			return perr
		}
		for nm in fld.names {
			id, id_ok := nm.derived.(^ast.Ident)
			if !id_ok {
				return pos_err(nm.pos, "unsupported parameter pattern")
			}
			append(&params, Proc_Param{name = id.name, type = pt})
			locals[id.name] = pt
		}
	}
	info.params = params[:]

	body_blk, blk_ok := lit.body.derived.(^ast.Block_Stmt)
	if !blk_ok {
		return pos_err(lit.body.pos, "procedure body must be a block")
	}

	sb := strings.builder_make()
	if serr := translate_block_stmts(ctx, info, &locals, body_blk.stmts, 2, &sb); serr != "" {
		return serr
	}
	info.body_lean = strings.to_string(sb)

	delete_key(&ctx.visiting_procs, key)
	ctx.visited_procs[key] = true
	append(&ctx.ordered_procs, info)
	return ""
}

@(private)
translate_block_stmts :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Odin_Type,
	stmts: []^ast.Stmt,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	for s in stmts {
		if err := translate_stmt(ctx, pinfo, locals, s, indent, sb); err != "" {
			return err
		}
	}
	return ""
}

@(private)
write_indent :: proc(sb: ^strings.Builder, indent: int) {
	for _ in 0 ..< indent {
		strings.write_byte(sb, ' ')
	}
}

@(private)
translate_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Odin_Type,
	stmt: ^ast.Stmt,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if stmt == nil {
		return ""
	}
	if .No_Bounds_Check in stmt.state_flags {
		append(&ctx.no_bounds_check_sites, fmt.tprintf("%s:%d", pinfo.file_path, stmt.pos.line))
	}
	#partial switch s in stmt.derived {
	case ^ast.Empty_Stmt:
		return ""

	case ^ast.Block_Stmt:
		return translate_block_stmts(ctx, pinfo, locals, s.stmts, indent, sb)

	case ^ast.Return_Stmt:
		if len(s.results) != 1 {
			return pos_err(stmt.pos, "expected single return expression")
		}
		expr_lean, _, err := translate_expr(ctx, pinfo, locals, s.results[0], pinfo.ret_type)
		if err != "" {
			return err
		}
		write_indent(sb, indent)
		fmt.sbprintf(sb, "return %s\n", expr_lean)
		return ""

	case ^ast.If_Stmt:
		if s.init != nil {
			return pos_err(stmt.pos, "if-init statements are not supported yet")
		}
		cond_lean, _, cerr := translate_expr(ctx, pinfo, locals, s.cond, Odin_Type{kind = .BOOL})
		if cerr != "" {
			return cerr
		}
		write_indent(sb, indent)
		fmt.sbprintf(sb, "if %s then do\n", cond_lean)
		if berr := translate_stmt(ctx, pinfo, locals, s.body, indent + 2, sb); berr != "" {
			return berr
		}
		if s.else_stmt != nil {
			write_indent(sb, indent)
			strings.write_string(sb, "else do\n")
			if eerr := translate_stmt(ctx, pinfo, locals, s.else_stmt, indent + 2, sb); eerr != "" {
				return eerr
			}
		}
		return ""
	}
	return pos_err(stmt.pos, "unsupported statement %T", stmt.derived)
}

@(private)
types_equal :: proc(a, b: Odin_Type) -> bool {
	if a.kind != b.kind {
		return false
	}
	if a.kind == .ENUM {
		return a.name == b.name
	}
	return true
}

@(private)
infer_expr_type :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Odin_Type,
	expr: ^ast.Expr,
) -> (Odin_Type, bool) {
	if expr == nil {
		return Odin_Type{}, false
	}
	e := ast.unparen_expr(expr)
	#partial switch n in e.derived {
	case ^ast.Ident:
		if t, ok := locals[n.name]; ok {
			return t, true
		}
	case ^ast.Call_Expr:
		if id, ok := ast.unparen_expr(n.expr).derived.(^ast.Ident); ok {
			if target, found := ctx.procs[Sym_Key{pkg = pinfo.pkg, name = id.name}]; found {
				return target.ret_type, true
			}
		}
	case ^ast.Binary_Expr:
		#partial switch n.op.kind {
		case .Cmp_Eq, .Not_Eq, .Lt, .Lt_Eq, .Gt, .Gt_Eq, .Cmp_And, .Cmp_Or:
			return Odin_Type{kind = .BOOL}, true
		case .Add, .Sub, .Mul:
			if lt, lok := infer_expr_type(ctx, pinfo, locals, n.left); lok {
				return lt, true
			}
			return infer_expr_type(ctx, pinfo, locals, n.right)
		}
	case ^ast.Unary_Expr:
		if n.op.kind == .Not {
			return Odin_Type{kind = .BOOL}, true
		}
		return infer_expr_type(ctx, pinfo, locals, n.expr)
	}
	return Odin_Type{}, false
}

@(private)
translate_expr :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Odin_Type,
	expr: ^ast.Expr,
	expected: Odin_Type,
) -> (string, Odin_Type, string) {
	if expr == nil {
		return "", Odin_Type{}, "nil expression"
	}
	if .No_Bounds_Check in expr.state_flags {
		append(&ctx.no_bounds_check_sites, fmt.tprintf("%s:%d", pinfo.file_path, expr.pos.line))
	}

	#partial switch n in expr.derived {
	case ^ast.Paren_Expr:
		inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, expected)
		if err != "" {
			return "", Odin_Type{}, err
		}
		return fmt.tprintf("(%s)", inner), t, ""

	case ^ast.Ident:
		if n.name == "true" || n.name == "false" {
			return n.name, Odin_Type{kind = .BOOL}, ""
		}
		if t, ok := locals[n.name]; ok {
			return n.name, t, ""
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unknown identifier '%s'", n.name)

	case ^ast.Implicit_Selector_Expr:
		if expected.kind != .ENUM {
			return "", Odin_Type{}, pos_err(expr.pos, "implicit enum selector '.%s' without enum type context", n.field.name)
		}
		return fmt.tprintf("%s.%s", expected.name, n.field.name), expected, ""

	case ^ast.Basic_Lit:
		#partial switch n.tok.kind {
		case .Integer:
			if expected.kind == .INVALID {
				return "", Odin_Type{}, pos_err(expr.pos, "untyped integer literal '%s' with no target type", n.tok.text)
			}
			val, ok := strconv.parse_i64(n.tok.text)
			if !ok {
				return "", Odin_Type{}, pos_err(expr.pos, "cannot parse integer literal '%s'", n.tok.text)
			}
			return fmt.tprintf("(%d : %s)", val, lean_type_name(expected)), expected, ""

		case .Rune:
			ch, ok := parse_rune_byte(n.tok.text)
			if !ok {
				return "", Odin_Type{}, pos_err(expr.pos, "unsupported rune literal %s", n.tok.text)
			}
			t := expected.kind != .INVALID ? expected : Odin_Type{kind = .U8}
			return fmt.tprintf("(%d : %s)", ch, lean_type_name(t)), t, ""
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unsupported literal %s", n.tok.text)

	case ^ast.Unary_Expr:
		#partial switch n.op.kind {
		case .Not:
			inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, Odin_Type{kind = .BOOL})
			if err != "" {
				return "", Odin_Type{}, err
			}
			return fmt.tprintf("(!(%s))", inner), t, ""
		case .Sub:
			inner, t, err := translate_expr(ctx, pinfo, locals, n.expr, expected)
			if err != "" {
				return "", Odin_Type{}, err
			}
			return fmt.tprintf("(-(%s))", inner), t, ""
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unsupported unary operator '%s'", n.op.text)

	case ^ast.Binary_Expr:
		#partial switch n.op.kind {
		case .Cmp_And, .Cmp_Or:
			ls, _, lerr := translate_expr(ctx, pinfo, locals, n.left, Odin_Type{kind = .BOOL})
			if lerr != "" { return "", Odin_Type{}, lerr }
			rs, _, rerr := translate_expr(ctx, pinfo, locals, n.right, Odin_Type{kind = .BOOL})
			if rerr != "" { return "", Odin_Type{}, rerr }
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

		case .Add, .Sub, .Mul:
			t := expected
			if t.kind == .INVALID {
				inferred, ok := infer_expr_type(ctx, pinfo, locals, expr)
				if !ok {
					return "", Odin_Type{}, pos_err(expr.pos, "cannot infer arithmetic type")
				}
				t = inferred
			}
			ls, _, lerr := translate_expr(ctx, pinfo, locals, n.left, t)
			if lerr != "" { return "", Odin_Type{}, lerr }
			rs, _, rerr := translate_expr(ctx, pinfo, locals, n.right, t)
			if rerr != "" { return "", Odin_Type{}, rerr }
			op := ""
			#partial switch n.op.kind {
			case .Add: op = "+"
			case .Sub: op = "-"
			case .Mul: op = "*"
			}
			return fmt.tprintf("(%s %s %s)", ls, op, rs), t, ""
		}
		return "", Odin_Type{}, pos_err(expr.pos, "unsupported binary operator '%s'", n.op.text)

	case ^ast.Call_Expr:
		id, id_ok := ast.unparen_expr(n.expr).derived.(^ast.Ident)
		if !id_ok {
			return "", Odin_Type{}, pos_err(expr.pos, "unsupported indirect or qualified call")
		}
		callee_key := Sym_Key{pkg = pinfo.pkg, name = id.name}
		if err := resolve_proc(ctx, callee_key); err != "" {
			return "", Odin_Type{}, err
		}
		callee := ctx.procs[callee_key]
		if len(n.args) != len(callee.params) {
			return "", Odin_Type{}, pos_err(expr.pos, "wrong argument count in call to '%s'", id.name)
		}
		arg_strs := make([]string, len(n.args))
		for arg, i in n.args {
			as, _, aerr := translate_expr(ctx, pinfo, locals, arg, callee.params[i].type)
			if aerr != "" {
				return "", Odin_Type{}, aerr
			}
			arg_strs[i] = fmt.tprintf("(%s)", as)
		}
		joined := strings.join(arg_strs, " ")
		if joined != "" {
			return fmt.tprintf("(← %s %s)", callee.lean_name, joined), callee.ret_type, ""
		}
		return fmt.tprintf("(← %s)", callee.lean_name), callee.ret_type, ""
	}

	return "", Odin_Type{}, pos_err(expr.pos, "unsupported expression %T", expr.derived)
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
		case '\\': return '\\', true
		case '\'': return '\'', true
		case '0':  return 0, true
		}
	}
	return 0, false
}
