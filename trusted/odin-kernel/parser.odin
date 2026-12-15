package main

// Parser for the standard Lean 4 flat export format (ASCII lean4export v2/v3
// style and zero-copy LDX1 binary format). Fail-closed on unknown tags,
// truncated records, or out-of-range IDs.

import "core:fmt"
import "core:strconv"
import "core:strings"

Parser :: struct {
	env:       ^Env,
	names:     [dynamic]NameId,
	name_ok:   [dynamic]bool,
	levels:    [dynamic]LevelId,
	level_ok:  [dynamic]bool,
	exprs:     [dynamic]ExprId,
}

parser_new :: proc(env: ^Env, n_cap: int = 256, l_cap: int = 256, e_cap: int = 256) -> ^Parser {
	p := new(Parser)
	p.env = env
	reserve(&p.names, n_cap + 1)
	reserve(&p.name_ok, n_cap + 1)
	reserve(&p.levels, l_cap + 1)
	reserve(&p.level_ok, l_cap + 1)
	reserve(&p.exprs, e_cap + 1)
	append(&p.names, NAME_ANON)
	append(&p.name_ok, true)
	append(&p.levels, LEVEL_ZERO)
	append(&p.level_ok, true)
	append(&p.exprs, EXPR_NIL)
	return p
}

parser_destroy :: proc(p: ^Parser) {
	if p == nil { return }
	delete(p.names)
	delete(p.name_ok)
	delete(p.levels)
	delete(p.level_ok)
	delete(p.exprs)
	free(p)
}

parse_err :: proc(line_no: int, msg: string) -> string {
	return fmt.tprintf("parse error line %d: %s", line_no, msg)
}

set_name :: proc(p: ^Parser, id: int, nid: NameId) {
	for len(p.names) <= id {
		append(&p.names, NAME_ANON)
		append(&p.name_ok, false)
	}
	p.names[id] = nid
	p.name_ok[id] = true
}

set_level :: proc(p: ^Parser, id: int, lid: LevelId) {
	for len(p.levels) <= id {
		append(&p.levels, LEVEL_ZERO)
		append(&p.level_ok, false)
	}
	p.levels[id] = lid
	p.level_ok[id] = true
}

set_expr :: proc(p: ^Parser, id: int, eid: ExprId) {
	for len(p.exprs) <= id {
		append(&p.exprs, EXPR_NIL)
	}
	p.exprs[id] = eid
}

name_at :: #force_inline proc(p: ^Parser, id: int) -> (NameId, bool) {
	if id < 0 || id >= len(p.names) || !p.name_ok[id] { return NAME_ANON, false }
	return p.names[id], true
}

level_at :: #force_inline proc(p: ^Parser, id: int) -> (LevelId, bool) {
	if id < 0 || id >= len(p.levels) || !p.level_ok[id] { return LEVEL_ZERO, false }
	return p.levels[id], true
}

expr_at :: #force_inline proc(p: ^Parser, id: int) -> (ExprId, bool) {
	if id <= 0 || id >= len(p.exprs) { return EXPR_NIL, false }
	e := p.exprs[id]
	if e == EXPR_NIL { return EXPR_NIL, false }
	return e, true
}

parse_export :: proc(raw: []u8) -> (^Env, string) {
	if len(raw) >= 4 && raw[0] == 'L' && raw[1] == 'D' && raw[2] == 'X' && raw[3] == '1' {
		return parse_export_bin(raw)
	}
	return parse_export_text(raw)
}

// ---------- Binary LDX1 Parser ----------

Bin_Reader :: struct {
	data: []u8,
	pos:  int,
}

bin_rem :: #force_inline proc(r: ^Bin_Reader) -> int {
	return len(r.data) - r.pos
}

bin_u8 :: proc(r: ^Bin_Reader) -> (u8, bool) {
	if r.pos + 1 > len(r.data) { return 0, false }
	v := r.data[r.pos]
	r.pos += 1
	return v, true
}

bin_u16 :: proc(r: ^Bin_Reader) -> (u16, bool) {
	if r.pos + 2 > len(r.data) { return 0, false }
	p := r.pos
	v := u16(r.data[p]) | (u16(r.data[p + 1]) << 8)
	r.pos = p + 2
	return v, true
}

bin_u32 :: proc(r: ^Bin_Reader) -> (u32, bool) {
	if r.pos + 4 > len(r.data) { return 0, false }
	p := r.pos
	v := u32(r.data[p]) | (u32(r.data[p + 1]) << 8) | (u32(r.data[p + 2]) << 16) | (u32(r.data[p + 3]) << 24)
	r.pos = p + 4
	return v, true
}

bin_u64 :: proc(r: ^Bin_Reader) -> (u64, bool) {
	lo, ok1 := bin_u32(r)
	hi, ok2 := bin_u32(r)
	if !ok1 || !ok2 { return 0, false }
	return u64(lo) | (u64(hi) << 32), true
}

bin_bytes :: proc(r: ^Bin_Reader, n: int) -> (string, bool) {
	if n < 0 || r.pos + n > len(r.data) { return "", false }
	s := string(r.data[r.pos : r.pos + n])
	r.pos += n
	return s, true
}

bin_ups :: proc(r: ^Bin_Reader, p: ^Parser, count: u16) -> ([]NameId, string) {
	if count == 0 { return nil, "" }
	out := make([]NameId, int(count))
	for i in 0 ..< int(count) {
		uid, ok := bin_u32(r)
		if !ok { delete(out); return nil, "LDX1 truncated uparam" }
		nm, nok := name_at(p, int(uid))
		if !nok { delete(out); return nil, fmt.tprintf("LDX1 unknown uparam name id %d", uid) }
		out[i] = nm
	}
	return out, ""
}

parse_export_bin :: proc(raw: []u8) -> (^Env, string) {
	if len(raw) < 20 { return nil, "LDX1 truncated header" }
	r := Bin_Reader{data = raw, pos = 4}
	num_names, _ := bin_u32(&r)
	num_levels, _ := bin_u32(&r)
	num_exprs, _ := bin_u32(&r)
	num_decls, _ := bin_u32(&r)

	est_exprs := min(num_exprs, u32(len(raw) / 5) + 128)
	ht_cap: u32 = 1024
	for ht_cap < (1 << 26) && u64(est_exprs) * 10 >= u64(ht_cap) * 6 {
		ht_cap <<= 1
	}
	env := env_init(ht_cap, int(est_exprs) + 128)
	register_builtins(env)
	p := parser_new(env, int(num_names), int(num_levels), int(num_exprs))
	defer parser_destroy(p)

	// 1. Names
	for i in 1 ..= int(num_names) {
		tag, ok := bin_u8(&r)
		if !ok { return nil, "LDX1 truncated name entry" }
		pid, pok := bin_u32(&r)
		if !pok { return nil, "LDX1 truncated name parent" }
		pname, pnok := name_at(p, int(pid))
		if !pnok { return nil, fmt.tprintf("LDX1 unknown name parent %d", pid) }
		switch tag {
		case 0: // #NS
			slen, lok := bin_u16(&r)
			if !lok { return nil, "LDX1 truncated #NS len" }
			part, bok := bin_bytes(&r, int(slen))
			if !bok { return nil, "LDX1 truncated #NS bytes" }
			set_name(p, i, env_intern_name_child(env, pname, part))
		case 1: // #NI
			idx, iok := bin_u64(&r)
			if !iok { return nil, "LDX1 truncated #NI index" }
			set_name(p, i, env_intern_name_child(env, pname, fmt.tprintf("%d", idx)))
		case:
			return nil, fmt.tprintf("LDX1 unknown name tag %d", tag)
		}
	}

	// 2. Levels
	for i in 1 ..= int(num_levels) {
		tag, ok := bin_u8(&r)
		if !ok { return nil, "LDX1 truncated level entry" }
		switch tag {
		case 0: // #US
			aid, aok := bin_u32(&r)
			if !aok { return nil, "LDX1 truncated #US" }
			la, lok := level_at(p, int(aid))
			if !lok { return nil, fmt.tprintf("LDX1 #US unknown level %d", aid) }
			set_level(p, i, base_level_succ(env, la))
		case 1: // #UM
			aid, aok := bin_u32(&r)
			bid, bok := bin_u32(&r)
			if !aok || !bok { return nil, "LDX1 truncated #UM" }
			la, laok := level_at(p, int(aid))
			lb, lbok := level_at(p, int(bid))
			if !laok || !lbok { return nil, "LDX1 #UM unknown level" }
			set_level(p, i, base_level_max(env, la, lb))
		case 2: // #UIM
			aid, aok := bin_u32(&r)
			bid, bok := bin_u32(&r)
			if !aok || !bok { return nil, "LDX1 truncated #UIM" }
			la, laok := level_at(p, int(aid))
			lb, lbok := level_at(p, int(bid))
			if !laok || !lbok { return nil, "LDX1 #UIM unknown level" }
			set_level(p, i, base_level_imax(env, la, lb))
		case 3: // #UP
			nid, nok := bin_u32(&r)
			if !nok { return nil, "LDX1 truncated #UP" }
			nm, nmok := name_at(p, int(nid))
			if !nmok { return nil, fmt.tprintf("LDX1 #UP unknown name %d", nid) }
			set_level(p, i, base_level_param(env, nm))
		case:
			return nil, fmt.tprintf("LDX1 unknown level tag %d", tag)
		}
	}

	// 3. Exprs
	lbuf: [32]LevelId
	for i in 1 ..= int(num_exprs) {
		tag, ok := bin_u8(&r)
		if !ok { return nil, "LDX1 truncated expr entry" }
		switch tag {
		case 0: // #EV
			idx, iok := bin_u32(&r)
			if !iok { return nil, "LDX1 truncated #EV" }
			set_expr(p, i, base_mk_bvar(env, idx))
		case 1: // #ES
			lid, lok := bin_u32(&r)
			if !lok { return nil, "LDX1 truncated #ES" }
			lv, lvok := level_at(p, int(lid))
			if !lvok { return nil, fmt.tprintf("LDX1 #ES unknown level %d", lid) }
			set_expr(p, i, base_mk_sort(env, lv))
		case 2: // #EC
			nid, nok := bin_u32(&r)
			nlvls, lok := bin_u16(&r)
			if !nok || !lok { return nil, "LDX1 truncated #EC" }
			nm, nmok := name_at(p, int(nid))
			if !nmok { return nil, fmt.tprintf("LDX1 #EC unknown name %d", nid) }
			lvls := int(nlvls) <= len(lbuf) ? lbuf[:int(nlvls)] : make([]LevelId, int(nlvls), context.temp_allocator)
			for j in 0 ..< int(nlvls) {
				lid, l2ok := bin_u32(&r)
				if !l2ok { return nil, "LDX1 truncated #EC level" }
				lv, lvok := level_at(p, int(lid))
				if !lvok { return nil, fmt.tprintf("LDX1 #EC unknown level %d", lid) }
				lvls[j] = lv
			}
			set_expr(p, i, base_mk_const(env, nm, lvls))
		case 3: // #EA
			fid, fok := bin_u32(&r)
			aid, aok := bin_u32(&r)
			if !fok || !aok { return nil, "LDX1 truncated #EA" }
			fe, feok := expr_at(p, int(fid))
			ae, aeok := expr_at(p, int(aid))
			if !feok || !aeok { return nil, "LDX1 #EA unknown expr" }
			set_expr(p, i, base_mk_app(env, fe, ae))
		case 4, 5: // #EL, #EP
			info, iok := bin_u8(&r)
			nid, nok := bin_u32(&r)
			did, dok := bin_u32(&r)
			bid, bok := bin_u32(&r)
			if !iok || !nok || !dok || !bok { return nil, "LDX1 truncated #EL/#EP" }
			nm, nmok := name_at(p, int(nid))
			de, deok := expr_at(p, int(did))
			be, beok := expr_at(p, int(bid))
			if !nmok || !deok || !beok { return nil, "LDX1 #EL/#EP unknown name/expr" }
			if tag == 4 {
				set_expr(p, i, base_mk_lam(env, nm, de, be, info))
			} else {
				set_expr(p, i, base_mk_forall(env, nm, de, be, info))
			}
		case 6: // #EZ
			nid, nok := bin_u32(&r)
			tid, tok := bin_u32(&r)
			vid, vok := bin_u32(&r)
			bid, bok := bin_u32(&r)
			if !nok || !tok || !vok || !bok { return nil, "LDX1 truncated #EZ" }
			nm, nmok := name_at(p, int(nid))
			te, teok := expr_at(p, int(tid))
			ve, veok := expr_at(p, int(vid))
			be, beok := expr_at(p, int(bid))
			if !nmok || !teok || !veok || !beok { return nil, "LDX1 #EZ unknown name/expr" }
			set_expr(p, i, base_mk_let(env, nm, te, ve, be))
		case 7: // #EJ
			nid, nok := bin_u32(&r)
			pidx, iok := bin_u32(&r)
			eid, eok := bin_u32(&r)
			if !nok || !iok || !eok { return nil, "LDX1 truncated #EJ" }
			nm, nmok := name_at(p, int(nid))
			se, seok := expr_at(p, int(eid))
			if !nmok || !seok { return nil, "LDX1 #EJ unknown name/expr" }
			set_expr(p, i, base_mk_proj(env, nm, pidx, se))
		case 8: // #ELN
			val, vok := bin_u64(&r)
			if !vok { return nil, "LDX1 truncated #ELN" }
			set_expr(p, i, base_mk_litnat(env, val))
		case 10: // #ELN BigNat (u16 nlimbs + u64[nlimbs] LE)
			nlimbs, lok := bin_u16(&r)
			if !lok || nlimbs == 0 { return nil, "LDX1 invalid #ELN BigNat limb count" }
			lbuf_big: [32]u64
			limbs := int(nlimbs) <= len(lbuf_big) ? lbuf_big[:int(nlimbs)] : make([]u64, int(nlimbs), context.temp_allocator)
			for j in 0 ..< int(nlimbs) {
				lv, lvok := bin_u64(&r)
				if !lvok { return nil, "LDX1 truncated #ELN BigNat limb" }
				limbs[j] = lv
			}
			set_expr(p, i, base_mk_litnat_limbs(env, limbs))
		case 9: // #ELS
			slen, lok := bin_u32(&r)
			if !lok { return nil, "LDX1 truncated #ELS len" }
			s, sok := bin_bytes(&r, int(slen))
			if !sok { return nil, "LDX1 truncated #ELS bytes" }
			set_expr(p, i, base_mk_litstr(env, s))
		case:
			return nil, fmt.tprintf("LDX1 unknown expr tag %d", tag)
		}
	}

	// 4. Decls
	for _ in 0 ..< int(num_decls) {
		tag, ok := bin_u8(&r)
		if !ok { return nil, "LDX1 truncated decl entry" }
		switch tag {
		case 0: // #QUOT
			register_quot(env)
		case 1: // #AX
			nid, ok1 := bin_u32(&r)
			tid, ok2 := bin_u32(&r)
			nups, ok3 := bin_u16(&r)
			if !ok1 || !ok2 || !ok3 { return nil, "LDX1 truncated #AX" }
			nm, nok := name_at(p, int(nid))
			ty, tok := expr_at(p, int(tid))
			if !nok || !tok { return nil, "LDX1 #AX unknown name/type" }
			ups, uerr := bin_ups(&r, p, nups)
			if uerr != "" { return nil, uerr }
			if perr := env_put_checked(env, mk_decl_id(.Axiom, nm, ty, EXPR_NIL, ups)); perr != "" { return nil, perr }
		case 2: // #DEF
			nid, ok1 := bin_u32(&r)
			tid, ok2 := bin_u32(&r)
			vid, ok3 := bin_u32(&r)
			hint, ok4 := bin_u32(&r)
			nups, ok5 := bin_u16(&r)
			if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 { return nil, "LDX1 truncated #DEF" }
			nm, nok := name_at(p, int(nid))
			ty, tok := expr_at(p, int(tid))
			val, vok := expr_at(p, int(vid))
			if !nok || !tok || !vok { return nil, "LDX1 #DEF unknown name/type/val" }
			ups, uerr := bin_ups(&r, p, nups)
			if uerr != "" { return nil, uerr }
			d := mk_decl_id(.Def, nm, ty, val, ups)
			d.hint_height = hint
			if perr := env_put_checked(env, d); perr != "" { return nil, perr }
		case 3: // #THM
			nid, ok1 := bin_u32(&r)
			tid, ok2 := bin_u32(&r)
			vid, ok3 := bin_u32(&r)
			nups, ok4 := bin_u16(&r)
			if !ok1 || !ok2 || !ok3 || !ok4 { return nil, "LDX1 truncated #THM" }
			nm, nok := name_at(p, int(nid))
			ty, tok := expr_at(p, int(tid))
			val, vok := expr_at(p, int(vid))
			if !nok || !tok || !vok { return nil, "LDX1 #THM unknown name/type/val" }
			ups, uerr := bin_ups(&r, p, nups)
			if uerr != "" { return nil, uerr }
			if perr := env_put_checked(env, mk_decl_id(.Theorem, nm, ty, val, ups)); perr != "" { return nil, perr }
		case 4: // #IND
			nid, ok1 := bin_u32(&r)
			tid, ok2 := bin_u32(&r)
			nparams, ok3 := bin_u32(&r)
			nindices, ok4 := bin_u32(&r)
			nctors, ok5 := bin_u16(&r)
			if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 { return nil, "LDX1 truncated #IND" }
			nm, nok := name_at(p, int(nid))
			ty, tok := expr_at(p, int(tid))
			if !nok || !tok { return nil, "LDX1 #IND unknown name/type" }
			ctors := make([]NameId, int(nctors))
			for j in 0 ..< int(nctors) {
				cid, cok := bin_u32(&r)
				if !cok { return nil, "LDX1 truncated #IND ctor" }
				cn, cnok := name_at(p, int(cid))
				if !cnok { return nil, "LDX1 #IND unknown ctor" }
				ctors[j] = cn
			}
			nups, uok := bin_u16(&r)
			if !uok { return nil, "LDX1 truncated #IND uparams" }
			ups, uerr := bin_ups(&r, p, nups)
			if uerr != "" { return nil, uerr }
			d := mk_decl_id(.Inductive, nm, ty, EXPR_NIL, ups)
			d.num_params = nparams; d.num_indices = nindices; d.ctor_ids = ctors
			if perr := env_put_checked(env, d); perr != "" { return nil, perr }
		case 5: // #CTOR
			nid, ok1 := bin_u32(&r)
			ind_id, ok2 := bin_u32(&r)
			cidx, ok3 := bin_u32(&r)
			nparams, ok4 := bin_u32(&r)
			nfields, ok5 := bin_u32(&r)
			tid, ok6 := bin_u32(&r)
			nups, ok7 := bin_u16(&r)
			if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 || !ok6 || !ok7 { return nil, "LDX1 truncated #CTOR" }
			nm, nok := name_at(p, int(nid))
			inm, inok := name_at(p, int(ind_id))
			ty, tok := expr_at(p, int(tid))
			if !nok || !inok || !tok { return nil, "LDX1 #CTOR unknown name/ind/type" }
			ups, uerr := bin_ups(&r, p, nups)
			if uerr != "" { return nil, uerr }
			_ = nparams
			d := mk_decl_id(.Ctor, nm, ty, EXPR_NIL, ups)
			d.ind_id = inm; d.ctor_idx = cidx; d.num_fields = nfields
			if perr := env_put_checked(env, d); perr != "" { return nil, perr }
		case 6: // #REC
			nid, ok1 := bin_u32(&r)
			ind_id, ok2 := bin_u32(&r)
			nparams, ok3 := bin_u32(&r)
			nindices, ok4 := bin_u32(&r)
			nmotives, ok5 := bin_u32(&r)
			nminors, ok6 := bin_u32(&r)
			kflag, ok7 := bin_u8(&r)
			tid, ok8 := bin_u32(&r)
			nrules, ok9 := bin_u16(&r)
			if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 || !ok6 || !ok7 || !ok8 || !ok9 { return nil, "LDX1 truncated #REC" }
			nm, nok := name_at(p, int(nid))
			inm, inok := name_at(p, int(ind_id))
			ty, tok := expr_at(p, int(tid))
			if !nok || !inok || !tok { return nil, "LDX1 #REC unknown name/ind/type" }
			rules := make([]Rec_Rule, int(nrules))
			for j in 0 ..< int(nrules) {
				cid, r1 := bin_u32(&r)
				nf, r2 := bin_u32(&r)
				rid, r3 := bin_u32(&r)
				if !r1 || !r2 || !r3 { return nil, "LDX1 truncated #REC rule" }
				cn, cnok := name_at(p, int(cid))
				re, reok := expr_at(p, int(rid))
				if !cnok || !reok { return nil, "LDX1 #REC unknown rule ctor/rhs" }
				rules[j] = Rec_Rule{ctor_id = cn, nfields = nf, rhs = re}
			}
			nups, uok := bin_u16(&r)
			if !uok { return nil, "LDX1 truncated #REC uparams" }
			ups, uerr := bin_ups(&r, p, nups)
			if uerr != "" { return nil, uerr }
			d := mk_decl_id(.Recursor, nm, ty, EXPR_NIL, ups)
			d.rec_ind_id = inm; d.num_params = nparams; d.num_indices = nindices
			d.num_motives = nmotives; d.num_minors = nminors; d.k_flag = kflag != 0
			d.rules = rules
			if perr := env_put_checked(env, d); perr != "" { return nil, perr }
		case:
			return nil, fmt.tprintf("LDX1 unknown decl tag %d", tag)
		}
	}

	if bin_rem(&r) != 0 {
		return nil, fmt.tprintf("LDX1 trailing %d byte(s)", bin_rem(&r))
	}
	env_finalize(env)
	return env, ""
}

// ---------- Fast Single-Pass ASCII Parser ----------

is_ws :: #force_inline proc(c: u8) -> bool {
	return c == ' ' || c == '\t' || c == '\r'
}

parse_int_tok :: proc(s: string) -> (int, bool) {
	if len(s) == 0 { return 0, false }
	val := 0
	for i in 0 ..< len(s) {
		c := s[i]
		if c < '0' || c > '9' { return 0, false }
		val = val * 10 + int(c - '0')
	}
	return val, true
}

parse_u64_tok :: proc(s: string) -> (u64, bool) {
	if len(s) == 0 { return 0, false }
	return strconv.parse_u64_of_base(s, 10)
}

parse_decimal_limbs :: proc(s: string) -> ([]u64, bool) {
	if len(s) == 0 { return nil, false }
	for i in 0 ..< len(s) {
		if s[i] < '0' || s[i] > '9' { return nil, false }
	}
	limbs: [dynamic]u64
	limbs.allocator = context.temp_allocator
	append(&limbs, 0)
	for i in 0 ..< len(s) {
		carry := u128(s[i] - '0')
		for j in 0 ..< len(limbs) {
			prod := u128(limbs[j]) * 10 + carry
			limbs[j] = u64(prod & 0xFFFF_FFFF_FFFF_FFFF)
			carry = prod >> 64
		}
		if carry > 0 { append(&limbs, u64(carry)) }
	}
	return limbs[:], true
}

split_semi :: proc(tokens: []string) -> [dynamic][]string {
	segments: [dynamic][]string
	segments.allocator = context.temp_allocator
	start := 0
	for t, i in tokens {
		if t == ";" {
			append(&segments, tokens[start:i])
			start = i + 1
		}
	}
	append(&segments, tokens[start:])
	return segments
}

uparam_names :: proc(p: ^Parser, tokens: []string, line_no: int) -> ([]NameId, string) {
	if len(tokens) == 0 { return nil, "" }
	out := make([]NameId, len(tokens))
	for t, i in tokens {
		id, ok := parse_int_tok(t)
		if !ok { delete(out); return nil, parse_err(line_no, fmt.tprintf("bad uparam name id '%s'", t)) }
		nm, nok := name_at(p, id)
		if !nok { delete(out); return nil, parse_err(line_no, fmt.tprintf("unknown uparam name id %d", id)) }
		out[i] = nm
	}
	return out, ""
}

is_decl_tag_start :: proc(s: string) -> bool {
	tags := []string{"#AX", "#DEF", "#THM", "#QUOT", "#IND", "#CTOR", "#REC", "#HINT"}
	for t in tags {
		if strings.has_prefix(s, t) { return true }
	}
	return false
}

is_table_line :: proc(s: string) -> bool {
	if len(s) == 0 { return false }
	return s[0] >= '0' && s[0] <= '9'
}

need_toks :: proc(toks: []string, n: int, line_no: int, what: string) -> string {
	if len(toks) < n {
		return parse_err(line_no, fmt.tprintf("%s needs at least %d tokens, got %d", what, n, len(toks)))
	}
	return ""
}

parse_export_text :: proc(raw: []u8) -> (^Env, string) {
	env := env_init()
	register_builtins(env)
	p := parser_new(env, 1024, 1024, 4096)
	defer parser_destroy(p)

	toks: [dynamic]string
	defer delete(toks)

	n := len(raw)
	pos := 0
	line_no := 0
	for pos < n {
		line_start := pos
		for pos < n && raw[pos] != '\n' { pos += 1 }
		line_end := pos
		if pos < n && raw[pos] == '\n' { pos += 1 }
		line_no += 1

		for line_start < line_end && is_ws(raw[line_start]) { line_start += 1 }
		for line_end > line_start && is_ws(raw[line_end - 1]) { line_end -= 1 }
		if line_start >= line_end { continue }

		trimmed := string(raw[line_start:line_end])
		if trimmed[0] == '#' && !is_decl_tag_start(trimmed) && !is_table_line(trimmed) {
			// extract first word
			fw_end := line_start
			for fw_end < line_end && !is_ws(raw[fw_end]) { fw_end += 1 }
			return nil, parse_err(line_no, fmt.tprintf("unknown directive '%s'", string(raw[line_start:fw_end])))
		}

		clear(&toks)
		tp := line_start
		for tp < line_end {
			for tp < line_end && is_ws(raw[tp]) { tp += 1 }
			if tp >= line_end { break }
			ts := tp
			for tp < line_end && !is_ws(raw[tp]) { tp += 1 }
			append(&toks, string(raw[ts:tp]))
		}
		if len(toks) == 0 { continue }

		if toks[0][0] == '#' {
			if err := parse_decl_line(p, toks[:], line_no); err != "" {
				return nil, err
			}
		} else {
			if err := parse_table_line(p, toks[:], line_no); err != "" {
				return nil, err
			}
		}
	}
	env_finalize(env)
	return env, ""
}

parse_table_line :: proc(p: ^Parser, toks: []string, line_no: int) -> string {
	if err := need_toks(toks, 2, line_no, "table line"); err != "" { return err }
	id, ok := parse_int_tok(toks[0])
	if !ok || id < 0 { return parse_err(line_no, fmt.tprintf("bad id '%s'", toks[0])) }
	tag := toks[1]
	switch tag {
	case "#NS":
		if err := need_toks(toks, 4, line_no, "#NS"); err != "" { return err }
		parent, pok := parse_int_tok(toks[2])
		if !pok { return parse_err(line_no, "bad #NS parent") }
		pname, nok := name_at(p, parent)
		if !nok { return parse_err(line_no, fmt.tprintf("#NS unknown parent %d", parent)) }
		set_name(p, id, env_intern_name_child(p.env, pname, toks[3]))
	case "#NI":
		if err := need_toks(toks, 4, line_no, "#NI"); err != "" { return err }
		parent, pok := parse_int_tok(toks[2])
		if !pok { return parse_err(line_no, "bad #NI parent") }
		pname, nok := name_at(p, parent)
		if !nok { return parse_err(line_no, fmt.tprintf("#NI unknown parent %d", parent)) }
		set_name(p, id, env_intern_name_child(p.env, pname, toks[3]))
	case "#US":
		if err := need_toks(toks, 3, line_no, "#US"); err != "" { return err }
		inner, iok := parse_int_tok(toks[2])
		if !iok { return parse_err(line_no, "bad #US operand") }
		l, lok := level_at(p, inner)
		if !lok { return parse_err(line_no, fmt.tprintf("#US unknown level %d", inner)) }
		set_level(p, id, base_level_succ(p.env, l))
	case "#UM":
		if err := need_toks(toks, 4, line_no, "#UM"); err != "" { return err }
		a_id, aok := parse_int_tok(toks[2]); b_id, bok := parse_int_tok(toks[3])
		if !aok || !bok { return parse_err(line_no, "bad #UM operand") }
		la, laok := level_at(p, a_id); lb, lbok := level_at(p, b_id)
		if !laok || !lbok { return parse_err(line_no, "#UM unknown level") }
		set_level(p, id, base_level_max(p.env, la, lb))
	case "#UIM":
		if err := need_toks(toks, 4, line_no, "#UIM"); err != "" { return err }
		a_id, aok := parse_int_tok(toks[2]); b_id, bok := parse_int_tok(toks[3])
		if !aok || !bok { return parse_err(line_no, "bad #UIM operand") }
		la, laok := level_at(p, a_id); lb, lbok := level_at(p, b_id)
		if !laok || !lbok { return parse_err(line_no, "#UIM unknown level") }
		set_level(p, id, base_level_imax(p.env, la, lb))
	case "#UP":
		if err := need_toks(toks, 3, line_no, "#UP"); err != "" { return err }
		nid, nokk := parse_int_tok(toks[2])
		if !nokk { return parse_err(line_no, "bad #UP operand") }
		if nid == 0 {
			set_level(p, id, LEVEL_ZERO)
		} else {
			nm, nmok := name_at(p, nid)
			if !nmok { return parse_err(line_no, fmt.tprintf("#UP unknown name %d", nid)) }
			set_level(p, id, base_level_param(p.env, nm))
		}
	case "#EV":
		if err := need_toks(toks, 3, line_no, "#EV"); err != "" { return err }
		idx, iok := parse_int_tok(toks[2])
		if !iok || idx < 0 { return parse_err(line_no, "bad #EV index") }
		set_expr(p, id, base_mk_bvar(p.env, u32(idx)))
	case "#ES":
		if err := need_toks(toks, 3, line_no, "#ES"); err != "" { return err }
		lid, lokk := parse_int_tok(toks[2])
		if !lokk { return parse_err(line_no, "bad #ES operand") }
		l, lok := level_at(p, lid)
		if !lok { return parse_err(line_no, fmt.tprintf("#ES unknown level %d", lid)) }
		set_expr(p, id, base_mk_sort(p.env, l))
	case "#EC":
		if err := need_toks(toks, 3, line_no, "#EC"); err != "" { return err }
		nid, nokk := parse_int_tok(toks[2])
		if !nokk { return parse_err(line_no, "bad #EC name") }
		nm, nmok := name_at(p, nid)
		if !nmok { return parse_err(line_no, fmt.tprintf("#EC unknown name %d", nid)) }
		lbuf: [16]LevelId
		nlvls := len(toks) - 3
		lvls := nlvls <= len(lbuf) ? lbuf[:nlvls] : make([]LevelId, nlvls, context.temp_allocator)
		for t, j in toks[3:] {
			lid, lokk := parse_int_tok(t)
			if !lokk { return parse_err(line_no, fmt.tprintf("bad #EC level '%s'", t)) }
			l, lok := level_at(p, lid)
			if !lok { return parse_err(line_no, fmt.tprintf("#EC unknown level %d", lid)) }
			lvls[j] = l
		}
		set_expr(p, id, base_mk_const(p.env, nm, lvls))
	case "#EA":
		if err := need_toks(toks, 4, line_no, "#EA"); err != "" { return err }
		fid, fok := parse_int_tok(toks[2]); aid, aok := parse_int_tok(toks[3])
		if !fok || !aok { return parse_err(line_no, "bad #EA operand") }
		fn_e, fnok := expr_at(p, fid); arg_e, argok := expr_at(p, aid)
		if !fnok || !argok { return parse_err(line_no, "#EA unknown expr") }
		set_expr(p, id, base_mk_app(p.env, fn_e, arg_e))
	case "#EL", "#EP":
		if err := need_toks(toks, 6, line_no, tag); err != "" { return err }
		info, iok := parse_int_tok(toks[2])
		nid, nokk := parse_int_tok(toks[3])
		did, dok := parse_int_tok(toks[4]); bid, bok := parse_int_tok(toks[5])
		if !iok || !nokk || !dok || !bok { return parse_err(line_no, fmt.tprintf("bad %s operand", tag)) }
		nm, nmok := name_at(p, nid)
		dom_e, domok := expr_at(p, did); body_e, bodyok := expr_at(p, bid)
		if !nmok || !domok || !bodyok { return parse_err(line_no, fmt.tprintf("%s unknown name/expr", tag)) }
		if tag == "#EL" {
			set_expr(p, id, base_mk_lam(p.env, nm, dom_e, body_e, u8(info)))
		} else {
			set_expr(p, id, base_mk_forall(p.env, nm, dom_e, body_e, u8(info)))
		}
	case "#EZ":
		if err := need_toks(toks, 6, line_no, "#EZ"); err != "" { return err }
		nid, nokk := parse_int_tok(toks[2])
		tid, tok2 := parse_int_tok(toks[3]); vid, vok := parse_int_tok(toks[4]); bid, bok := parse_int_tok(toks[5])
		if !nokk || !tok2 || !vok || !bok { return parse_err(line_no, "bad #EZ operand") }
		nm, nmok := name_at(p, nid)
		ty_e, tyok := expr_at(p, tid); val_e, valok := expr_at(p, vid); body_e, bodyok := expr_at(p, bid)
		if !nmok || !tyok || !valok || !bodyok { return parse_err(line_no, "#EZ unknown name/expr") }
		set_expr(p, id, base_mk_let(p.env, nm, ty_e, val_e, body_e))
	case "#EJ":
		if err := need_toks(toks, 5, line_no, "#EJ"); err != "" { return err }
		nid, nokk := parse_int_tok(toks[2])
		idx, iok := parse_int_tok(toks[3]); eid, eok := parse_int_tok(toks[4])
		if !nokk || !iok || !eok || idx < 0 { return parse_err(line_no, "bad #EJ operand") }
		nm, nmok := name_at(p, nid)
		se, sok := expr_at(p, eid)
		if !nmok || !sok { return parse_err(line_no, "#EJ unknown name/expr") }
		set_expr(p, id, base_mk_proj(p.env, nm, u32(idx), se))
	case "#ELN":
		if err := need_toks(toks, 3, line_no, "#ELN"); err != "" { return err }
		if n, nokk := parse_u64_tok(toks[2]); nokk {
			set_expr(p, id, base_mk_litnat(p.env, n))
		} else {
			limbs, dok := parse_decimal_limbs(toks[2])
			if !dok { return parse_err(line_no, fmt.tprintf("bad #ELN literal '%s'", toks[2])) }
			set_expr(p, id, base_mk_litnat_limbs(p.env, limbs))
		}
	case "#ELS":
		if err := need_toks(toks, 2, line_no, "#ELS"); err != "" { return err }
		hexs := ""
		if len(toks) > 2 { hexs = toks[2] }
		if len(hexs) % 2 != 0 { return parse_err(line_no, "bad #ELS hex: odd length") }
		raw := make([]u8, len(hexs) / 2, context.temp_allocator)
		for i in 0 ..< len(raw) {
			v, vok := strconv.parse_u64_of_base(hexs[2 * i:2 * i + 2], 16)
			if !vok { return parse_err(line_no, fmt.tprintf("bad #ELS hex byte %d", i)) }
			raw[i] = u8(v)
		}
		set_expr(p, id, base_mk_litstr(p.env, string(raw)))
	case:
		return parse_err(line_no, fmt.tprintf("unknown table tag '%s'", tag))
	}
	return ""
}

decl_name_at :: proc(p: ^Parser, tok: string, line_no: int) -> (NameId, string) {
	id, ok := parse_int_tok(tok)
	if !ok { return NAME_ANON, parse_err(line_no, fmt.tprintf("bad name id '%s'", tok)) }
	nm, nok := name_at(p, id)
	if !nok { return NAME_ANON, parse_err(line_no, fmt.tprintf("unknown name id %d", id)) }
	return nm, ""
}

decl_expr_at :: proc(p: ^Parser, tok: string, line_no: int) -> (ExprId, string) {
	id, ok := parse_int_tok(tok)
	if !ok { return EXPR_NIL, parse_err(line_no, fmt.tprintf("bad expr id '%s'", tok)) }
	e, eok := expr_at(p, id)
	if !eok { return EXPR_NIL, parse_err(line_no, fmt.tprintf("unknown expr id %d", id)) }
	return e, ""
}

parse_decl_line :: proc(p: ^Parser, toks: []string, line_no: int) -> string {
	tag := toks[0]
	switch tag {
	case "#HINT":
		return ""
	case "#QUOT":
		register_quot(p.env)
		return ""
	case "#AX":
		if err := need_toks(toks, 3, line_no, "#AX"); err != "" { return err }
		nm, e1 := decl_name_at(p, toks[1], line_no)
		if e1 != "" { return e1 }
		ty, e2 := decl_expr_at(p, toks[2], line_no)
		if e2 != "" { return e2 }
		ups, e3 := uparam_names(p, toks[3:], line_no)
		if e3 != "" { return e3 }
		return env_put_checked(p.env, mk_decl_id(.Axiom, nm, ty, EXPR_NIL, ups))
	case "#DEF", "#THM":
		if err := need_toks(toks, 4, line_no, tag); err != "" { return err }
		nm, e1 := decl_name_at(p, toks[1], line_no)
		if e1 != "" { return e1 }
		ty, e2 := decl_expr_at(p, toks[2], line_no)
		if e2 != "" { return e2 }
		val, e3 := decl_expr_at(p, toks[3], line_no)
		if e3 != "" { return e3 }
		rest_start := 4
		hint: u32 = 0
		if tag == "#DEF" {
			if err := need_toks(toks, 5, line_no, "#DEF"); err != "" { return err }
			hv, hok := parse_u64_tok(toks[4])
			if !hok {
				hv2, hok2 := strconv.parse_u64_maybe_prefixed(toks[4])
				if !hok2 {
					return parse_err(line_no, fmt.tprintf("bad #DEF hint '%s'", toks[4]))
				}
				hint = u32(hv2)
			} else {
				hint = u32(hv)
			}
			rest_start = 5
		}
		ups, e4 := uparam_names(p, toks[rest_start:], line_no)
		if e4 != "" { return e4 }
		kind := Decl_Kind.Def
		if tag == "#THM" { kind = .Theorem }
		d := mk_decl_id(kind, nm, ty, val, ups)
		d.hint_height = hint
		return env_put_checked(p.env, d)
	case "#IND":
		segs := split_semi(toks)
		head := segs[0]
		if err := need_toks(head, 6, line_no, "#IND"); err != "" { return err }
		nm, e1 := decl_name_at(p, head[1], line_no)
		if e1 != "" { return e1 }
		ty, e2 := decl_expr_at(p, head[2], line_no)
		if e2 != "" { return e2 }
		nparams, ok1 := parse_int_tok(head[3])
		nindices, ok2 := parse_int_tok(head[4])
		nctors, ok3 := parse_int_tok(head[5])
		if !ok1 || !ok2 || !ok3 || nparams < 0 || nindices < 0 || nctors < 0 {
			return parse_err(line_no, "#IND bad counts")
		}
		if len(head) < 6 + nctors {
			return parse_err(line_no, fmt.tprintf("#IND %s: expected %d ctor names", env_name_str(p.env, nm), nctors))
		}
		ctors := make([]NameId, nctors)
		for i in 0 ..< nctors {
			cn, ec := decl_name_at(p, head[6 + i], line_no)
			if ec != "" { delete(ctors); return ec }
			ctors[i] = cn
		}
		ups: []NameId
		if len(segs) > 1 {
			u2, e3 := uparam_names(p, segs[1], line_no)
			if e3 != "" { delete(ctors); return e3 }
			ups = u2
		} else if len(head) > 6 + nctors {
			u2, e3 := uparam_names(p, head[6 + nctors:], line_no)
			if e3 != "" { delete(ctors); return e3 }
			ups = u2
		}
		d := mk_decl_id(.Inductive, nm, ty, EXPR_NIL, ups)
		d.num_params = u32(nparams); d.num_indices = u32(nindices); d.ctor_ids = ctors
		return env_put_checked(p.env, d)
	case "#CTOR":
		if err := need_toks(toks, 7, line_no, "#CTOR"); err != "" { return err }
		nm, e1 := decl_name_at(p, toks[1], line_no)
		if e1 != "" { return e1 }
		ind_nm, e2 := decl_name_at(p, toks[2], line_no)
		if e2 != "" { return e2 }
		cidx, ok1 := parse_int_tok(toks[3])
		nparams, ok2 := parse_int_tok(toks[4])
		nfields, ok3 := parse_int_tok(toks[5])
		if !ok1 || !ok2 || !ok3 || cidx < 0 || nparams < 0 || nfields < 0 {
			return parse_err(line_no, "#CTOR bad counts")
		}
		ty, e4 := decl_expr_at(p, toks[6], line_no)
		if e4 != "" { return e4 }
		ups, e5 := uparam_names(p, toks[7:], line_no)
		if e5 != "" { return e5 }
		_ = nparams
		d := mk_decl_id(.Ctor, nm, ty, EXPR_NIL, ups)
		d.ind_id = ind_nm; d.ctor_idx = u32(cidx); d.num_fields = u32(nfields)
		return env_put_checked(p.env, d)
	case "#REC":
		segs := split_semi(toks)
		head := segs[0]
		if err := need_toks(head, 9, line_no, "#REC"); err != "" { return err }
		nm, e1 := decl_name_at(p, head[1], line_no)
		if e1 != "" { return e1 }
		ind_nm, e2 := decl_name_at(p, head[2], line_no)
		if e2 != "" { return e2 }
		nparams, ok1 := parse_int_tok(head[3])
		nindices, ok2 := parse_int_tok(head[4])
		nmotives, ok3 := parse_int_tok(head[5])
		nminors, ok4 := parse_int_tok(head[6])
		kflag, ok5 := parse_int_tok(head[7])
		if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 || nparams < 0 || nindices < 0 || nmotives < 0 || nminors < 0 {
			return parse_err(line_no, "#REC bad counts")
		}
		ty, e6 := decl_expr_at(p, head[8], line_no)
		if e6 != "" { return e6 }
		rules: []Rec_Rule
		if len(segs) > 1 && len(segs[1]) > 0 {
			rules = make([]Rec_Rule, len(segs[1]))
			for rt, j in segs[1] {
				parts := strings.split(rt, ":", context.temp_allocator)
				if len(parts) != 3 {
					delete(rules)
					return parse_err(line_no, fmt.tprintf("#REC bad rule '%s' (want ctor:nfields:rhs)", rt))
				}
				cn, ec := decl_name_at(p, parts[0], line_no)
				if ec != "" { delete(rules); return ec }
				nf, nfok := parse_int_tok(parts[1])
				if !nfok || nf < 0 { delete(rules); return parse_err(line_no, fmt.tprintf("#REC bad rule field count '%s'", parts[1])) }
				rhs, er := decl_expr_at(p, parts[2], line_no)
				if er != "" { delete(rules); return er }
				rules[j] = Rec_Rule{ctor_id = cn, nfields = u32(nf), rhs = rhs}
			}
		}
		ups: []NameId
		if len(segs) > 2 {
			u2, e7 := uparam_names(p, segs[2], line_no)
			if e7 != "" { delete(rules); return e7 }
			ups = u2
		}
		d := mk_decl_id(.Recursor, nm, ty, EXPR_NIL, ups)
		d.rec_ind_id = ind_nm; d.num_params = u32(nparams); d.num_indices = u32(nindices)
		d.num_motives = u32(nmotives); d.num_minors = u32(nminors); d.k_flag = kflag != 0
		d.rules = rules
		return env_put_checked(p.env, d)
	case:
		return parse_err(line_no, fmt.tprintf("unknown declaration tag '%s'", tag))
	}
}
